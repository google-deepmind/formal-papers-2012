module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.DiameterRadius
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Pure

/-!
# Boundary-Collar Ball Gluing and Construction of Family $X_k$

Single-ridge boundary-collar gluing on simplicial precomplexes, constructibility and non-branching
preservation, preservation of `IsCombinatorialBall` via a two-move bistellar flip on `ι ⊕ ℕ`,
recursive definition of the boundary-collar ball family $X_k$ (`familyXPre`, `familyX`) for
`arXiv:1209.5091` (*A Cheeger-type inequality on simplicial complexes* by John Steenbergen, Caroline
Klivans, and Sayan Mukherjee), and proofs of Lemma 2.11 (`isConstructible_familyX`), Lemma 2.12
(`isNonBranching_familyX`), and `isSimplicialBall_familyX`.

## Main declarations

- **Single-ridge gluing and bistellar flip** (`Papers.arxiv_1209_5091`):
  `glueSingleSimplex`, `isConstructiblePre_glueSingleSimplex`,
  `isBoundaryRidge_glueSingleSimplex_iff`, `isCombinatorialBall_glueSingleSimplex`.
- **Boundary-collar step and recursive family $X_k$** (`Papers.arxiv_1209_5091`):
  `collarBase`, `collarVertex`, `boundaryRidgeFinset`, `boundaryCollarStep`, `familyXPre`,
  `familyXVert`, `familyX`.
- **Ball structure, constructibility, non-branching, and cell bridges**
  (`Papers.arxiv_1209_5091`):
  `isConstructible_familyX`, `isSimplicialMComplex_familyX`, `isNonBranching_familyX`,
  `isCombinatorialBall_familyXPre`, `isSimplicialBall_familyX`, `oldCell`, `collarCell`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.6 (lines 453–488): recursive definition of the boundary-collar family $X_k$, Lemma
    2.11 ($X_k$ is constructible), Lemma 2.12 ($X_k$ is non-branching), and the conclusion that
    every $X_k$ is a simplicial $m$-ball.

## Formalization Notes

None.
-/

public section

noncomputable section

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-! ### 1. Single-ridge simplex gluing, constructibility, and non-branching -/

section SingleRidgeGluing

variable {ι : Type u}

/-- Glue a single $m$-simplex $\Delta(\{v\} \cup s)$ onto a precomplex $P$ along a boundary
$(m - 1)$-face $s$, attaching a fresh vertex $v$. -/
def glueSingleSimplex [DecidableEq ι] (P : PreAbstractSimplicialComplex ι) (s : Finset ι)
    (v : ι) : PreAbstractSimplicialComplex ι :=
  P ⊔ PreAbstractSimplicialComplex.simplex (insert v s)

/-- Definitional equation for `glueSingleSimplex`. -/
theorem glueSingleSimplex_def [DecidableEq ι] (P : PreAbstractSimplicialComplex ι) (s : Finset ι)
    (v : ι) :
    glueSingleSimplex P s v = P ⊔ PreAbstractSimplicialComplex.simplex (insert v s) := by
  rfl

@[simp, grind =]
theorem mem_glueSingleSimplex_iff [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {s : Finset ι} {v : ι} {τ : Finset ι} :
    τ ∈ glueSingleSimplex P s v ↔ τ ∈ P ∨ (τ.Nonempty ∧ τ ⊆ insert v s) := by
  simp only [glueSingleSimplex_def, PreAbstractSimplicialComplex.mem_sup,
    PreAbstractSimplicialComplex.mem_simplex]

/-- Active-vertex-disjointness characterization for a fresh vertex `v`. -/
theorem not_singleton_mem_iff_forall_notMem {P : PreAbstractSimplicialComplex ι} {v : ι} :
    ({v} : Finset ι) ∉ P ↔ ∀ τ ∈ P, v ∉ τ :=
  ⟨fun hv _ hτ hvτ ↦ hv (PreAbstractSimplicialComplex.singleton_mem_of_mem hτ hvτ),
    fun h hv ↦ h {v} hv (Finset.mem_singleton_self v)⟩

/-- Intersection of $P$ with $\Delta(\{v\} \cup s)$ equals $\Delta(s)$ when $s \in P$ and
$\{v\} \notin P$. -/
theorem inf_simplex_insert_eq_simplex [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {s : Finset ι} {v : ι} (hsP : s ∈ P) (hvP : ({v} : Finset ι) ∉ P) :
    P ⊓ PreAbstractSimplicialComplex.simplex (insert v s) =
      PreAbstractSimplicialComplex.simplex s := by
  apply SetLike.ext
  intro τ
  rw [PreAbstractSimplicialComplex.mem_inf, PreAbstractSimplicialComplex.mem_simplex,
    PreAbstractSimplicialComplex.mem_simplex]
  constructor
  · rintro ⟨hτP, hτne, hτsub⟩
    refine ⟨hτne, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp (hτsub hx) with rfl | hxs
    · exact (not_singleton_mem_iff_forall_notMem.mp hvP τ hτP hx).elim
    · exact hxs
  · rintro ⟨hτne, hτsub⟩
    exact ⟨(P.isRelLowerSet_faces hsP).2 hτsub hτne, hτne, hτsub.trans (Finset.subset_insert v s)⟩

/-- Lemma 2.11 step: gluing a single $m$-simplex along an $(m - 1)$-face of $P$ preserves
constructibility. -/
theorem isConstructiblePre_glueSingleSimplex [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {m : ℕ} (hm : 1 ≤ m) (hP : IsConstructiblePre P m) {s : Finset ι} (hsP : s ∈ P)
    (hcard : s.card = m) {v : ι} (hvP : ({v} : Finset ι) ∉ P) :
    IsConstructiblePre (glueSingleSimplex P s v) m := by
  have hvs : v ∉ s := fun hvs ↦ not_singleton_mem_iff_forall_notMem.mp hvP s hsP hvs
  have hcard_ins : (insert v s).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hvs, hcard]
  have hcard_s : s.card = m - 1 + 1 := by omega
  refine IsConstructiblePre.union hm hP (.simplex hcard_ins) ?_
  rw [inf_simplex_insert_eq_simplex hsP hvP]
  exact .simplex hcard_s

/-- Every constructible $m$-precomplex is non-empty (`P ≠ ⊥`). -/
theorem IsConstructiblePre.ne_bot {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hP : IsConstructiblePre P m) : P ≠ ⊥ := by
  obtain ⟨-, ⟨σ, hσ, -⟩, -⟩ := hP.isSimplicialMPrecomplex
  intro hbot
  rw [hbot] at hσ
  exact hσ

/-- Single-ridge gluing preserves finiteness of faces. -/
theorem finite_faces_glueSingleSimplex [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    (hfin : P.faces.Finite) {s : Finset ι} {v : ι} :
    (glueSingleSimplex P s v).faces.Finite :=
  hfin.union (PreAbstractSimplicialComplex.finite_faces_simplex _)

/-- Single-ridge gluing preserves purity of dimension $m$. -/
theorem isPure_glueSingleSimplex [DecidableEq ι] {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hP : P.IsPure m) {s : Finset ι} (hsP : s ∈ P) (hcard : s.card = m) {v : ι}
    (hvP : ({v} : Finset ι) ∉ P) :
    (glueSingleSimplex P s v).IsPure m := by
  have hvs : v ∉ s := fun hvs ↦ not_singleton_mem_iff_forall_notMem.mp hvP s hsP hvs
  have hcard_ins : (insert v s).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hvs, hcard]
  rw [PreAbstractSimplicialComplex.isPure_iff]
  intro τ hτ
  rcases mem_glueSingleSimplex_iff.mp hτ with hτP | ⟨-, hτsub⟩
  · obtain ⟨σ, hσP, hτσ, hσc⟩ := hP.exists_coface hτP
    exact ⟨σ, mem_glueSingleSimplex_iff.mpr (Or.inl hσP), hτσ, hσc⟩
  · exact ⟨insert v s, mem_glueSingleSimplex_iff.mpr
      (Or.inr ⟨Finset.insert_nonempty v s, Finset.Subset.rfl⟩), hτsub, hcard_ins⟩

/-- Single-ridge gluing preserves simplicial $m$-precomplex structure. -/
theorem isSimplicialMPrecomplex_glueSingleSimplex [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {m : ℕ} (hP : IsSimplicialMPrecomplex P m)
    {s : Finset ι} (hsP : s ∈ P) (hcard : s.card = m) {v : ι} (hvP : ({v} : Finset ι) ∉ P) :
    IsSimplicialMPrecomplex (glueSingleSimplex P s v) m := by
  have hvs : v ∉ s := fun hvs ↦ not_singleton_mem_iff_forall_notMem.mp hvP s hsP hvs
  have hcard_ins : (insert v s).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hvs, hcard]
  obtain ⟨hfin, ⟨σ, hσ, hσc⟩, hle⟩ := hP
  refine ⟨finite_faces_glueSingleSimplex hfin,
    ⟨σ, mem_glueSingleSimplex_iff.mpr (Or.inl hσ), hσc⟩, fun τ hτ ↦ ?_⟩
  rcases mem_glueSingleSimplex_iff.mp hτ with hτP | ⟨-, hτsub⟩
  · exact hle τ hτP
  · exact (Finset.card_le_card hτsub).trans_eq hcard_ins

/-- Characterization of incident $m$-facets after gluing a single simplex `insert v s` onto $P$
along a ridge `s` at a fresh vertex `v`. -/
theorem incidentFacets_glueSingleSimplex [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {m : ℕ} {s : Finset ι} (hsP : s ∈ P) (hcard : s.card = m) {v : ι} (hvP : ({v} : Finset ι) ∉ P)
    (ρ : Finset ι) :
    (glueSingleSimplex P s v).incidentFacets m ρ =
      if ρ ⊆ insert v s then insert (insert v s) (P.incidentFacets m ρ)
      else P.incidentFacets m ρ := by
  have hvs : v ∉ s := fun hvs ↦ not_singleton_mem_iff_forall_notMem.mp hvP s hsP hvs
  have hcard_ins : (insert v s).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hvs, hcard]
  have hmem_ins : insert v s ∈ glueSingleSimplex P s v :=
    mem_glueSingleSimplex_iff.mpr (Or.inr ⟨Finset.insert_nonempty v s, Finset.Subset.rfl⟩)
  ext σ
  rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff]
  split_ifs with hρsub
  · rw [Set.mem_insert_iff, PreAbstractSimplicialComplex.mem_incidentFacets_iff]
    constructor
    · rintro ⟨hσG, hρσ, hσc⟩
      rcases mem_glueSingleSimplex_iff.mp hσG with hσP | ⟨-, hσsub⟩
      · exact Or.inr ⟨hσP, hρσ, hσc⟩
      · exact Or.inl (Finset.eq_of_subset_of_card_le hσsub (by rw [hcard_ins, hσc]))
    · rintro (rfl | ⟨hσP, hρσ, hσc⟩)
      · exact ⟨hmem_ins, hρsub, hcard_ins⟩
      · exact ⟨mem_glueSingleSimplex_iff.mpr (Or.inl hσP), hρσ, hσc⟩
  · rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff]
    constructor
    · rintro ⟨hσG, hρσ, hσc⟩
      rcases mem_glueSingleSimplex_iff.mp hσG with hσP | ⟨-, hσsub⟩
      · exact ⟨hσP, hρσ, hσc⟩
      · exact (hρsub (hρσ.trans hσsub)).elim
    · rintro ⟨hσP, hρσ, hσc⟩
      exact ⟨mem_glueSingleSimplex_iff.mpr (Or.inl hσP), hρσ, hσc⟩

/-- Precomplex non-branching predicate in dimension $m$: every $m$-ridge has at most $2$
incident $m$-facets. -/
def IsNonBranchingPre (P : PreAbstractSimplicialComplex ι) (m : ℕ) : Prop :=
  ∀ ⦃ρ : Finset ι⦄, P.IsRidge m ρ → (P.incidentFacets m ρ).encard ≤ 2

/-- Definitional characterization of `IsNonBranchingPre`. -/
theorem isNonBranchingPre_def (P : PreAbstractSimplicialComplex ι) (m : ℕ) :
    IsNonBranchingPre P m ↔
      ∀ ⦃ρ : Finset ι⦄, P.IsRidge m ρ → (P.incidentFacets m ρ).encard ≤ 2 := by
  rfl

/-- Lemma 2.12 step: gluing a single $m$-simplex onto a boundary ridge `s` at a fresh vertex `v`
preserves precomplex non-branching. -/
theorem isNonBranchingPre_glueSingleSimplex [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {m : ℕ} (hP : IsNonBranchingPre P m) {s : Finset ι} (hs : P.IsBoundaryRidge m s)
    {v : ι} (hvP : ({v} : Finset ι) ∉ P) :
    IsNonBranchingPre (glueSingleSimplex P s v) m := by
  obtain ⟨hs_ridge, hs_enc⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hs
  obtain ⟨hsP, hscard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hs_ridge
  intro ρ hρ
  obtain ⟨hρG, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  rw [incidentFacets_glueSingleSimplex hsP hscard hvP ρ]
  split_ifs with hρsub
  · by_cases hvρ : v ∈ ρ
    · have hemp : P.incidentFacets m ρ = ∅ := by
        ext σ
        simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hσP hρσ _
        exact not_singleton_mem_iff_forall_notMem.mp hvP σ hσP (hρσ hvρ)
      rw [hemp]
      simp
    · have hρs : ρ = s := by
        have hsub : ρ ⊆ s := fun x hx ↦ by
          rcases Finset.mem_insert.mp (hρsub hx) with rfl | hxs
          · exact (hvρ hx).elim
          · exact hxs
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hscard, hρcard])
      subst hρs
      exact (Set.encard_insert_le _ _).trans (by rw [hs_enc]; norm_num)
  · rcases mem_glueSingleSimplex_iff.mp hρG with hρP | ⟨-, hρs⟩
    · exact hP (PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hρP, hρcard⟩)
    · exact (hρsub hρs).elim

/-- Boundary ridges after gluing a single $m$-simplex along a boundary ridge `s` at a fresh
vertex `v`: `s` becomes interior, existing boundary ridges other than `s` remain boundary ridges,
and the $m$ new $(m - 1)$-faces containing `v` become boundary ridges. -/
theorem isBoundaryRidge_glueSingleSimplex_iff [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {m : ℕ} {s : Finset ι} (hs : P.IsBoundaryRidge m s)
    {v : ι} (hvP : ({v} : Finset ι) ∉ P) (ρ : Finset ι) :
    (glueSingleSimplex P s v).IsBoundaryRidge m ρ ↔
      (ρ ≠ s ∧ P.IsBoundaryRidge m ρ) ∨ (ρ.card = m ∧ v ∈ ρ ∧ ρ ⊆ insert v s) := by
  obtain ⟨hs_ridge, hs_enc⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hs
  obtain ⟨hsP, hscard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hs_ridge
  rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff, PreAbstractSimplicialComplex.isRidge_iff,
    incidentFacets_glueSingleSimplex hsP hscard hvP ρ]
  constructor
  · rintro ⟨⟨hρG, hρcard⟩, henc⟩
    split_ifs at henc with hρsub
    · by_cases hvρ : v ∈ ρ
      · exact Or.inr ⟨hρcard, hvρ, hρsub⟩
      · exfalso
        have hρs : ρ = s := by
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hscard, hρcard])
          rcases Finset.mem_insert.mp (hρsub hx) with rfl | hxs
          · exact (hvρ hx).elim
          · exact hxs
        subst hρs
        obtain ⟨τ, hτ⟩ := Set.encard_eq_one.mp hs_enc
        have hne : insert v ρ ≠ τ := by
          intro heq
          have hτP : τ ∈ P := by
            have := hτ ▸ Set.mem_singleton τ
            exact (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp this).1
          exact not_singleton_mem_iff_forall_notMem.mp hvP τ hτP
            (heq ▸ Finset.mem_insert_self v ρ)
        rw [hτ, Set.encard_pair hne] at henc
        norm_num at henc
    · rcases mem_glueSingleSimplex_iff.mp hρG with hρP | ⟨-, hρs⟩
      · have hne : ρ ≠ s := fun heq ↦ hρsub (heq ▸ Finset.subset_insert v s)
        exact Or.inl ⟨hne, PreAbstractSimplicialComplex.isBoundaryRidge_iff.mpr
          ⟨PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hρP, hρcard⟩, henc⟩⟩
      · exact (hρsub hρs).elim
  · rintro (⟨hnes, hρ⟩ | ⟨hρcard, hvρ, hρsub⟩)
    · obtain ⟨hρ_ridge, hρ_enc⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hρ
      obtain ⟨hρP, hρcard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ_ridge
      have hnsub : ¬ ρ ⊆ insert v s := by
        intro hsub
        have hsub_s : ρ ⊆ s := fun x hx ↦ by
          rcases Finset.mem_insert.mp (hsub hx) with rfl | hxs
          · exact (not_singleton_mem_iff_forall_notMem.mp hvP ρ hρP hx).elim
          · exact hxs
        exact hnes (Finset.eq_of_subset_of_card_le hsub_s (by rw [hscard, hρcard]))
      simp only [hnsub, ↓reduceIte]
      exact ⟨⟨mem_glueSingleSimplex_iff.mpr (Or.inl hρP), hρcard⟩, hρ_enc⟩
    · have hρne : ρ.Nonempty := ⟨v, hvρ⟩
      have hemp : P.incidentFacets m ρ = ∅ := by
        ext σ
        simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hσP hρσ _
        exact not_singleton_mem_iff_forall_notMem.mp hvP σ hσP (hρσ hvρ)
      simp only [hρsub, ↓reduceIte, hemp, Set.encard_insert_of_notMem (Set.notMem_empty _),
        Set.encard_empty]
      exact ⟨⟨mem_glueSingleSimplex_iff.mpr (Or.inr ⟨hρne, hρsub⟩), hρcard⟩, rfl⟩

end SingleRidgeGluing

/-! ### 2. Preservation of `IsCombinatorialBall` under single-ridge gluing -/

section BistellarFlipBall

variable {ι : Type u}

private theorem not_mem_map_inl [DecidableEq ι] (P : PreAbstractSimplicialComplex ι) (n : ℕ) :
    ({(Sum.inr n : ι ⊕ ℕ)} : Finset (ι ⊕ ℕ)) ∉ P.map (Sum.inl : ι → ι ⊕ ℕ) := by
  intro h
  obtain ⟨τ, -, hτ⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp h
  have hmem : (Sum.inr n : ι ⊕ ℕ) ∈ τ.image Sum.inl := by rw [hτ]; simp
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
  cases hx

private theorem subset_insert_of_incidentFacets_singleton [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {m : ℕ} (hP : P.IsPure m) {s : Finset ι} {u : ι}
    (hinc : P.incidentFacets m s = {insert u s}) {η : Finset ι} (hηP : η ∈ P) (hsη : s ⊆ η) :
    η ⊆ insert u s := by
  obtain ⟨σ, hσP, hησ, hσc⟩ := hP.exists_coface hηP
  have hσinc : σ ∈ P.incidentFacets m s :=
    PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨hσP, hsη.trans hησ, hσc⟩
  rw [hinc, Set.mem_singleton_iff] at hσinc
  exact hσinc ▸ hησ

private theorem stellarSubdivision_bistellar_eq [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {m : ℕ} (hP : P.IsPure m)
    {s : Finset ι} (hsP : s ∈ P) {u v : ι} (hu : u ∉ s) (hvP : ({v} : Finset ι) ∉ P)
    (hinc : P.incidentFacets m s = {insert u s}) :
    PreAbstractSimplicialComplex.stellarSubdivision
        ((PreAbstractSimplicialComplex.stellarSubdivision P s v).map (Sum.inl : ι → ι ⊕ ℕ))
        {(Sum.inl u : ι ⊕ ℕ), Sum.inl v} (Sum.inr 0) =
      PreAbstractSimplicialComplex.stellarSubdivision
        ((glueSingleSimplex P s v).map (Sum.inl : ι → ι ⊕ ℕ))
        (s.image Sum.inl) (Sum.inr 0) := by
  let f : ι → ι ⊕ ℕ := Sum.inl
  let w : ι ⊕ ℕ := Sum.inr 0
  let P₁ := PreAbstractSimplicialComplex.stellarSubdivision P s v
  let P' := glueSingleSimplex P s v
  have hvs : v ∉ s := fun hvs ↦ not_singleton_mem_iff_forall_notMem.mp hvP s hsP hvs
  have hτ_mem : insert u s ∈ P := by
    have := hinc ▸ Set.mem_singleton (insert u s)
    exact (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp this).1
  have huv : u ≠ v := fun heq ↦
    not_singleton_mem_iff_forall_notMem.mp hvP (insert u s) hτ_mem
      (heq ▸ Finset.mem_insert_self u s)
  have hpure_map : ∀ {η : Finset ι}, η ∈ P → s ⊆ η → η ⊆ insert u s := fun hηP hsη ↦
    subset_insert_of_incidentFacets_singleton hP hinc hηP hsη
  have hstar_aux : ∀ η : Finset ι,
      (¬ (u ∈ η ∧ v ∈ η) ∧ (η ∪ {u, v}) ∈ P₁) ↔ (¬ s ⊆ η ∧ (η ∪ s) ∈ P') := by
    intro η
    have herase_uv : (η ∪ {u, v}).erase v = insert u (η.erase v) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      by_cases hxv : x = v <;> by_cases hxu : x = u <;> simp_all
    have hLHS_iff : (η ∪ {u, v}) ∈ P₁ ↔
        ¬ s ⊆ insert u (η.erase v) ∧ insert u (η.erase v) ∪ s ∈ P := by
      rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff]
      have hv_in : v ∈ η ∪ {u, v} := by simp
      constructor
      · rintro (⟨hv_not, -⟩ | ⟨-, h1, h2⟩)
        · exact (hv_not hv_in).elim
        · rw [herase_uv] at h1 h2; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine Or.inr ⟨hv_in, ?_, ?_⟩ <;> rwa [herase_uv]
    rw [hLHS_iff]
    constructor
    · rintro ⟨hnuv, hns_er, hP_er⟩
      have hsub : insert u (η.erase v) ∪ s ⊆ insert u s :=
        hpure_map hP_er Finset.subset_union_right
      have hη_er : η.erase v ⊆ insert u s := fun x hx ↦
        hsub (Finset.mem_union_left s (Finset.mem_insert_of_mem hx))
      have hns : ¬ s ⊆ η := by
        intro hsη
        by_cases hvη : v ∈ η
        · apply hns_er
          intro y hy
          exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun hy_v ↦ hvs (hy_v ▸ hy), hsη hy⟩)
        · apply hns_er
          intro y hy
          exact Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨fun hy_v ↦ hvη (hy_v ▸ hsη hy), hsη hy⟩)
      have hmemP' : η ∪ s ∈ P' := by
        by_cases hvη : v ∈ η
        · have huη : u ∉ η := fun huη ↦ hnuv ⟨huη, hvη⟩
          have hηs : η ⊆ insert v s := by
            intro x hx
            by_cases hxv : x = v
            · exact hxv ▸ Finset.mem_insert_self v s
            · have hx_in : x ∈ insert u s := hη_er (Finset.mem_erase.mpr ⟨hxv, hx⟩)
              rcases Finset.mem_insert.mp hx_in with rfl | hxs
              · exact (huη hx).elim
              · exact Finset.mem_insert_of_mem hxs
          exact mem_glueSingleSimplex_iff.mpr
            (Or.inr ⟨Finset.Nonempty.mono Finset.subset_union_left ⟨v, hvη⟩,
              Finset.union_subset hηs (Finset.subset_insert v s)⟩)
        · have her_eq : η.erase v = η := Finset.erase_eq_of_notMem hvη
          rw [her_eq] at hsub
          have hne : (η ∪ s).Nonempty := by
            rcases Finset.eq_empty_or_nonempty s with rfl | hsne
            · rw [Finset.union_empty]
              rcases Finset.eq_empty_or_nonempty η with rfl | hηne
              · exact (hns (Finset.Subset.refl ∅)).elim
              · exact hηne
            · exact hsne.mono Finset.subset_union_right
          have hP_sub : η ∪ s ∈ P :=
            (P.isRelLowerSet_faces hτ_mem).2
              (Finset.union_subset (fun x hx ↦ hsub (Finset.mem_union_left s
                (Finset.mem_insert_of_mem hx))) (Finset.subset_insert u s)) hne
          exact mem_glueSingleSimplex_iff.mpr (Or.inl hP_sub)
      exact ⟨hns, hmemP'⟩
    · rintro ⟨hns, hmemP'⟩
      rcases mem_glueSingleSimplex_iff.mp hmemP' with hP_union | ⟨-, hsub_vs⟩
      · have hvη : v ∉ η := fun hvη ↦
          not_singleton_mem_iff_forall_notMem.mp hvP (η ∪ s) hP_union
            (Finset.mem_union_left s hvη)
        have hsub_us : η ∪ s ⊆ insert u s := hpure_map hP_union Finset.subset_union_right
        have her_eq : η.erase v = η := Finset.erase_eq_of_notMem hvη
        have hns_er : ¬ s ⊆ insert u (η.erase v) := by
          rw [her_eq]
          intro hs_ins
          apply hns
          intro x hx
          rcases Finset.mem_insert.mp (hs_ins hx) with rfl | hxη
          · exact (hu hx).elim
          · exact hxη
        have hP_er : insert u (η.erase v) ∪ s ∈ P := by
          rw [her_eq]
          have hsub' : insert u η ∪ s ⊆ insert u s :=
            Finset.union_subset (Finset.insert_subset_iff.mpr
              ⟨Finset.mem_insert_self u s, fun x hx ↦
                hsub_us (Finset.mem_union_left s hx)⟩) (Finset.subset_insert u s)
          exact (P.isRelLowerSet_faces hτ_mem).2 hsub' ⟨u, by simp⟩
        exact ⟨fun ⟨_, hv⟩ ↦ hvη hv, hns_er, hP_er⟩
      · have hsη_vs : η ⊆ insert v s := Finset.subset_union_left.trans hsub_vs
        have huη : u ∉ η := fun huη ↦ by
          rcases Finset.mem_insert.mp (hsη_vs huη) with rfl | hus
          · exact huv rfl
          · exact hu hus
        have hsub_er : η.erase v ⊆ s := fun x hx ↦ by
          rcases Finset.mem_insert.mp (hsη_vs (Finset.mem_erase.mp hx).2) with rfl | hxs
          · exact ((Finset.mem_erase.mp hx).1 rfl).elim
          · exact hxs
        have hns_er : ¬ s ⊆ insert u (η.erase v) := by
          intro hs_ins
          apply hns
          intro x hx
          rcases Finset.mem_insert.mp (hs_ins hx) with rfl | hx_er
          · exact (hu hx).elim
          · exact (Finset.mem_erase.mp hx_er).2
        have hP_er : insert u (η.erase v) ∪ s ∈ P := by
          rw [Finset.insert_union, Finset.union_eq_right.mpr hsub_er]
          exact hτ_mem
        exact ⟨fun ⟨hu', _⟩ ↦ huη hu', hns_er, hP_er⟩
  have hbody_aux : ∀ ρ : Finset ι,
      (ρ ∈ P₁ ∧ ¬ (u ∈ ρ ∧ v ∈ ρ)) ↔ (ρ ∈ P' ∧ ¬ s ⊆ ρ) := by
    intro ρ
    rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff]
    constructor
    · rintro ⟨hρ₁, hnuv⟩
      rcases hρ₁ with ⟨hvρ, hρP, hnsρ⟩ | ⟨hvρ, hns_er, hP_er⟩
      · exact ⟨mem_glueSingleSimplex_iff.mpr (Or.inl hρP), hnsρ⟩
      · have huρ : u ∉ ρ := fun huρ ↦ hnuv ⟨huρ, hvρ⟩
        have hsub : ρ.erase v ∪ s ⊆ insert u s :=
          hpure_map hP_er Finset.subset_union_right
        have hρ_vs : ρ ⊆ insert v s := by
          intro x hx
          by_cases hxv : x = v
          · exact hxv ▸ Finset.mem_insert_self v s
          · rcases Finset.mem_insert.mp
              (hsub (Finset.mem_union_left s (Finset.mem_erase.mpr ⟨hxv, hx⟩))) with rfl | hxs
            · exact (huρ hx).elim
            · exact Finset.mem_insert_of_mem hxs
        have hnsρ : ¬ s ⊆ ρ := fun hsρ ↦ by
          apply hns_er
          intro x hx
          exact Finset.mem_erase.mpr ⟨fun hxv ↦ hvs (hxv ▸ hx), hsρ hx⟩
        exact ⟨mem_glueSingleSimplex_iff.mpr (Or.inr ⟨⟨v, hvρ⟩, hρ_vs⟩), hnsρ⟩
    · rintro ⟨hρP', hnsρ⟩
      rcases mem_glueSingleSimplex_iff.mp hρP' with hρP | ⟨hρne, hρ_vs⟩
      · have hvρ : v ∉ ρ := not_singleton_mem_iff_forall_notMem.mp hvP ρ hρP
        exact ⟨Or.inl ⟨hvρ, hρP, hnsρ⟩, fun ⟨_, hv⟩ ↦ hvρ hv⟩
      · have huρ : u ∉ ρ := fun huρ ↦ by
          rcases Finset.mem_insert.mp (hρ_vs huρ) with rfl | hus
          · exact huv rfl
          · exact hu hus
        by_cases hvρ : v ∈ ρ
        · have hsub_er : ρ.erase v ⊆ s := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hρ_vs (Finset.mem_erase.mp hx).2) with rfl | hxs
            · exact ((Finset.mem_erase.mp hx).1 rfl).elim
            · exact hxs
          have hns_er : ¬ s ⊆ ρ.erase v := fun hs_er ↦
            hnsρ (hs_er.trans (Finset.erase_subset v ρ))
          have hP_er : ρ.erase v ∪ s ∈ P := by
            have heq : ρ.erase v ∪ s = s := Finset.union_eq_right.mpr hsub_er
            rw [heq]
            exact hsP
          exact ⟨Or.inr ⟨hvρ, hns_er, hP_er⟩, fun ⟨hu', _⟩ ↦ huρ hu'⟩
        · have hsub_s : ρ ⊆ s := fun x hx ↦ by
            rcases Finset.mem_insert.mp (hρ_vs hx) with rfl | hxs
            · exact (hvρ hx).elim
            · exact hxs
          have hρP : ρ ∈ P := (P.isRelLowerSet_faces hsP).2 hsub_s hρne
          exact ⟨Or.inl ⟨hvρ, hρP, hnsρ⟩, fun ⟨_, hv⟩ ↦ hvρ hv⟩
  have himg_mem : ∀ {Q : PreAbstractSimplicialComplex ι} (η : Finset ι),
      η.image (Sum.inl : ι → ι ⊕ ℕ) ∈ Q.map f ↔ η ∈ Q := fun η ↦ by
    rw [PreAbstractSimplicialComplex.mem_map_iff]
    refine ⟨fun ⟨ζ, hζ, hζeq⟩ ↦ ?_, fun h ↦ ⟨η, h, rfl⟩⟩
    rwa [← Finset.image_injective Sum.inl_injective hζeq]
  have himg_uv : ∀ η : Finset ι,
      (η ∪ {u, v}).image (Sum.inl : ι → ι ⊕ ℕ) = η.image Sum.inl ∪ {Sum.inl u, Sum.inl v} :=
    fun η ↦ by rw [Finset.image_union, Finset.image_insert, Finset.image_singleton]
  have hfrom : ∀ {Q : PreAbstractSimplicialComplex ι} {A : Finset ι} {ζ : Finset (ι ⊕ ℕ)},
      ζ ∪ A.image (Sum.inl : ι → ι ⊕ ℕ) ∈ Q.map f → ∃ η : Finset ι, η.image Sum.inl = ζ := by
    rintro Q A ζ hmem
    obtain ⟨ξ, -, hξ⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hmem
    have hsub : ζ ⊆ ξ.image (Sum.inl : ι → ι ⊕ ℕ) := hξ ▸ Finset.subset_union_left
    refine ⟨ζ.preimage Sum.inl Sum.inl_injective.injOn, ?_⟩
    ext a
    simp only [Finset.mem_image, Finset.mem_preimage]
    refine ⟨fun ⟨x, hx, hxa⟩ ↦ hxa ▸ hx, fun ha ↦ ?_⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (hsub ha)
    exact ⟨x, ha, rfl⟩
  apply SetLike.ext
  intro τ
  rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff,
    PreAbstractSimplicialComplex.mem_stellarSubdivision_iff]
  by_cases hwτ : w ∈ τ
  · simp only [show (Sum.inr 0 : ι ⊕ ℕ) ∈ τ from hwτ, not_true_eq_false, false_and, false_or,
      true_and]
    by_cases himg : ∃ η : Finset ι, η.image Sum.inl = τ.erase w
    · obtain ⟨η, hη⟩ := himg
      have hLHS_sub : ¬ ({(Sum.inl u : ι ⊕ ℕ), Sum.inl v} ⊆ τ.erase w) ↔ ¬ (u ∈ η ∧ v ∈ η) := by
        rw [← hη]
        simp [Finset.insert_subset_iff, Sum.inl.injEq]
      have hRHS_sub : ¬ (s.image (Sum.inl : ι → ι ⊕ ℕ) ⊆ τ.erase w) ↔ ¬ (s ⊆ η) := by
        rw [← hη, Finset.image_subset_image_iff Sum.inl_injective]
      have hLHS_mem :
          τ.erase w ∪ {Sum.inl u, Sum.inl v} ∈ P₁.map f ↔ (η ∪ {u, v}) ∈ P₁ := by
        rw [← hη, ← himg_uv η, himg_mem]
      have hRHS_mem : τ.erase w ∪ s.image Sum.inl ∈ P'.map f ↔ (η ∪ s) ∈ P' := by
        rw [← hη, ← Finset.image_union, himg_mem]
      change ¬ ({(Sum.inl u : ι ⊕ ℕ), Sum.inl v} ⊆ τ.erase w) ∧
          τ.erase w ∪ {Sum.inl u, Sum.inl v} ∈ P₁.map f ↔
        ¬ (s.image (Sum.inl : ι → ι ⊕ ℕ) ⊆ τ.erase w) ∧ τ.erase w ∪ s.image Sum.inl ∈ P'.map f
      rw [hLHS_sub, hRHS_sub, hLHS_mem, hRHS_mem]
      exact hstar_aux η
    · have hnotL : ¬ (τ.erase w ∪ {Sum.inl u, Sum.inl v} ∈ P₁.map f) := fun h ↦
        himg (hfrom (A := {u, v}) (by
          rw [show ({u, v} : Finset ι).image (Sum.inl : ι → ι ⊕ ℕ) = {Sum.inl u, Sum.inl v} from by
            ext a; simp]
          exact h))
      have hnotR : ¬ (τ.erase w ∪ s.image Sum.inl ∈ P'.map f) := fun h ↦
        himg (hfrom h)
      change ¬ ({(Sum.inl u : ι ⊕ ℕ), Sum.inl v} ⊆ τ.erase w) ∧
          τ.erase w ∪ {Sum.inl u, Sum.inl v} ∈ P₁.map f ↔
        ¬ (s.image (Sum.inl : ι → ι ⊕ ℕ) ⊆ τ.erase w) ∧ τ.erase w ∪ s.image Sum.inl ∈ P'.map f
      exact ⟨fun ⟨_, h⟩ ↦ (hnotL h).elim, fun ⟨_, h⟩ ↦ (hnotR h).elim⟩
  · simp only [show (Sum.inr 0 : ι ⊕ ℕ) ∉ τ from hwτ, not_false_eq_true, true_and, false_and,
      or_false]
    change (τ ∈ P₁.map f ∧ ¬ ({(Sum.inl u : ι ⊕ ℕ), Sum.inl v} ⊆ τ)) ↔
      (τ ∈ P'.map f ∧ ¬ (s.image (Sum.inl : ι → ι ⊕ ℕ) ⊆ τ))
    by_cases himg : ∃ ρ : Finset ι, ρ.image (Sum.inl : ι → ι ⊕ ℕ) = τ
    · obtain ⟨ρ, rfl⟩ := himg
      have hLHS_sub :
          ¬ ({(Sum.inl u : ι ⊕ ℕ), Sum.inl v} ⊆ ρ.image (Sum.inl : ι → ι ⊕ ℕ)) ↔
            ¬ (u ∈ ρ ∧ v ∈ ρ) := by
        simp [Finset.insert_subset_iff, Sum.inl.injEq]
      have hRHS_sub : ¬ (s.image (Sum.inl : ι → ι ⊕ ℕ) ⊆ ρ.image Sum.inl) ↔ ¬ (s ⊆ ρ) := by
        rw [Finset.image_subset_image_iff Sum.inl_injective]
      rw [himg_mem, himg_mem, hLHS_sub, hRHS_sub]
      exact hbody_aux ρ
    · constructor
      · rintro ⟨hmem, -⟩
        exfalso
        obtain ⟨ρ, -, hρ⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hmem
        exact himg ⟨ρ, hρ⟩
      · rintro ⟨hmem, -⟩
        exfalso
        obtain ⟨ρ, -, hρ⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hmem
        exact himg ⟨ρ, hρ⟩

/-- Two-move bistellar flip lemma: gluing a single $m$-simplex onto a boundary ridge `s` of a
combinatorial $m$-ball $P$ at a fresh vertex `v` yields a combinatorial $m$-ball. -/
theorem isCombinatorialBall_glueSingleSimplex [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {m : ℕ} (hP : IsCombinatorialBall P m) {s : Finset ι}
    (hs : P.IsBoundaryRidge m s) {v : ι} (hvP : ({v} : Finset ι) ∉ P) :
    IsCombinatorialBall (glueSingleSimplex P s v) m := by
  have hpure : P.IsPure m := by
    obtain ⟨V, hV, hPV⟩ := PreAbstractSimplicialComplex.isCombinatorialBall_iff.mp hP
    exact (PreAbstractSimplicialComplex.StellarEquivalentUpToRelabeling.isPure_iff hPV).mpr
      (PreAbstractSimplicialComplex.isPure_simplex hV)
  obtain ⟨hs_ridge, hs_enc⟩ := PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hs
  obtain ⟨hsP, hscard⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hs_ridge
  obtain ⟨τ, hτ_eq⟩ := Set.encard_eq_one.mp hs_enc
  have hτ_mem : τ ∈ P.incidentFacets m s := hτ_eq ▸ Set.mem_singleton τ
  obtain ⟨hτP, hsτ, hτcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hτ_mem
  have hdiff_card : (τ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsτ, hτcard, hscard]
    omega
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hu_mem_diff : u ∈ τ \ s := hu_eq ▸ Finset.mem_singleton_self u
  have hu_not_s : u ∉ s := (Finset.mem_sdiff.mp hu_mem_diff).2
  have hτ_ins : τ = insert u s := by
    ext x
    constructor
    · intro hx
      by_cases hxs : x ∈ s
      · exact Finset.mem_insert_of_mem hxs
      · have hxd : x ∈ ({u} : Finset ι) := hu_eq ▸ Finset.mem_sdiff.mpr ⟨hx, hxs⟩
        have hxu : x = u := Finset.mem_singleton.mp hxd
        exact hxu ▸ Finset.mem_insert_self u s
    · intro hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact (Finset.mem_sdiff.mp hu_mem_diff).1
      · exact hsτ hxs
  have hinc : P.incidentFacets m s = {insert u s} := hτ_ins ▸ hτ_eq
  let P₁ := PreAbstractSimplicialComplex.stellarSubdivision P s v
  let P' := glueSingleSimplex P s v
  have hP_P₁ : StellarEquivalent P P₁ :=
    PreAbstractSimplicialComplex.stellarEquivalent_stellarSubdivision hsP hvP
  let f : ι ↪ (ι ⊕ ℕ) := ⟨Sum.inl, Sum.inl_injective⟩
  let w : ι ⊕ ℕ := Sum.inr 0
  have he_uv : ({Sum.inl u, Sum.inl v} : Finset (ι ⊕ ℕ)) ∈ P₁.map f := by
    refine PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨{u, v}, ?_, ?_⟩
    · have huv : u ≠ v := fun heq ↦
        not_singleton_mem_iff_forall_notMem.mp hvP τ hτP
          (heq ▸ (Finset.mem_sdiff.mp hu_mem_diff).1)
      rw [Finset.pair_comm, PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff
        (fun h ↦ huv (Finset.mem_singleton.mp h).symm)]
      refine ⟨fun hsu ↦ ?_, ?_⟩
      · obtain ⟨x, hx⟩ := (P.isRelLowerSet_faces hsP).1
        have hxu : x = u := Finset.mem_singleton.mp (hsu hx)
        exact hu_not_s (hxu ▸ hx)
      have hunion : {u} ∪ s = insert u s := by ext x; simp
      rwa [hunion, ← hτ_ins]
    · ext a; simp [f, Finset.mem_insert, Finset.mem_singleton]
  have hs_map : s.image Sum.inl ∈ P'.map f :=
    PreAbstractSimplicialComplex.mem_map_iff.mpr
      ⟨s, mem_glueSingleSimplex_iff.mpr (Or.inl hsP), rfl⟩
  have hP₁_star : StellarEquivalent (P₁.map f)
      (PreAbstractSimplicialComplex.stellarSubdivision (P₁.map f) {Sum.inl u, Sum.inl v} w) :=
    PreAbstractSimplicialComplex.stellarEquivalent_stellarSubdivision he_uv (not_mem_map_inl P₁ 0)
  have hP'_star : StellarEquivalent (P'.map f)
      (PreAbstractSimplicialComplex.stellarSubdivision (P'.map f) (s.image Sum.inl) w) :=
    PreAbstractSimplicialComplex.stellarEquivalent_stellarSubdivision hs_map (not_mem_map_inl P' 0)
  have hstar_eq := stellarSubdivision_bistellar_eq hpure hsP hu_not_s hvP hinc
  have hmap_equiv : StellarEquivalent (P₁.map f) (P'.map f) :=
    hP₁_star.trans (hstar_eq ▸ hP'_star.symm)
  have hrelabel : StellarEquivalentUpToRelabeling P₁ P' :=
    StellarEquivalentUpToRelabeling.of_common_relabeling f f hmap_equiv
  have hP_P' : StellarEquivalentUpToRelabeling P' P :=
    (hP_P₁.stellarEquivalentUpToRelabeling.trans hrelabel).symm
  exact IsCombinatorialBall.of_stellarEquivalentUpToRelabeling hP_P' hP

end BistellarFlipBall

/-! ### 3. Boundary-collar step, family $X_k$, Lemmas 2.11–2.12, and $m$-ball theorem -/

section BoundaryCollarAndFamilyX

/-- Fresh vertex threshold strictly above every vertex occurring in any face of a finite
precomplex $P : \mathrm{PreAbstractSimplicialComplex}\;\mathbb{N}$. -/
def collarBase (P : PreAbstractSimplicialComplex ℕ) : ℕ :=
  let _ := Classical.propDecidable
  if h : P.faces.Finite then h.toFinset.sup (fun σ ↦ σ.sup id) + 1 else 0

/-- Every vertex appearing in a face of a finite precomplex $P$ is strictly less than
`collarBase P`. -/
theorem lt_collarBase_of_mem {P : PreAbstractSimplicialComplex ℕ} (hfin : P.faces.Finite)
    {σ : Finset ℕ} (hσ : σ ∈ P) {x : ℕ} (hx : x ∈ σ) :
    x < collarBase P := by
  classical
  rw [collarBase]
  simp only [hfin, ↓reduceDIte]
  have h1 : x ≤ σ.sup id := Finset.le_sup (f := id) hx
  have h2 : σ.sup id ≤ hfin.toFinset.sup (fun τ ↦ τ.sup id) :=
    Finset.le_sup (f := fun τ : Finset ℕ ↦ τ.sup id) (hfin.mem_toFinset.mpr hσ)
  omega

/-- Distinct fresh collar vertex attached along a ridge $s$ during a collar step from $P_0$. -/
def collarVertex (P₀ : PreAbstractSimplicialComplex ℕ) (s : Finset ℕ) : ℕ :=
  collarBase P₀ + Encodable.encode s

/-- `collarVertex P₀` is injective in the boundary ridge $s$. -/
theorem collarVertex_injective (P₀ : PreAbstractSimplicialComplex ℕ) :
    Function.Injective (collarVertex P₀) := by
  intro s₁ s₂ h
  exact Encodable.encode_injective (Nat.add_left_cancel h)

/-- Every collar vertex `collarVertex P₀ s` is at least `collarBase P₀`, hence absent from all
faces of a finite precomplex $P₀$. -/
theorem singleton_collarVertex_notMem {P₀ : PreAbstractSimplicialComplex ℕ}
    (hfin : P₀.faces.Finite) (s : Finset ℕ) :
    ({collarVertex P₀ s} : Finset ℕ) ∉ P₀ := by
  intro hmem
  have hlt := lt_collarBase_of_mem hfin hmem (Finset.mem_singleton_self _)
  simp only [collarVertex] at hlt
  omega

/-- The finite set of boundary $m$-ridges of $P$ (taking $\emptyset$ if $P$ is infinite). -/
def boundaryRidgeFinset (m : ℕ) (P : PreAbstractSimplicialComplex ℕ) : Finset (Finset ℕ) :=
  let _ := Classical.propDecidable
  if h : P.faces.Finite then h.toFinset.filter (fun s ↦ P.IsBoundaryRidge m s) else ∅

@[simp, grind =]
theorem mem_boundaryRidgeFinset_iff {m : ℕ} {P : PreAbstractSimplicialComplex ℕ}
    (hfin : P.faces.Finite) {s : Finset ℕ} :
    s ∈ boundaryRidgeFinset m P ↔ P.IsBoundaryRidge m s := by
  classical
  rw [boundaryRidgeFinset]
  simp only [hfin, ↓reduceDIte, Finset.mem_filter, hfin.mem_toFinset]
  exact ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦
    ⟨(PreAbstractSimplicialComplex.isRidge_iff.mp
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hs).1).1, hs⟩⟩

/-- Fold single-ridge collar gluings along a list `l` of boundary ridges of $P_0$. -/
def glueBoundaryList (P₀ P : PreAbstractSimplicialComplex ℕ) :
    List (Finset ℕ) → PreAbstractSimplicialComplex ℕ
  | [] => P
  | s :: l => glueBoundaryList P₀ (glueSingleSimplex P s (collarVertex P₀ s)) l

/-- One boundary-collar step $P \mapsto P'$: simultaneously glue a new $m$-simplex
`insert (collarVertex P s) s` onto every boundary $(m - 1)$-face $s$ of $P$. -/
def boundaryCollarStep (m : ℕ) (P : PreAbstractSimplicialComplex ℕ) :
    PreAbstractSimplicialComplex ℕ :=
  glueBoundaryList P P (boundaryRidgeFinset m P).toList

private theorem mem_glueBoundaryList_iff (P₀ : PreAbstractSimplicialComplex ℕ) :
    ∀ (l : List (Finset ℕ)) (Q : PreAbstractSimplicialComplex ℕ) (τ : Finset ℕ),
      τ ∈ glueBoundaryList P₀ Q l ↔
        τ ∈ Q ∨ ∃ s ∈ l, τ.Nonempty ∧ τ ⊆ insert (collarVertex P₀ s) s
  | [], Q, τ => by simp [glueBoundaryList]
  | s :: l, Q, τ => by
    rw [glueBoundaryList, mem_glueBoundaryList_iff P₀ l, mem_glueSingleSimplex_iff]
    constructor
    · rintro ((hτQ | ⟨hτne, hτsub⟩) | ⟨t, htl, hτne, hτsub⟩)
      · exact Or.inl hτQ
      · exact Or.inr ⟨s, List.mem_cons_self, hτne, hτsub⟩
      · exact Or.inr ⟨t, List.mem_cons_of_mem _ htl, hτne, hτsub⟩
    · rintro (hτQ | ⟨t, htl, hτne, hτsub⟩)
      · exact Or.inl (Or.inl hτQ)
      · rcases List.mem_cons.mp htl with rfl | htl'
        · exact Or.inl (Or.inr ⟨hτne, hτsub⟩)
        · exact Or.inr ⟨t, htl', hτne, hτsub⟩

@[simp, grind =]
theorem mem_boundaryCollarStep_iff {m : ℕ} {P : PreAbstractSimplicialComplex ℕ}
    (hfin : P.faces.Finite) {τ : Finset ℕ} :
    τ ∈ boundaryCollarStep m P ↔
      τ ∈ P ∨ ∃ s, P.IsBoundaryRidge m s ∧ τ.Nonempty ∧ τ ⊆ insert (collarVertex P s) s := by
  rw [boundaryCollarStep, mem_glueBoundaryList_iff]
  simp only [Finset.mem_toList, mem_boundaryRidgeFinset_iff hfin]

private theorem glueBoundaryList_invariant {P₀ : PreAbstractSimplicialComplex ℕ}
    (hfin₀ : P₀.faces.Finite) {m : ℕ} (hm : 1 ≤ m) :
    ∀ (l : List (Finset ℕ)) (Q : PreAbstractSimplicialComplex ℕ),
      l.Nodup →
      (∀ s ∈ l, s ∈ boundaryRidgeFinset m P₀) →
      (∀ s ∈ l, Q.IsBoundaryRidge m s) →
      (∀ s ∈ l, ∀ τ ∈ Q, collarVertex P₀ s ∉ τ) →
      Q.faces.Finite →
      IsConstructiblePre Q m →
      IsNonBranchingPre Q m →
      IsCombinatorialBall Q m →
      (glueBoundaryList P₀ Q l).faces.Finite ∧
        IsConstructiblePre (glueBoundaryList P₀ Q l) m ∧
        IsNonBranchingPre (glueBoundaryList P₀ Q l) m ∧
        IsCombinatorialBall (glueBoundaryList P₀ Q l) m
  | [], Q, _, _, _, _, hfinQ, hcQ, hnbQ, hballQ =>
    ⟨hfinQ, hcQ, hnbQ, hballQ⟩
  | s :: l, Q, hnodup, hsubB, hQ_bdy, hfresh, hfinQ, hcQ, hnbQ, hballQ => by
    rw [glueBoundaryList]
    have hnodup_l : l.Nodup := (List.nodup_cons.mp hnodup).2
    have hs_not_l : s ∉ l := (List.nodup_cons.mp hnodup).1
    have hsB : P₀.IsBoundaryRidge m s :=
      (mem_boundaryRidgeFinset_iff hfin₀).mp (hsubB s List.mem_cons_self)
    have hs_card : s.card = m :=
      (PreAbstractSimplicialComplex.isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hsB).1).2
    have hsQ_bdy : Q.IsBoundaryRidge m s := hQ_bdy s List.mem_cons_self
    have hsQ_mem : s ∈ Q :=
      (PreAbstractSimplicialComplex.isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hsQ_bdy).1).1
    have hvQ : ({collarVertex P₀ s} : Finset ℕ) ∉ Q :=
      not_singleton_mem_iff_forall_notMem.mpr (hfresh s List.mem_cons_self)
    refine glueBoundaryList_invariant hfin₀ hm l (glueSingleSimplex Q s (collarVertex P₀ s))
      hnodup_l
      (fun t ht ↦ hsubB t (List.mem_cons_of_mem _ ht))
      (fun t ht ↦ (isBoundaryRidge_glueSingleSimplex_iff hsQ_bdy hvQ t).mpr
        (Or.inl ⟨fun hts ↦ hs_not_l (hts ▸ ht), hQ_bdy t (List.mem_cons_of_mem _ ht)⟩))
      (fun t ht τ hτ ↦ by
        rcases mem_glueSingleSimplex_iff.mp hτ with hτQ | ⟨-, hτsub⟩
        · exact hfresh t (List.mem_cons_of_mem _ ht) τ hτQ
        · intro hmem_ins
          rcases Finset.mem_insert.mp (hτsub hmem_ins) with heqv | hmem_s
          · exact hs_not_l ((collarVertex_injective P₀ heqv) ▸ ht)
          · have hsP₀ : s ∈ P₀ :=
              (PreAbstractSimplicialComplex.isRidge_iff.mp
                (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hsB).1).1
            have hlt := lt_collarBase_of_mem hfin₀ hsP₀ hmem_s
            simp only [collarVertex] at hlt
            omega)
      (finite_faces_glueSingleSimplex hfinQ)
      (isConstructiblePre_glueSingleSimplex hm hcQ hsQ_mem hs_card hvQ)
      (isNonBranchingPre_glueSingleSimplex hnbQ hsQ_bdy hvQ)
      (isCombinatorialBall_glueSingleSimplex hballQ hsQ_bdy hvQ)

/-- Boundary-collar step preserves finiteness, constructibility, non-branching, and the
combinatorial $m$-ball property. -/
theorem boundaryCollarStep_properties {P : PreAbstractSimplicialComplex ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hc : IsConstructiblePre P m) (hnb : IsNonBranchingPre P m)
    (hball : IsCombinatorialBall P m) :
    (boundaryCollarStep m P).faces.Finite ∧
      IsConstructiblePre (boundaryCollarStep m P) m ∧
      IsNonBranchingPre (boundaryCollarStep m P) m ∧
      IsCombinatorialBall (boundaryCollarStep m P) m := by
  have hfin := hc.isSimplicialMPrecomplex.1
  exact glueBoundaryList_invariant hfin hm (boundaryRidgeFinset m P).toList P
    (Finset.nodup_toList _)
    (fun s hs ↦ Finset.mem_toList.mp hs)
    (fun s hs ↦ (mem_boundaryRidgeFinset_iff hfin).mp (Finset.mem_toList.mp hs))
    (fun s _ τ hτ ↦ not_singleton_mem_iff_forall_notMem.mp (singleton_collarVertex_notMem hfin s)
      τ hτ)
    hfin hc hnb hball

private theorem incidentFacets_boundaryCollarStep_eq {m : ℕ}
    {P : PreAbstractSimplicialComplex ℕ} (hfin : P.faces.Finite) (ρ : Finset ℕ) :
    (boundaryCollarStep m P).incidentFacets m ρ =
      P.incidentFacets m ρ ∪
        {σ | ∃ s, P.IsBoundaryRidge m s ∧ σ = insert (collarVertex P s) s ∧ ρ ⊆ σ} := by
  ext σ
  rw [PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_union,
    PreAbstractSimplicialComplex.mem_incidentFacets_iff, Set.mem_ofPred_eq,
    mem_boundaryCollarStep_iff hfin]
  constructor
  · rintro ⟨hσ_step, hρσ, hσc⟩
    rcases hσ_step with hσP | ⟨s, hsB, -, hσsub⟩
    · exact Or.inl ⟨hσP, hρσ, hσc⟩
    · have hsP : s ∈ P := (PreAbstractSimplicialComplex.isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hsB).1).1
      have hsc : s.card = m := (PreAbstractSimplicialComplex.isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hsB).1).2
      have hv_not_s : collarVertex P s ∉ s :=
        not_singleton_mem_iff_forall_notMem.mp (singleton_collarVertex_notMem hfin s) s hsP
      have hcard_ins : (insert (collarVertex P s) s).card = m + 1 := by
        rw [Finset.card_insert_of_notMem hv_not_s, hsc]
      have hσ_eq : σ = insert (collarVertex P s) s :=
        Finset.eq_of_subset_of_card_le hσsub (by rw [hcard_ins, hσc])
      exact Or.inr ⟨s, hsB, hσ_eq, hρσ⟩
  · rintro (⟨hσP, hρσ, hσc⟩ | ⟨s, hsB, rfl, hρsub⟩)
    · exact ⟨Or.inl hσP, hρσ, hσc⟩
    · have hsP : s ∈ P := (PreAbstractSimplicialComplex.isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hsB).1).1
      have hsc : s.card = m := (PreAbstractSimplicialComplex.isRidge_iff.mp
        (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hsB).1).2
      have hv_not_s : collarVertex P s ∉ s :=
        not_singleton_mem_iff_forall_notMem.mp (singleton_collarVertex_notMem hfin s) s hsP
      have hcard_ins : (insert (collarVertex P s) s).card = m + 1 := by
        rw [Finset.card_insert_of_notMem hv_not_s, hsc]
      exact ⟨Or.inr ⟨s, hsB, Finset.insert_nonempty _ _, Finset.Subset.rfl⟩, hρsub, hcard_ins⟩

/-- Exact characterization of boundary $m$-ridges of `boundaryCollarStep m P`: they are precisely
the new $(m - 1)$-faces containing a fresh collar vertex `collarVertex P s` inside
`insert (collarVertex P s) s`. -/
theorem isBoundaryRidge_boundaryCollarStep_iff {m : ℕ} {P : PreAbstractSimplicialComplex ℕ}
    (hfin : P.faces.Finite) (hP : P.IsPure m) (hnb : IsNonBranchingPre P m) (ρ : Finset ℕ) :
    (boundaryCollarStep m P).IsBoundaryRidge m ρ ↔
      ∃ s, P.IsBoundaryRidge m s ∧ collarVertex P s ∈ ρ ∧ ρ.card = m ∧
        ρ ⊆ insert (collarVertex P s) s := by
  rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff, PreAbstractSimplicialComplex.isRidge_iff,
    incidentFacets_boundaryCollarStep_eq hfin ρ]
  constructor
  · rintro ⟨⟨hρ_step, hρc⟩, henc⟩
    rcases mem_boundaryCollarStep_iff hfin |>.mp hρ_step with hρP | ⟨s, hsB, -, hρsub⟩
    · exfalso
      have hridge : P.IsRidge m ρ := PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hρP, hρc⟩
      have hle2 : (P.incidentFacets m ρ).encard ≤ 2 := hnb hridge
      obtain ⟨τ, hτP, hρτ, hτc⟩ := hP.exists_coface hρP
      have hτ_inc : τ ∈ P.incidentFacets m ρ :=
        PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨hτP, hρτ, hτc⟩
      have hge1 : 1 ≤ (P.incidentFacets m ρ).encard :=
        Set.one_le_encard_iff_nonempty.mpr ⟨τ, hτ_inc⟩
      have heq_one_or_two :
          (P.incidentFacets m ρ).encard = 1 ∨ (P.incidentFacets m ρ).encard = 2 := by
        have hfin_inc : (P.incidentFacets m ρ).Finite :=
          PreAbstractSimplicialComplex.finite_incidentFacets_of_finite_faces hfin m ρ
        have hnc : ((P.incidentFacets m ρ).ncard : ℕ∞) = (P.incidentFacets m ρ).encard :=
          Set.Finite.cast_ncard_eq hfin_inc
        rw [← hnc] at hle2 hge1 ⊢
        have hn1 : 1 ≤ (P.incidentFacets m ρ).ncard := by exact_mod_cast hge1
        have hn2 : (P.incidentFacets m ρ).ncard ≤ 2 := by exact_mod_cast hle2
        rcases (by omega : (P.incidentFacets m ρ).ncard = 1 ∨
            (P.incidentFacets m ρ).ncard = 2) with h | h <;> simp [h]
      rcases heq_one_or_two with h1 | h2
      · have hρB : P.IsBoundaryRidge m ρ :=
          PreAbstractSimplicialComplex.isBoundaryRidge_iff.mpr ⟨hridge, h1⟩
        have hne : insert (collarVertex P ρ) ρ ≠ τ := fun heq ↦
          not_singleton_mem_iff_forall_notMem.mp (singleton_collarVertex_notMem hfin ρ)
            τ hτP (heq ▸ Finset.mem_insert_self _ _)
        have hpair : ({τ, insert (collarVertex P ρ) ρ} : Set (Finset ℕ)) ⊆
            P.incidentFacets m ρ ∪
              {σ | ∃ s, P.IsBoundaryRidge m s ∧ σ = insert (collarVertex P s) s ∧ ρ ⊆ σ} := by
          rintro η (rfl | rfl)
          · exact Or.inl hτ_inc
          · exact Or.inr ⟨ρ, hρB, rfl, Finset.subset_insert _ _⟩
        have hle := (Set.encard_pair hne.symm) ▸ Set.encard_mono hpair
        rw [henc] at hle
        norm_num at hle
      · have hsub : P.incidentFacets m ρ ⊆ P.incidentFacets m ρ ∪
            {σ | ∃ s, P.IsBoundaryRidge m s ∧ σ = insert (collarVertex P s) s ∧ ρ ⊆ σ} :=
          Set.subset_union_left
        have hle := h2 ▸ Set.encard_mono hsub
        rw [henc] at hle
        norm_num at hle
    · by_cases hvρ : collarVertex P s ∈ ρ
      · exact ⟨s, hsB, hvρ, hρc, hρsub⟩
      · exfalso
        have hρ_eq_s : ρ = s := by
          have hsc : s.card = m := (PreAbstractSimplicialComplex.isRidge_iff.mp
            (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hsB).1).2
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hsc, hρc])
          rcases Finset.mem_insert.mp (hρsub hx) with rfl | hxs
          · exact (hvρ hx).elim
          · exact hxs
        subst hρ_eq_s
        obtain ⟨τ, hτ⟩ := Set.encard_eq_one.mp
          (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hsB).2
        have hne : insert (collarVertex P ρ) ρ ≠ τ := fun heq ↦ by
          have hτP : τ ∈ P := (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
            (hτ ▸ Set.mem_singleton τ)).1
          exact not_singleton_mem_iff_forall_notMem.mp (singleton_collarVertex_notMem hfin ρ)
            τ hτP (heq ▸ Finset.mem_insert_self _ _)
        have hpair : ({τ, insert (collarVertex P ρ) ρ} : Set (Finset ℕ)) ⊆
            P.incidentFacets m ρ ∪
              {σ | ∃ s, P.IsBoundaryRidge m s ∧ σ = insert (collarVertex P s) s ∧ ρ ⊆ σ} := by
          rintro η (rfl | rfl)
          · exact Or.inl (hτ ▸ Set.mem_singleton _)
          · exact Or.inr ⟨ρ, hsB, rfl, Finset.subset_insert _ _⟩
        have h2 := (Set.encard_pair hne.symm) ▸ Set.encard_mono hpair
        rw [henc] at h2
        norm_num at h2
  · rintro ⟨s, hsB, hvρ, hρc, hρsub⟩
    have hnew_empty : P.incidentFacets m ρ = ∅ := by
      ext σ
      simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hσP hρσ _
      exact not_singleton_mem_iff_forall_notMem.mp (singleton_collarVertex_notMem hfin s)
        σ hσP (hρσ hvρ)
    have huniq_col :
        {σ | ∃ t, P.IsBoundaryRidge m t ∧ σ = insert (collarVertex P t) t ∧ ρ ⊆ σ} =
          {insert (collarVertex P s) s} := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, htB, rfl, hρt⟩
        have hmem := hρt hvρ
        rcases Finset.mem_insert.mp hmem with heqv | hmem_t
        · obtain rfl := collarVertex_injective P heqv
          rfl
        · exfalso
          have htP : t ∈ P := (PreAbstractSimplicialComplex.isRidge_iff.mp
            (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp htB).1).1
          have hlt := lt_collarBase_of_mem hfin htP hmem_t
          simp only [collarVertex] at hlt
          omega
      · rintro rfl
        exact ⟨s, hsB, rfl, hρsub⟩
    rw [hnew_empty, Set.empty_union, huniq_col, Set.encard_singleton]
    exact ⟨⟨(mem_boundaryCollarStep_iff hfin).mpr
      (Or.inr ⟨s, hsB, ⟨_, hvρ⟩, hρsub⟩), hρc⟩, rfl⟩

/-- Auxiliary 0-indexed sequence underlying `familyXPre`. -/
def familyXPreAux (m : ℕ) : ℕ → PreAbstractSimplicialComplex ℕ
  | 0 => PreAbstractSimplicialComplex.simplex (Finset.range (m + 1))
  | n + 1 => boundaryCollarStep m (familyXPreAux m n)

/-- Recursive 1-indexed precomplex family $X_k$ ($k \ge 1$): $X_1 = \Sigma^m$ and
$X_{k+1} = \mathrm{boundaryCollarStep}\; m\; X_k$. -/
def familyXPre (m k : ℕ) : PreAbstractSimplicialComplex ℕ :=
  familyXPreAux m (k - 1)

@[simp]
theorem familyXPre_one (m : ℕ) :
    familyXPre m 1 = PreAbstractSimplicialComplex.simplex (Finset.range (m + 1)) := by
  rfl

theorem familyXPre_succ (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    familyXPre m (k + 1) = boundaryCollarStep m (familyXPre m k) := by
  cases k with
  | zero => omega
  | succ n => rfl

/-- Ambient vertex subtype of `familyXPre m k` (inherits `LinearOrder` and `DecidableEq`). -/
abbrev familyXVert (m k : ℕ) : Type :=
  {v : ℕ // ({v} : Finset ℕ) ∈ familyXPre m k}

/-- The $k$-th boundary-collar $m$-ball $X_k$ ($1 \le k$) as an `AbstractSimplicialComplex` over
its active vertex set `familyXVert m k`. -/
def familyX (m k : ℕ) : AbstractSimplicialComplex (familyXVert m k) where
  faces := {σ : Finset (familyXVert m k) | σ.image Subtype.val ∈ familyXPre m k}
  isRelLowerSet_faces := fun {σ} hσ ↦ by
    have hσ' := (familyXPre m k).isRelLowerSet_faces hσ
    exact ⟨Finset.image_nonempty.mp hσ'.1, fun τ hτ hτne ↦
      hσ'.2 (Finset.image_subset_image hτ) (hτne.image Subtype.val)⟩
  singleton_mem := fun v ↦ by
    change ({v} : Finset (familyXVert m k)).image Subtype.val ∈ familyXPre m k
    simpa using v.2

@[simp, grind =]
theorem mem_familyX_iff {m k : ℕ} {σ : Finset (familyXVert m k)} :
    σ ∈ familyX m k ↔ σ.image Subtype.val ∈ familyXPre m k := by
  rfl

/-- Lifting `familyX m k` along `Subtype.val : familyXVert m k → ℕ` recovers `familyXPre m k`. -/
theorem toPreAbstractSimplicialComplex_familyX_map (m k : ℕ) :
    (familyX m k).toPreAbstractSimplicialComplex.map Subtype.val = familyXPre m k := by
  apply SetLike.ext
  intro τ
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact (mem_familyX_iff.mp hσ)
  · intro hτ
    have hsub : ∀ x ∈ τ, ({x} : Finset ℕ) ∈ familyXPre m k := fun x hx ↦
      PreAbstractSimplicialComplex.singleton_mem_of_mem hτ hx
    let σ : Finset (familyXVert m k) := τ.attach.image fun x ↦ ⟨x.1, hsub x.1 x.2⟩
    have himg : σ.image Subtype.val = τ := by
      ext a
      simp only [σ, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨⟨x, hxt⟩, rfl⟩, rfl⟩; exact hxt
      · intro ha; exact ⟨⟨a, hsub a ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
    refine ⟨σ, mem_familyX_iff.mpr (himg ▸ hτ), himg⟩

private theorem familyXPreAux_properties (m : ℕ) (hm : 1 ≤ m) :
    ∀ n : ℕ,
      (familyXPreAux m n).faces.Finite ∧
        IsConstructiblePre (familyXPreAux m n) m ∧
        IsNonBranchingPre (familyXPreAux m n) m ∧
        IsCombinatorialBall (familyXPreAux m n) m
  | 0 => by
    rw [familyXPreAux]
    have hcard : (Finset.range (m + 1)).card = m + 1 := Finset.card_range (m + 1)
    refine ⟨PreAbstractSimplicialComplex.finite_faces_simplex _,
      .simplex hcard, fun ρ hρ ↦ ?_,
      PreAbstractSimplicialComplex.isCombinatorialBall_simplex hcard⟩
    have hweak := (PreAbstractSimplicialComplex.isPseudomanifold_simplex hcard).isWeakPseudomanifold
    exact (PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hweak).2 hρ
  | n + 1 => by
    obtain ⟨-, hc, hnb, hball⟩ := familyXPreAux_properties m hm n
    exact boundaryCollarStep_properties hm hc hnb hball

/-- Precomplex properties of `familyXPre m k` for `1 ≤ m` and `1 ≤ k`. -/
theorem familyXPre_properties (m k : ℕ) (hm : 1 ≤ m) :
    (familyXPre m k).faces.Finite ∧
      IsConstructiblePre (familyXPre m k) m ∧
      IsNonBranchingPre (familyXPre m k) m ∧
      IsCombinatorialBall (familyXPre m k) m :=
  familyXPreAux_properties m hm (k - 1)

private def pullbackPre (m k : ℕ) (P : PreAbstractSimplicialComplex ℕ) :
    PreAbstractSimplicialComplex (familyXVert m k) where
  faces := {σ : Finset (familyXVert m k) | σ.image Subtype.val ∈ P}
  isRelLowerSet_faces := fun {σ} hσ ↦ by
    have hσ' := P.isRelLowerSet_faces hσ
    exact ⟨Finset.image_nonempty.mp hσ'.1, fun τ hτ hτne ↦
      hσ'.2 (Finset.image_subset_image hτ) (hτne.image Subtype.val)⟩

private theorem isConstructiblePre_of_map_val_eq (m k : ℕ) :
    ∀ {P : PreAbstractSimplicialComplex ℕ} {d : ℕ},
      P ≤ familyXPre m k → IsConstructiblePre P d →
      IsConstructiblePre (pullbackPre m k P) d := by
  intro P d hsub hP
  induction hP with
  | @simplex d₀ s hs =>
    have hsub_s : ∀ x ∈ s, ({x} : Finset ℕ) ∈ familyXPre m k := fun x hx ↦
      PreAbstractSimplicialComplex.singleton_mem_of_mem
        (hsub (PreAbstractSimplicialComplex.self_mem_simplex.mpr ⟨x, hx⟩)) hx
    let s' : Finset (familyXVert m k) := s.attach.image fun x ↦ ⟨x.1, hsub_s x.1 x.2⟩
    have himg : s'.image Subtype.val = s := by
      ext a
      simp only [s', Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩; exact hx
      · intro ha; exact ⟨⟨a, hsub_s a ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
    have hcard : s'.card = d₀ + 1 := by
      rw [← Finset.card_image_of_injective s' Subtype.val_injective, himg, hs]
    have heq : pullbackPre m k (PreAbstractSimplicialComplex.simplex s) =
        PreAbstractSimplicialComplex.simplex s' := by
      apply SetLike.ext
      intro σ
      change σ.image Subtype.val ∈ PreAbstractSimplicialComplex.simplex s ↔
        σ ∈ PreAbstractSimplicialComplex.simplex s'
      rw [PreAbstractSimplicialComplex.mem_simplex, PreAbstractSimplicialComplex.mem_simplex,
        ← himg, Finset.image_subset_image_iff Subtype.val_injective, Finset.image_nonempty]
    rw [heq]
    exact .simplex hcard
  | @union d₀ hd₀ P₁ P₂ h₁ h₂ h₁₂ ih₁ ih₂ ih₁₂ =>
    have hp₁ : P₁ ≤ familyXPre m k := le_trans le_sup_left hsub
    have hp₂ : P₂ ≤ familyXPre m k := le_trans le_sup_right hsub
    have hp₁₂ : P₁ ⊓ P₂ ≤ familyXPre m k := le_trans inf_le_left hp₁
    have hsup : pullbackPre m k (P₁ ⊔ P₂) = pullbackPre m k P₁ ⊔ pullbackPre m k P₂ := by
      apply SetLike.ext
      intro σ
      change σ.image Subtype.val ∈ P₁ ⊔ P₂ ↔
        σ.image Subtype.val ∈ P₁ ∨ σ.image Subtype.val ∈ P₂
      rw [PreAbstractSimplicialComplex.mem_sup]
    have hinf : pullbackPre m k (P₁ ⊓ P₂) = pullbackPre m k P₁ ⊓ pullbackPre m k P₂ := by
      apply SetLike.ext
      intro σ
      change σ.image Subtype.val ∈ P₁ ⊓ P₂ ↔
        σ.image Subtype.val ∈ P₁ ∧ σ.image Subtype.val ∈ P₂
      rw [PreAbstractSimplicialComplex.mem_inf]
    rw [hsup]
    refine .union hd₀ (ih₁ hp₁) (ih₂ hp₂) ?_
    rw [← hinf]
    exact ih₁₂ hp₁₂

/-- **Lemma 2.11** (`Comb_Boundary_Cheeger_Inequality.tex`, lines 471–477): `familyX m k` is
constructible in dimension $m$ for all $1 \le m$ and $k \ge 1$. -/
theorem isConstructible_familyX {m k : ℕ} (hm : 1 ≤ m) :
    IsConstructible (familyX m k) m := by
  have hc := (familyXPre_properties m k hm).2.1
  have hpre : (familyX m k).toPreAbstractSimplicialComplex = pullbackPre m k (familyXPre m k) := by
    apply SetLike.ext
    intro σ
    rfl
  rw [isConstructible_iff, hpre]
  exact isConstructiblePre_of_map_val_eq m k le_rfl hc

/-- `familyX m k` is a finite simplicial $m$-complex for all $1 \le m$. -/
theorem isSimplicialMComplex_familyX {m k : ℕ} (hm : 1 ≤ m) :
    IsSimplicialMComplex (familyX m k) m :=
  (isConstructible_familyX (k := k) hm).isSimplicialMComplex

/-- **Lemma 2.12** (`Comb_Boundary_Cheeger_Inequality.tex`, lines 479–485): `familyX m k` is
non-branching in dimension $m$ for all $1 \le m$ and $k \ge 1$. -/
theorem isNonBranching_familyX {m k : ℕ} (hm : 1 ≤ m) :
    IsNonBranching (familyX m k) m := by
  have hnb := (familyXPre_properties m k hm).2.2.1
  intro s hs
  obtain ⟨hs_mem, hs_card⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hs
  have hs_pre : (familyXPre m k).IsRidge m (s.image Subtype.val) :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr
      ⟨mem_familyX_iff.mp hs_mem, by rw [Finset.card_image_of_injective _ Subtype.val_injective,
        hs_card]⟩
  have hle := hnb hs_pre
  have hinj : Function.Injective (fun τ : Finset (familyXVert m k) ↦ τ.image Subtype.val) :=
    Finset.image_injective Subtype.val_injective
  have himg_sub : (fun τ : Finset (familyXVert m k) ↦ τ.image Subtype.val) ''
      (familyX m k).toPreAbstractSimplicialComplex.incidentFacets m s ⊆
      (familyXPre m k).incidentFacets m (s.image Subtype.val) := by
    rintro _ ⟨τ, hτ, rfl⟩
    obtain ⟨hτK, hsτ, hτc⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hτ
    exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
      ⟨mem_familyX_iff.mp hτK, Finset.image_subset_image hsτ,
        by rw [Finset.card_image_of_injective _ Subtype.val_injective, hτc]⟩
  rw [← hinj.encard_image]
  exact (Set.encard_mono himg_sub).trans hle

/-- `familyXPre m k` is a combinatorial $m$-ball for all $1 \le m$. -/
theorem isCombinatorialBall_familyXPre {m k : ℕ} (hm : 1 ≤ m) :
    IsCombinatorialBall (familyXPre m k) m :=
  (familyXPre_properties m k hm).2.2.2

/-- **Simplicial $m$-ball theorem** (line 487): `familyX m k` is a simplicial $m$-ball for all
$1 \le m$ and $k \ge 1$. -/
theorem isSimplicialBall_familyX {m k : ℕ} (hm : 1 ≤ m) :
    IsSimplicialBall (familyX m k) m := by
  have hM : IsSimplicialMComplex (familyX m k) m := isSimplicialMComplex_familyX hm
  have hball : IsCombinatorialBall (familyXPre m k) m := isCombinatorialBall_familyXPre hm
  refine ⟨hM, ?_⟩
  let e : familyXVert m k ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hrel : (familyX m k).toPreAbstractSimplicialComplex.PLHomeomorphic
      (familyXPre m k) := by
    have h1 := PreAbstractSimplicialComplex.PLHomeomorphic.relabeling
      (familyX m k).toPreAbstractSimplicialComplex e
    have heq : (familyX m k).toPreAbstractSimplicialComplex.map e = familyXPre m k :=
      toPreAbstractSimplicialComplex_familyX_map m k
    rwa [heq] at h1
  have htop_eq :
      (⊤ : AbstractSimplicialComplex (Fin (m + 1))).toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin (m + 1))) := by
    rw [AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.simplex_univ]
  have hpl : (familyX m k).toPreAbstractSimplicialComplex.PLHomeomorphic
      (⊤ : AbstractSimplicialComplex (Fin (m + 1))).toPreAbstractSimplicialComplex := by
    rw [htop_eq]
    exact hrel.trans hball.plHomeomorphic_standardSimplex
  obtain ⟨hreal, -⟩ :=
    PreAbstractSimplicialComplex.PLHomeomorphic.exists_homeomorph_realization hpl le_rfl
  have huniv :
      {x : (familyX m k).Realization |
          x.1.support ∈ (familyX m k).toPreAbstractSimplicialComplex} =
        Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (familyX m k).support_mem x
  let hfull : (familyX m k).Realization ≃ₜ
      {x : (familyX m k).Realization |
        x.1.support ∈ (familyX m k).toPreAbstractSimplicialComplex} :=
    (Homeomorph.Set.univ (familyX m k).Realization).symm.trans (Homeomorph.setCongr huniv.symm)
  exact ⟨hfull.trans (hreal.trans (AbstractSimplicialComplex.realizationTopHomeomorphClosedBall m))⟩

private theorem finite_familyXPreAux (m : ℕ) : ∀ n : ℕ, (familyXPreAux m n).faces.Finite
  | 0 => PreAbstractSimplicialComplex.finite_faces_simplex _
  | n + 1 => by
    have hfin := finite_familyXPreAux m n
    rw [familyXPreAux]
    let S := boundaryRidgeFinset m (familyXPreAux m n)
    have hsub : (boundaryCollarStep m (familyXPreAux m n)).faces ⊆
        (familyXPreAux m n).faces ∪
          ⋃ s ∈ (S : Set (Finset ℕ)),
            (PreAbstractSimplicialComplex.simplex
              (insert (collarVertex (familyXPreAux m n) s) s)).faces := by
      intro τ hτ
      rcases (mem_boundaryCollarStep_iff hfin).mp hτ with hτP | ⟨s, hsB, hne, hsub⟩
      · exact Set.mem_union_left _ hτP
      · refine Set.mem_union_right _ ?_
        rw [Set.mem_iUnion₂]
        exact ⟨s, (mem_boundaryRidgeFinset_iff hfin).mpr hsB,
          PreAbstractSimplicialComplex.mem_simplex.mpr ⟨hne, hsub⟩⟩
    refine Set.Finite.subset (hfin.union (S.finite_toSet.biUnion fun s _ ↦
      PreAbstractSimplicialComplex.finite_faces_simplex _)) hsub

/-- `familyXPre m k` has finitely many faces for all `m` and `k`. -/
theorem finite_familyXPre (m k : ℕ) : (familyXPre m k).faces.Finite :=
  finite_familyXPreAux m (k - 1)

/-- `familyX m k` has finitely many bundled faces for all `m` and `k`. -/
instance instFiniteFaceFamilyX (m k : ℕ) : Finite (TauCeti.SetLike.Face (familyX m k)) := by
  have _ : Finite (familyXPre m k).faces := (finite_familyXPre m k).to_subtype
  exact Finite.of_injective
    (fun σ : TauCeti.SetLike.Face (familyX m k) ↦
      (⟨σ.1.image Subtype.val, mem_familyX_iff.mp σ.2⟩ : (familyXPre m k).faces))
    fun _ _ h ↦ Subtype.ext (Finset.image_injective Subtype.val_injective (congrArg Subtype.val h))

/-- Image of a face in `familyXPre m k` inside `familyXPre m (k + 1)`. -/
theorem mem_familyXPre_succ_of_mem {m k : ℕ} (hk : 1 ≤ k) {σ : Finset ℕ}
    (hσ : σ ∈ familyXPre m k) : σ ∈ familyXPre m (k + 1) := by
  rw [familyXPre_succ m hk]
  exact (mem_glueBoundaryList_iff _ _ _ _).mpr (Or.inl hσ)

end BoundaryCollarAndFamilyX

end Papers.arxiv_1209_5091

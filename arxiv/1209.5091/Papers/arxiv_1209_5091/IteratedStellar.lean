module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.BallGluing
public import Papers.arxiv_1209_5091.BuserCheeger
public import Papers.arxiv_1209_5091.DiameterRadius
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Realization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Iterated Facet Stellar Subdivision, Ball Preservation, and Orientability

Iterated facet stellar subdivision (Definition 2.15 of `arXiv:1209.5091`,
*A Cheeger-type inequality on simplicial complexes* by John Steenbergen, Caroline Klivans, and Sayan
Mukherjee): single-facet stellar characterization, `iteratedStellarSubdivision` over a list of
`(σ, w)` facet-vertex pairs, permutation invariance of iterated facet subdivision, preservation of
purity, finiteness, combinatorial $m$-balls, non-branching, boundary $m$-ridges, and integral
fundamental chains (orientability).

## Main declarations

- **Single-facet stellar characterization** (`Papers.arxiv_1209_5091`):
  `mem_stellarSubdivision_of_maximal_iff`, `facets_stellarSubdivision_of_maximal`,
  `incidentFacets_stellarSubdivision_of_facet`, `isBoundaryRidge_stellarSubdivision_iff_of_facet`,
  `isNonBranchingPre_stellarSubdivision_of_facet`.
- **Iterated facet stellar subdivision** (`Papers.arxiv_1209_5091`):
  `iteratedStellarSubdivision`, `mem_iteratedStellarSubdivision_iff`,
  `iteratedStellarSubdivision_perm`, `isPure_iteratedStellarSubdivision`,
  `finite_faces_iteratedStellarSubdivision`, `isCombinatorialBall_iteratedStellarSubdivision`,
  `isNonBranchingPre_iteratedStellarSubdivision`.
- **Fundamental-chain and orientability preservation** (`Papers.arxiv_1209_5091`):
  `activeVert`, `activeComplex`, `liftActiveFace`,
  `exists_isFundamentalChain_activeComplex_stellarSubdivision`,
  `isOrientablePseudomanifold_activeComplex_stellarSubdivision`,
  `isOrientablePseudomanifold_activeComplex_iteratedStellarSubdivision`,
  `isOrientableMComplex_activeComplex_of_isOrientablePseudomanifold`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.6, Definition 2.15 (lines 518–523): stellar subdivision
    along a top-dimensional simplex $\sigma$ and iterated stellar subdivision along pairwise
    distinct facets.
  - Section 2.6 (lines 525, 567): preservation of simplicial $m$-balls, non-branching, and
    orientability under iterated stellar subdivision of $m$-simplices.

## Formalization Notes

None.
-/

public section

noncomputable section

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-! ### 1. Single-facet stellar subdivision, incident facets, and non-branching -/

section SingleFacetStellar

variable {ι : Type u}

/-- Active-vertex freshness characterization: `{w} ∉ P` iff `w` occurs in no face of `P`. -/
theorem singleton_notMem_iff_forall_notMem {P : PreAbstractSimplicialComplex ι} {w : ι} :
    ({w} : Finset ι) ∉ P ↔ ∀ τ ∈ P, w ∉ τ :=
  ⟨fun hw _ hτ hwτ ↦ hw (PreAbstractSimplicialComplex.singleton_mem_of_mem hτ hwτ),
    fun h hw ↦ h {w} hw (Finset.mem_singleton_self w)⟩

/-- Under a pure-dimension bound `∀ τ ∈ P, τ.card ≤ m + 1`, any `σ ∈ P` of cardinality `m + 1`
is maximal (`∀ τ ∈ P, σ ⊆ τ → τ = σ`). -/
theorem maximal_of_card_eq_succ {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hle : ∀ τ ∈ P, τ.card ≤ m + 1) {σ : Finset ι} (hσcard : σ.card = m + 1) :
    ∀ τ ∈ P, σ ⊆ τ → τ = σ := by
  intro τ hτP hστ
  exact (Finset.eq_of_subset_of_card_le hστ ((hle τ hτP).trans_eq hσcard.symm)).symm

variable [DecidableEq ι]

/-- Exact face characterization for stellar subdivision along a maximal face `σ` of `P`
(`∀ τ ∈ P, σ ⊆ τ → τ = σ`): faces either avoid `w` and `σ`, or contain `w` with `τ.erase w ⊂ σ`.
-/
theorem mem_stellarSubdivision_of_maximal_iff {P : PreAbstractSimplicialComplex ι}
    {σ : Finset ι} (hσP : σ ∈ P) (hmax : ∀ τ ∈ P, σ ⊆ τ → τ = σ) (w : ι) (τ : Finset ι) :
    τ ∈ stellarSubdivision P σ w ↔
      (w ∉ τ ∧ τ ∈ P ∧ ¬ σ ⊆ τ) ∨ (w ∈ τ ∧ τ.erase w ⊂ σ) := by
  rw [mem_stellarSubdivision_iff]
  refine or_congr_right (and_congr_right fun _ ↦ ?_)
  refine ⟨fun ⟨hnsub, hunion⟩ ↦ ?_, fun hssub ↦ ?_⟩
  · have heq : τ.erase w ∪ σ = σ := hmax _ hunion Finset.subset_union_right
    have hsub : τ.erase w ⊆ σ := heq ▸ Finset.subset_union_left
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnsub (h ▸ Finset.Subset.rfl)⟩
  · refine ⟨fun hsub ↦ ?_, ?_⟩
    · exact hssub.not_subset hsub
    · rwa [Finset.union_eq_right.mpr hssub.subset]

/-- Explicit facet characterization (**Definition 2.15**, lines 518–521): when `σ ∈ P` has
cardinality `m + 1`, all faces of `P` have cardinality `≤ m + 1`, and `{w} ∉ P`, the
`m`-simplices of `stellarSubdivision P σ w` are precisely the `m`-simplices of `P` other than `σ`
together with `insert w (σ.erase v)` for `v ∈ σ`. -/
theorem facets_stellarSubdivision_of_maximal {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hle : ∀ τ ∈ P, τ.card ≤ m + 1) {σ : Finset ι} (hσP : σ ∈ P) (hσcard : σ.card = m + 1)
    {w : ι} (hwP : ({w} : Finset ι) ∉ P) (τ : Finset ι) :
    (τ ∈ stellarSubdivision P σ w ∧ τ.card = m + 1) ↔
      (τ ∈ P ∧ τ.card = m + 1 ∧ τ ≠ σ) ∨ ∃ v ∈ σ, τ = insert w (σ.erase v) := by
  have hwσ : w ∉ σ := singleton_notMem_iff_forall_notMem.mp hwP σ hσP
  have hmax := maximal_of_card_eq_succ hle hσcard
  rw [mem_stellarSubdivision_of_maximal_iff hσP hmax w τ]
  constructor
  · rintro ⟨(⟨_, hτP, hnsub⟩ | ⟨hwτ, hssub⟩), hτc⟩
    · refine Or.inl ⟨hτP, hτc, fun h ↦ hnsub (h ▸ Finset.Subset.rfl)⟩
    · obtain ⟨v, hvσ, hv_not⟩ := Finset.exists_of_ssubset hssub
      have hsub : τ.erase w ⊆ σ.erase v :=
        Finset.subset_erase.mpr ⟨hssub.subset, hv_not⟩
      have hcard_er : (τ.erase w).card = m := by
        rw [Finset.card_erase_of_mem hwτ, hτc]; omega
      have hcard_σv : (σ.erase v).card = m := by
        rw [Finset.card_erase_of_mem hvσ, hσcard]; omega
      have her_eq : τ.erase w = σ.erase v :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er, hcard_σv])
      refine Or.inr ⟨v, hvσ, ?_⟩
      rw [← Finset.insert_erase hwτ, her_eq]
  · rintro (⟨hτP, hτc, hne⟩ | ⟨v, hvσ, rfl⟩)
    · have hwτ : w ∉ τ := singleton_notMem_iff_forall_notMem.mp hwP τ hτP
      have hnsub : ¬ σ ⊆ τ := fun hsub ↦ hne (hmax τ hτP hsub)
      exact ⟨Or.inl ⟨hwτ, hτP, hnsub⟩, hτc⟩
    · have hw_er : w ∉ σ.erase v := fun h ↦ hwσ (Finset.erase_subset v σ h)
      refine ⟨Or.inr ⟨Finset.mem_insert_self w _, ?_⟩, ?_⟩
      · rw [Finset.erase_insert hw_er]
        exact Finset.erase_ssubset hvσ
      · rw [Finset.card_insert_of_notMem hw_er, Finset.card_erase_of_mem hvσ, hσcard]
        omega

/-- Every face of `stellarSubdivision P σ w` still has cardinality at most `m + 1` when `σ ∈ P`
is an `m`-facet and all faces of `P` have cardinality at most `m + 1`. -/
theorem card_le_of_mem_stellarSubdivision {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hle : ∀ τ ∈ P, τ.card ≤ m + 1) {σ : Finset ι} (hσP : σ ∈ P) (hσcard : σ.card = m + 1)
    {w : ι} {τ : Finset ι} (hτ : τ ∈ stellarSubdivision P σ w) : τ.card ≤ m + 1 := by
  have hmax := maximal_of_card_eq_succ hle hσcard
  rcases (mem_stellarSubdivision_of_maximal_iff hσP hmax w τ).mp hτ with
    ⟨_, hτP, _⟩ | ⟨hwτ, hssub⟩
  · exact hle τ hτP
  · have hlt : (τ.erase w).card < σ.card := Finset.card_lt_card hssub
    have hcard_er : (τ.erase w).card + 1 = τ.card := by
      rw [Finset.card_erase_of_mem hwτ]
      have hpos : 0 < τ.card := Finset.card_pos.mpr ⟨w, hwτ⟩
      omega
    omega

/-- Incident `m`-facets of an `m`-ridge `ρ` after single-facet stellar subdivision along `σ`. -/
theorem incidentFacets_stellarSubdivision_of_facet {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hle : ∀ τ ∈ P, τ.card ≤ m + 1) {σ : Finset ι} (hσP : σ ∈ P) (hσcard : σ.card = m + 1)
    {w : ι} (hwP : ({w} : Finset ι) ∉ P) {ρ : Finset ι} (hρcard : ρ.card = m) :
    (stellarSubdivision P σ w).incidentFacets m ρ =
      if w ∈ ρ then
        if ρ.erase w ⊆ σ then
          (((σ \ ρ.erase w).image (fun v ↦ insert w (σ.erase v)) : Finset (Finset ι)) :
            Set (Finset ι))
        else ∅
      else if ρ ⊆ σ then
        insert (insert w ρ) (P.incidentFacets m ρ \ {σ})
      else
        P.incidentFacets m ρ := by
  have hwσ : w ∉ σ := singleton_notMem_iff_forall_notMem.mp hwP σ hσP
  ext τ
  simp only [mem_incidentFacets_iff]
  by_cases hwρ : w ∈ ρ
  · simp only [hwρ, ↓reduceIte]
    by_cases hsub : ρ.erase w ⊆ σ
    · simp only [hsub, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨hτ_sub, hρτ, hτc⟩
        rcases (facets_stellarSubdivision_of_maximal hle hσP hσcard hwP τ).mp
            ⟨hτ_sub, hτc⟩ with ⟨hτP, _, _⟩ | ⟨v, hvσ, rfl⟩
        · exact (singleton_notMem_iff_forall_notMem.mp hwP τ hτP (hρτ hwρ)).elim
        · refine ⟨v, ⟨hvσ, fun hv_er ↦ ?_⟩, rfl⟩
          have hvτ : v ∈ insert w (σ.erase v) := hρτ (Finset.mem_erase.mp hv_er).2
          rcases Finset.mem_insert.mp hvτ with rfl | hv_mem
          · exact hwσ hvσ
          · exact (Finset.mem_erase.mp hv_mem).1 rfl
      · rintro ⟨v, ⟨hvσ, hv_not⟩, rfl⟩
        have hv_mem := (facets_stellarSubdivision_of_maximal hle hσP hσcard hwP
          (insert w (σ.erase v))).mpr (Or.inr ⟨v, hvσ, rfl⟩)
        refine ⟨hv_mem.1, fun x hx ↦ ?_, hv_mem.2⟩
        by_cases hxw : x = w
        · subst hxw; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun hxv ↦ ?_, ?_⟩)
          · exact hv_not (hxv ▸ Finset.mem_erase.mpr ⟨hxw, hx⟩)
          · exact hsub (Finset.mem_erase.mpr ⟨hxw, hx⟩)
    · simp only [hsub, ↓reduceIte]
      change (τ ∈ stellarSubdivision P σ w ∧ ρ ⊆ τ ∧ τ.card = m + 1) ↔ False
      simp only [iff_false]
      rintro ⟨hτ_sub, hρτ, hτc⟩
      rcases (facets_stellarSubdivision_of_maximal hle hσP hσcard hwP τ).mp
          ⟨hτ_sub, hτc⟩ with ⟨hτP, _, _⟩ | ⟨v, _, rfl⟩
      · exact singleton_notMem_iff_forall_notMem.mp hwP τ hτP (hρτ hwρ)
      · apply hsub
        intro x hx
        have hx_er := Finset.mem_erase.mp hx
        rcases Finset.mem_insert.mp (hρτ hx_er.2) with rfl | hx_σ
        · exact (hx_er.1 rfl).elim
        · exact Finset.erase_subset v σ hx_σ
  · simp only [hwρ, ↓reduceIte]
    by_cases hρσ : ρ ⊆ σ
    · simp only [hρσ, ↓reduceIte, Set.mem_insert_iff, Set.mem_sdiff, mem_incidentFacets_iff,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hτ_sub, hρτ, hτc⟩
        rcases (facets_stellarSubdivision_of_maximal hle hσP hσcard hwP τ).mp
            ⟨hτ_sub, hτc⟩ with ⟨hτP, _, hτne⟩ | ⟨v, hvσ, rfl⟩
        · exact Or.inr ⟨⟨hτP, hρτ, hτc⟩, hτne⟩
        · have hv_not_ρ : v ∉ ρ := fun hvρ ↦ by
            rcases Finset.mem_insert.mp (hρτ hvρ) with rfl | hv_er
            · exact hwρ hvρ
            · exact (Finset.mem_erase.mp hv_er).1 rfl
          have hsub_er : ρ ⊆ σ.erase v := Finset.subset_erase.mpr ⟨hρσ, hv_not_ρ⟩
          have hcard_er : (σ.erase v).card = m := by
            rw [Finset.card_erase_of_mem hvσ, hσcard]; omega
          have heq_er : ρ = σ.erase v :=
            Finset.eq_of_subset_of_card_le hsub_er (by rw [hcard_er, hρcard])
          exact Or.inl (by rw [heq_er])
      · rintro (rfl | ⟨⟨hτP, hρτ, hτc⟩, hτne⟩)
        · obtain ⟨v, hvσ, hv_not_ρ⟩ : ∃ v ∈ σ, v ∉ ρ := by
            have hlt : ρ.card < σ.card := by omega
            exact Finset.exists_mem_notMem_of_card_lt_card hlt
          have hcard_er : (σ.erase v).card = m := by
            rw [Finset.card_erase_of_mem hvσ, hσcard]; omega
          have heq_er : ρ = σ.erase v :=
            Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr ⟨hρσ, hv_not_ρ⟩)
              (by rw [hcard_er, hρcard])
          have hv_mem := (facets_stellarSubdivision_of_maximal hle hσP hσcard hwP
            (insert w (σ.erase v))).mpr (Or.inr ⟨v, hvσ, rfl⟩)
          refine ⟨heq_er ▸ hv_mem.1, Finset.subset_insert w ρ, ?_⟩
          simpa [heq_er] using hv_mem.2
        · have hmem := (facets_stellarSubdivision_of_maximal hle hσP hσcard hwP τ).mpr
            (Or.inl ⟨hτP, hτc, hτne⟩)
          exact ⟨hmem.1, hρτ, hτc⟩
    · simp only [hρσ, ↓reduceIte, mem_incidentFacets_iff]
      constructor
      · rintro ⟨hτ_sub, hρτ, hτc⟩
        rcases (facets_stellarSubdivision_of_maximal hle hσP hσcard hwP τ).mp
            ⟨hτ_sub, hτc⟩ with ⟨hτP, _, _⟩ | ⟨v, _, rfl⟩
        · exact ⟨hτP, hρτ, hτc⟩
        · exfalso
          apply hρσ
          intro x hx
          rcases Finset.mem_insert.mp (hρτ hx) with rfl | hx_er
          · exact (hwρ hx).elim
          · exact Finset.erase_subset v σ hx_er
      · rintro ⟨hτP, hρτ, hτc⟩
        have hτne : τ ≠ σ := fun heq ↦ hρσ (heq ▸ hρτ)
        have hmem := (facets_stellarSubdivision_of_maximal hle hσP hσcard hwP τ).mpr
          (Or.inl ⟨hτP, hτc, hτne⟩)
        exact ⟨hmem.1, hρτ, hτc⟩

/-- Boundary ridges avoiding `w` are preserved by single-facet stellar subdivision along `σ`, while
new `m`-ridges containing `w` are always interior (`encard = 2`, never boundary ridges) when
`1 ≤ m`. -/
theorem isBoundaryRidge_stellarSubdivision_iff_of_facet {P : PreAbstractSimplicialComplex ι}
    {m : ℕ} (hm : 1 ≤ m) (hle : ∀ τ ∈ P, τ.card ≤ m + 1) {σ : Finset ι} (hσP : σ ∈ P)
    (hσcard : σ.card = m + 1) {w : ι} (hwP : ({w} : Finset ι) ∉ P) (ρ : Finset ι) :
    (stellarSubdivision P σ w).IsBoundaryRidge m ρ ↔ w ∉ ρ ∧ P.IsBoundaryRidge m ρ := by
  have hwσ : w ∉ σ := singleton_notMem_iff_forall_notMem.mp hwP σ hσP
  have hmax := maximal_of_card_eq_succ hle hσcard
  rw [PreAbstractSimplicialComplex.isBoundaryRidge_iff, PreAbstractSimplicialComplex.isRidge_iff,
    PreAbstractSimplicialComplex.isBoundaryRidge_iff, PreAbstractSimplicialComplex.isRidge_iff]
  constructor
  · rintro ⟨⟨hρ_sub, hρc⟩, henc⟩
    rw [incidentFacets_stellarSubdivision_of_facet hle hσP hσcard hwP hρc] at henc
    by_cases hwρ : w ∈ ρ
    · exfalso
      simp only [hwρ, ↓reduceIte] at henc
      have hssub : ρ.erase w ⊂ σ := by
        rcases (mem_stellarSubdivision_of_maximal_iff hσP hmax w ρ).mp hρ_sub with
          ⟨hw_not, -, -⟩ | ⟨-, hss⟩
        · exact (hw_not hwρ).elim
        · exact hss
      simp only [hssub.subset, ↓reduceIte] at henc
      have hcard_er : (ρ.erase w).card = m - 1 := by
        rw [Finset.card_erase_of_mem hwρ, hρc]
      have hdiff_card : (σ \ ρ.erase w).card = 2 := by
        rw [Finset.card_sdiff_of_subset hssub.subset, hσcard, hcard_er]
        omega
      have hinj :
          Set.InjOn (fun v ↦ insert w (σ.erase v)) ((σ \ ρ.erase w : Finset ι) : Set ι) := by
        intro v₁ hv₁ v₂ _ heq
        rw [Finset.mem_coe, Finset.mem_sdiff] at hv₁
        have hv₁_not : v₁ ∉ insert w (σ.erase v₁) := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | hv_er
          · exact hwσ hv₁.1
          · exact (Finset.mem_erase.mp hv_er).1 rfl
        have hv₁_not₂ : v₁ ∉ insert w (σ.erase v₂) := by
          dsimp only at heq
          rwa [← heq]
        by_contra hne
        exact hv₁_not₂ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hv₁.1⟩))
      have himg_card : ((σ \ ρ.erase w).image (fun v ↦ insert w (σ.erase v))).card = 2 := by
        rw [Finset.card_image_of_injOn hinj, hdiff_card]
      rw [Set.encard_coe_eq_coe_finsetCard, himg_card] at henc
      norm_num at henc
    · refine ⟨hwρ, ⟨?_, hρc⟩, ?_⟩
      · exact ((mem_stellarSubdivision_iff_of_notMem hwρ).mp hρ_sub).1
      · simp only [hwρ, ↓reduceIte] at henc ⊢
        split_ifs at henc with hρσ
        · have hσ_mem : σ ∈ P.incidentFacets m ρ :=
            mem_incidentFacets_iff.mpr ⟨hσP, hρσ, hσcard⟩
          have hins_not : insert w ρ ∉ P.incidentFacets m ρ \ {σ} := fun hmem ↦
            singleton_notMem_iff_forall_notMem.mp hwP _ (mem_incidentFacets_iff.mp hmem.1).1
              (Finset.mem_insert_self w ρ)
          have hcard_ins :
              (insert (insert w ρ) (P.incidentFacets m ρ \ {σ})).encard =
                (P.incidentFacets m ρ \ {σ}).encard + 1 :=
            Set.encard_insert_of_notMem hins_not
          have hcard_diff : (P.incidentFacets m ρ \ {σ}).encard + 1 =
              (P.incidentFacets m ρ).encard :=
            Set.encard_sdiff_singleton_add_one hσ_mem
          rw [hcard_ins, hcard_diff] at henc
          exact henc
        · exact henc
  · rintro ⟨hwρ, ⟨hρP, hρc⟩, henc⟩
    have hnsub : ¬ σ ⊆ ρ := fun hsub ↦ by
      have := Finset.card_le_card hsub
      omega
    refine ⟨⟨(mem_stellarSubdivision_iff_of_notMem hwρ).mpr ⟨hρP, hnsub⟩, hρc⟩, ?_⟩
    rw [incidentFacets_stellarSubdivision_of_facet hle hσP hσcard hwP hρc]
    simp only [hwρ, ↓reduceIte]
    split_ifs with hρσ
    · have hσ_mem : σ ∈ P.incidentFacets m ρ :=
        mem_incidentFacets_iff.mpr ⟨hσP, hρσ, hσcard⟩
      have hins_not : insert w ρ ∉ P.incidentFacets m ρ \ {σ} := fun hmem ↦
        singleton_notMem_iff_forall_notMem.mp hwP _ (mem_incidentFacets_iff.mp hmem.1).1
          (Finset.mem_insert_self w ρ)
      rw [Set.encard_insert_of_notMem hins_not, Set.encard_sdiff_singleton_add_one hσ_mem]
      exact henc
    · exact henc

/-- Single-facet stellar subdivision preserves `IsNonBranchingPre P m` for `1 ≤ m`. -/
theorem isNonBranchingPre_stellarSubdivision_of_facet {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hle : ∀ τ ∈ P, τ.card ≤ m + 1) (hnb : IsNonBranchingPre P m)
    {σ : Finset ι} (hσP : σ ∈ P) (hσcard : σ.card = m + 1)
    {w : ι} (hwP : ({w} : Finset ι) ∉ P) :
    IsNonBranchingPre (stellarSubdivision P σ w) m := by
  have hmax := maximal_of_card_eq_succ hle hσcard
  rw [isNonBranchingPre_def]
  intro ρ hρ
  obtain ⟨hρ_sub, hρc⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  rw [incidentFacets_stellarSubdivision_of_facet hle hσP hσcard hwP hρc]
  by_cases hwρ : w ∈ ρ
  · simp only [hwρ, ↓reduceIte]
    have hssub : ρ.erase w ⊂ σ := by
      rcases (mem_stellarSubdivision_of_maximal_iff hσP hmax w ρ).mp hρ_sub with
        ⟨hw_not, -, -⟩ | ⟨-, hss⟩
      · exact (hw_not hwρ).elim
      · exact hss
    simp only [hssub.subset, ↓reduceIte]
    have hcard_er : (ρ.erase w).card = m - 1 := by
      rw [Finset.card_erase_of_mem hwρ, hρc]
    have hdiff_card : (σ \ ρ.erase w).card = 2 := by
      rw [Finset.card_sdiff_of_subset hssub.subset, hσcard, hcard_er]
      omega
    rw [Set.encard_coe_eq_coe_finsetCard]
    have hle2 : ((σ \ ρ.erase w).image (fun v ↦ insert w (σ.erase v))).card ≤
        (σ \ ρ.erase w).card := Finset.card_image_le
    rw [hdiff_card] at hle2
    exact_mod_cast hle2
  · have hρP : ρ ∈ P := ((mem_stellarSubdivision_iff_of_notMem hwρ).mp hρ_sub).1
    have hnb_ρ := (isNonBranchingPre_def P m).mp hnb
      (PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hρP, hρc⟩)
    simp only [hwρ, ↓reduceIte]
    split_ifs with hρσ
    · have hσ_mem : σ ∈ P.incidentFacets m ρ :=
        mem_incidentFacets_iff.mpr ⟨hσP, hρσ, hσcard⟩
      have hins_not : insert w ρ ∉ P.incidentFacets m ρ \ {σ} := fun hmem ↦
        singleton_notMem_iff_forall_notMem.mp hwP _ (mem_incidentFacets_iff.mp hmem.1).1
          (Finset.mem_insert_self w ρ)
      rw [Set.encard_insert_of_notMem hins_not, Set.encard_sdiff_singleton_add_one hσ_mem]
      exact hnb_ρ
    · exact hnb_ρ

end SingleFacetStellar

/-! ### 2. Iterated facet stellar subdivision and permutation invariance -/

section IteratedStellar

variable {ι : Type u} [DecidableEq ι]

/-- **Definition 2.15** (label: `def: Y_k`, `Comb_Boundary_Cheeger_Inequality.tex`, lines 518–523):
iterated stellar subdivision folding `PreAbstractSimplicialComplex.stellarSubdivision` across a
list of `(σ, w)` facet-vertex pairs. -/
def iteratedStellarSubdivision (P : PreAbstractSimplicialComplex ι)
    (pairs : List (Finset ι × ι)) : PreAbstractSimplicialComplex ι :=
  pairs.foldl (fun Q p ↦ PreAbstractSimplicialComplex.stellarSubdivision Q p.1 p.2) P

/-- Definitional equation for `iteratedStellarSubdivision`. -/
theorem iteratedStellarSubdivision_def (P : PreAbstractSimplicialComplex ι)
    (pairs : List (Finset ι × ι)) :
    iteratedStellarSubdivision P pairs =
      pairs.foldl (fun Q p ↦ PreAbstractSimplicialComplex.stellarSubdivision Q p.1 p.2) P := by
  simp only [iteratedStellarSubdivision]

@[simp]
theorem iteratedStellarSubdivision_nil (P : PreAbstractSimplicialComplex ι) :
    iteratedStellarSubdivision P [] = P := by
  simp only [iteratedStellarSubdivision_def, List.foldl_nil]

@[simp]
theorem iteratedStellarSubdivision_cons (P : PreAbstractSimplicialComplex ι)
    (p : Finset ι × ι) (pairs : List (Finset ι × ι)) :
    iteratedStellarSubdivision P (p :: pairs) =
      iteratedStellarSubdivision (stellarSubdivision P p.1 p.2) pairs := by
  simp only [iteratedStellarSubdivision_def, List.foldl_cons]

/-- Compatibility predicate for a list of `(σ, w)` pairs to be simultaneously subdividable maximal
`m`-facets of `P`: pairwise distinct `σ` of cardinality `m + 1` in `P`, and pairwise distinct
fresh vertices `w` outside `P` and outside all other `σ`. -/
def ValidFacetSubdivisionPairs (P : PreAbstractSimplicialComplex ι) (m : ℕ)
    (pairs : List (Finset ι × ι)) : Prop :=
  (∀ τ ∈ P, τ.card ≤ m + 1) ∧
    (pairs.map Prod.fst).Nodup ∧
    (pairs.map Prod.snd).Nodup ∧
    (∀ p ∈ pairs, p.1 ∈ P ∧ p.1.card = m + 1 ∧ ({p.2} : Finset ι) ∉ P)

omit [DecidableEq ι] in
/-- Definitional characterization of `ValidFacetSubdivisionPairs`. -/
theorem validFacetSubdivisionPairs_iff (P : PreAbstractSimplicialComplex ι) (m : ℕ)
    (pairs : List (Finset ι × ι)) :
    ValidFacetSubdivisionPairs P m pairs ↔
      (∀ τ ∈ P, τ.card ≤ m + 1) ∧ (pairs.map Prod.fst).Nodup ∧
        (pairs.map Prod.snd).Nodup ∧
        (∀ p ∈ pairs, p.1 ∈ P ∧ p.1.card = m + 1 ∧ ({p.2} : Finset ι) ∉ P) := by
  rfl

/-- Dropping the head pair from a `ValidFacetSubdivisionPairs` list preserves validity in the
one-step stellar subdivision. -/
theorem ValidFacetSubdivisionPairs.tail_stellarSubdivision
    {P : PreAbstractSimplicialComplex ι} {m : ℕ} {σ : Finset ι} {w : ι}
    {pairs : List (Finset ι × ι)} (h : ValidFacetSubdivisionPairs P m ((σ, w) :: pairs)) :
    ValidFacetSubdivisionPairs (stellarSubdivision P σ w) m pairs := by
  obtain ⟨hle, hfst, hsnd, hmem⟩ := h
  have hσ_mem : σ ∈ P := (hmem (σ, w) List.mem_cons_self).1
  have hσ_card : σ.card = m + 1 := (hmem (σ, w) List.mem_cons_self).2.1
  have hwP : ({w} : Finset ι) ∉ P := (hmem (σ, w) List.mem_cons_self).2.2
  have hfst_cons : σ ∉ pairs.map Prod.fst ∧ (pairs.map Prod.fst).Nodup :=
    List.nodup_cons.mp hfst
  have hsnd_cons : w ∉ pairs.map Prod.snd ∧ (pairs.map Prod.snd).Nodup :=
    List.nodup_cons.mp hsnd
  refine ⟨fun τ hτ ↦ card_le_of_mem_stellarSubdivision hle hσ_mem hσ_card hτ,
    hfst_cons.2, hsnd_cons.2, fun p hp ↦ ?_⟩
  obtain ⟨hp1P, hp1c, hp2P⟩ := hmem p (List.mem_cons_of_mem _ hp)
  have hne_fst : p.1 ≠ σ := fun heq ↦ hfst_cons.1 (heq ▸ List.mem_map_of_mem hp)
  have hne_snd : p.2 ≠ w := fun heq ↦ hsnd_cons.1 (heq ▸ List.mem_map_of_mem hp)
  have hw_not_p1 : w ∉ p.1 := singleton_notMem_iff_forall_notMem.mp hwP p.1 hp1P
  have hσ_not_p1 : ¬ σ ⊆ p.1 := fun hsub ↦
    hne_fst (maximal_of_card_eq_succ hle hσ_card p.1 hp1P hsub)
  refine ⟨(mem_stellarSubdivision_iff_of_notMem hw_not_p1).mpr ⟨hp1P, hσ_not_p1⟩, hp1c, ?_⟩
  rw [mem_stellarSubdivision_iff_of_notMem (by simp [hne_snd.symm])]
  exact fun h ↦ hp2P h.1

/-- Explicit face characterization (**Definition 2.15**) of `iteratedStellarSubdivision`: for any
valid list of `(σ, w)` facet-vertex pairs on `P`, `τ` belongs to
`iteratedStellarSubdivision P pairs` iff either `τ ∈ P` contains none of the subdivided facets
`σ`, or `τ` contains `w` for some `(σ, w) ∈ pairs` with `τ.erase w ⊂ σ`. -/
theorem mem_iteratedStellarSubdivision_iff {P : PreAbstractSimplicialComplex ι} {m : ℕ} :
    ∀ {pairs : List (Finset ι × ι)}, ValidFacetSubdivisionPairs P m pairs → ∀ τ : Finset ι,
      τ ∈ iteratedStellarSubdivision P pairs ↔
        (τ ∈ P ∧ ∀ p ∈ pairs, ¬ p.1 ⊆ τ) ∨
          ∃ p ∈ pairs, p.2 ∈ τ ∧ τ.erase p.2 ⊂ p.1
  | [], h, τ => by
    simp [iteratedStellarSubdivision_nil]
  | (σ, w) :: pairs, h, τ => by
    have hσ_mem : σ ∈ P := (h.2.2.2 (σ, w) List.mem_cons_self).1
    have hσ_card : σ.card = m + 1 := (h.2.2.2 (σ, w) List.mem_cons_self).2.1
    have hwP : ({w} : Finset ι) ∉ P := (h.2.2.2 (σ, w) List.mem_cons_self).2.2
    have hmax := maximal_of_card_eq_succ h.1 hσ_card
    have hw_not_p1 : ∀ p ∈ pairs, w ∉ p.1 := fun p hp ↦
      singleton_notMem_iff_forall_notMem.mp hwP p.1
        (h.2.2.2 p (List.mem_cons_of_mem _ hp)).1
    rw [iteratedStellarSubdivision_cons,
      mem_iteratedStellarSubdivision_iff h.tail_stellarSubdivision τ,
      mem_stellarSubdivision_of_maximal_iff hσ_mem hmax w τ]
    constructor
    · rintro (⟨(⟨hwτ, hτP, hσ_not_τ⟩ | ⟨hwτ, hτss⟩), hnone⟩ | ⟨p, hp, hwp, hp_ss⟩)
      · exact Or.inl ⟨hτP, fun q hq ↦ by
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hσ_not_τ
          · exact hnone q hq'⟩
      · refine Or.inr ⟨(σ, w), List.mem_cons_self, hwτ, hτss⟩
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hwp, hp_ss⟩
    · rintro (⟨hτP, hnone⟩ | ⟨p, hp, hwp, hp_ss⟩)
      · have hwτ : w ∉ τ := singleton_notMem_iff_forall_notMem.mp hwP τ hτP
        exact Or.inl ⟨Or.inl ⟨hwτ, hτP, hnone (σ, w) List.mem_cons_self⟩,
          fun q hq ↦ hnone q (List.mem_cons_of_mem _ hq)⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · refine Or.inl ⟨Or.inr ⟨hwp, hp_ss⟩, fun q hq ↦ ?_⟩
          intro hq_sub
          have hq_mem : q.1 ∈ P := (h.2.2.2 q (List.mem_cons_of_mem _ hq)).1
          have hq_card : q.1.card = m + 1 := (h.2.2.2 q (List.mem_cons_of_mem _ hq)).2.1
          have hq_ne : q.1 ≠ σ := fun heq ↦
            (List.nodup_cons.mp h.2.1).1 (List.mem_map.mpr ⟨q, hq, heq⟩)
          have hsub_σ : q.1 ⊆ σ := fun x hx ↦ by
            have hxτ := hq_sub hx
            have hxw : x ≠ w := fun h ↦ hw_not_p1 q hq (h ▸ hx)
            exact hp_ss.subset (Finset.mem_erase.mpr ⟨hxw, hxτ⟩)
          exact hq_ne ((maximal_of_card_eq_succ h.1 hq_card σ hσ_mem hsub_σ).symm)
        · exact Or.inr ⟨p, hp', hwp, hp_ss⟩

/-- Explicit `m`-facet characterization of `iteratedStellarSubdivision` (**Definition 2.15**):
the `m`-simplices are those of `P` not among `pairs.map Prod.fst`, together with the `m + 1`
subdivision simplices `insert w (σ.erase v)` (`v ∈ σ`) for each `(σ, w) ∈ pairs`. -/
theorem facets_iteratedStellarSubdivision {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    {pairs : List (Finset ι × ι)} (h : ValidFacetSubdivisionPairs P m pairs) (τ : Finset ι) :
    (τ ∈ iteratedStellarSubdivision P pairs ∧ τ.card = m + 1) ↔
      (τ ∈ P ∧ τ.card = m + 1 ∧ ∀ p ∈ pairs, τ ≠ p.1) ∨
        ∃ p ∈ pairs, ∃ v ∈ p.1, τ = insert p.2 (p.1.erase v) := by
  rw [mem_iteratedStellarSubdivision_iff h τ]
  constructor
  · rintro ⟨(⟨hτP, hnone⟩ | ⟨p, hp, hwp, hp_ss⟩), hτc⟩
    · refine Or.inl ⟨hτP, hτc, fun p hp heq ↦ hnone p hp (heq ▸ Finset.Subset.rfl)⟩
    · obtain ⟨v, hv, hv_not⟩ := Finset.exists_of_ssubset hp_ss
      have hp1c : p.1.card = m + 1 := (h.2.2.2 p hp).2.1
      have hsub : τ.erase p.2 ⊆ p.1.erase v := Finset.subset_erase.mpr ⟨hp_ss.subset, hv_not⟩
      have hcard_er : (τ.erase p.2).card = m := by
        rw [Finset.card_erase_of_mem hwp, hτc]; omega
      have hcard_p1 : (p.1.erase v).card = m := by
        rw [Finset.card_erase_of_mem hv, hp1c]; omega
      have heq_er : τ.erase p.2 = p.1.erase v :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_er, hcard_p1])
      refine Or.inr ⟨p, hp, v, hv, ?_⟩
      rw [← Finset.insert_erase hwp, heq_er]
  · rintro (⟨hτP, hτc, hne⟩ | ⟨p, hp, v, hv, rfl⟩)
    · refine ⟨Or.inl ⟨hτP, fun p hp hsub ↦ ?_⟩, hτc⟩
      exact hne p hp (maximal_of_card_eq_succ h.1 (h.2.2.2 p hp).2.1 τ hτP hsub)
    · obtain ⟨hp1P, hp1c, hp2P⟩ := h.2.2.2 p hp
      have hw_not_p1 : p.2 ∉ p.1 := singleton_notMem_iff_forall_notMem.mp hp2P p.1 hp1P
      have hw_not_er : p.2 ∉ p.1.erase v := fun hmem ↦ hw_not_p1 (Finset.erase_subset v p.1 hmem)
      refine ⟨Or.inr ⟨p, hp, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
      · rw [Finset.erase_insert hw_not_er]
        exact Finset.erase_ssubset hv
      · rw [Finset.card_insert_of_notMem hw_not_er, Finset.card_erase_of_mem hv, hp1c]
        omega

/-- Order independence (**Definition 2.15**): permuting a valid list of facet-vertex subdivision
pairs yields the exact same `PreAbstractSimplicialComplex`. -/
theorem iteratedStellarSubdivision_perm {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    {pairs₁ pairs₂ : List (Finset ι × ι)} (hperm : pairs₁.Perm pairs₂)
    (h₁ : ValidFacetSubdivisionPairs P m pairs₁) :
    iteratedStellarSubdivision P pairs₁ = iteratedStellarSubdivision P pairs₂ := by
  have h₂ : ValidFacetSubdivisionPairs P m pairs₂ := by
    obtain ⟨hle, hfst, hsnd, hmem⟩ := h₁
    exact ⟨hle, (hperm.map Prod.fst).nodup_iff.mp hfst,
      (hperm.map Prod.snd).nodup_iff.mp hsnd,
      fun p hp ↦ hmem p (hperm.mem_iff.mpr hp)⟩
  apply SetLike.ext
  intro τ
  rw [mem_iteratedStellarSubdivision_iff h₁ τ, mem_iteratedStellarSubdivision_iff h₂ τ]
  constructor
  · rintro (⟨hτP, hnone⟩ | ⟨p, hp, hwp, hss⟩)
    · exact Or.inl ⟨hτP, fun q hq ↦ hnone q (hperm.mem_iff.mpr hq)⟩
    · exact Or.inr ⟨p, hperm.mem_iff.mp hp, hwp, hss⟩
  · rintro (⟨hτP, hnone⟩ | ⟨p, hp, hwp, hss⟩)
    · exact Or.inl ⟨hτP, fun q hq ↦ hnone q (hperm.mem_iff.mp hq)⟩
    · exact Or.inr ⟨p, hperm.mem_iff.mpr hp, hwp, hss⟩

/-- Iterated facet stellar subdivision preserves finiteness of faces. -/
theorem finite_faces_iteratedStellarSubdivision {P : PreAbstractSimplicialComplex ι}
    (hfin : P.faces.Finite) :
    ∀ pairs : List (Finset ι × ι), (iteratedStellarSubdivision P pairs).faces.Finite
  | [] => hfin
  | (_, _) :: pairs =>
    finite_faces_iteratedStellarSubdivision (finite_faces_stellarSubdivision hfin) pairs

/-- Iterated facet stellar subdivision preserves purity in dimension `m`. -/
theorem isPure_iteratedStellarSubdivision {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hpure : P.IsPure m) :
    ∀ {pairs : List (Finset ι × ι)}, ValidFacetSubdivisionPairs P m pairs →
      (iteratedStellarSubdivision P pairs).IsPure m
  | [], _ => hpure
  | (σ, w) :: pairs, h => by
    have hwP : ({w} : Finset ι) ∉ P := (h.2.2.2 (σ, w) List.mem_cons_self).2.2
    exact isPure_iteratedStellarSubdivision (hpure.stellarSubdivision hwP)
      h.tail_stellarSubdivision

/-- Iterated facet stellar subdivision preserves the combinatorial `m`-ball property. -/
theorem isCombinatorialBall_iteratedStellarSubdivision {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hball : IsCombinatorialBall P m) :
    ∀ {pairs : List (Finset ι × ι)}, ValidFacetSubdivisionPairs P m pairs →
      IsCombinatorialBall (iteratedStellarSubdivision P pairs) m
  | [], _ => hball
  | (σ, w) :: pairs, h => by
    have hσP : σ ∈ P := (h.2.2.2 (σ, w) List.mem_cons_self).1
    have hwP : ({w} : Finset ι) ∉ P := (h.2.2.2 (σ, w) List.mem_cons_self).2.2
    exact isCombinatorialBall_iteratedStellarSubdivision (hball.stellarSubdivision hσP hwP)
      h.tail_stellarSubdivision

/-- Iterated facet stellar subdivision preserves `IsNonBranchingPre P m` for `1 ≤ m`. -/
theorem isNonBranchingPre_iteratedStellarSubdivision {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hnb : IsNonBranchingPre P m) :
    ∀ {pairs : List (Finset ι × ι)}, ValidFacetSubdivisionPairs P m pairs →
      IsNonBranchingPre (iteratedStellarSubdivision P pairs) m
  | [], _ => hnb
  | (σ, w) :: pairs, h => by
    have hσP : σ ∈ P := (h.2.2.2 (σ, w) List.mem_cons_self).1
    have hσc : σ.card = m + 1 := (h.2.2.2 (σ, w) List.mem_cons_self).2.1
    have hwP : ({w} : Finset ι) ∉ P := (h.2.2.2 (σ, w) List.mem_cons_self).2.2
    exact isNonBranchingPre_iteratedStellarSubdivision hm
      (isNonBranchingPre_stellarSubdivision_of_facet hm h.1 hnb hσP hσc hwP)
      h.tail_stellarSubdivision

/-- Boundary ridges preserved by `iteratedStellarSubdivision` when `1 ≤ m`: they are the
boundary `m`-ridges of `P` containing none of the added vertices `p.2`. -/
theorem isBoundaryRidge_iteratedStellarSubdivision_iff {P : PreAbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) :
    ∀ {pairs : List (Finset ι × ι)}, ValidFacetSubdivisionPairs P m pairs → ∀ ρ : Finset ι,
      (iteratedStellarSubdivision P pairs).IsBoundaryRidge m ρ ↔
        (∀ p ∈ pairs, p.2 ∉ ρ) ∧ P.IsBoundaryRidge m ρ
  | [], _, ρ => by simp
  | (σ, w) :: pairs, h, ρ => by
    have hσP : σ ∈ P := (h.2.2.2 (σ, w) List.mem_cons_self).1
    have hσc : σ.card = m + 1 := (h.2.2.2 (σ, w) List.mem_cons_self).2.1
    have hwP : ({w} : Finset ι) ∉ P := (h.2.2.2 (σ, w) List.mem_cons_self).2.2
    rw [iteratedStellarSubdivision_cons,
      isBoundaryRidge_iteratedStellarSubdivision_iff hm h.tail_stellarSubdivision ρ,
      isBoundaryRidge_stellarSubdivision_iff_of_facet hm h.1 hσP hσc hwP ρ]
    simp [and_assoc, and_left_comm]

end IteratedStellar

/-! ### 3. Fundamental-chain and orientability preservation under facet subdivision -/

section OrientabilitySubdivision

open TauCeti

/-- Active vertex type of a simplicial precomplex `P`: those vertices `v : ι` whose singleton
`{v}` belongs to `P`. -/
abbrev activeVert {ι : Type u} (P : PreAbstractSimplicialComplex ι) : Type u :=
  {v : ι // ({v} : Finset ι) ∈ P}

/-- Abstract simplicial complex obtained by restricting `P` to its active vertex set
`activeVert P`. -/
def activeComplex {ι : Type u} (P : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex (activeVert P) where
  faces := {σ : Finset (activeVert P) |
    σ.map (Function.Embedding.subtype fun v : ι ↦ ({v} : Finset ι) ∈ P) ∈ P}
  isRelLowerSet_faces := fun {σ} hσ ↦ by
    have hσ' := P.isRelLowerSet_faces hσ
    exact ⟨Finset.map_nonempty.mp hσ'.1, fun τ hτ hτne ↦
      hσ'.2 (Finset.map_subset_map.mpr hτ) hτne.map⟩
  singleton_mem := fun v ↦ by
    simpa only [Set.mem_ofPred_eq, Finset.map_singleton, Function.Embedding.coe_subtype] using v.2

@[simp, grind =]
theorem mem_activeComplex_iff {ι : Type u} [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {σ : Finset (activeVert P)} :
    σ ∈ activeComplex P ↔ σ.image Subtype.val ∈ P := by
  change σ.map (Function.Embedding.subtype _) ∈ P ↔ _
  rw [Finset.map_eq_image]
  rfl

/-- Lift a face `ρ ∈ P` to a `Finset (activeVert P)` using `Subtype.val`. -/
def liftActiveFace {ι : Type u} [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    (ρ : Finset ι) (hρ : ρ ∈ P) : Finset (activeVert P) :=
  ρ.attach.image fun x ↦ ⟨x.1, PreAbstractSimplicialComplex.singleton_mem_of_mem hρ x.2⟩

@[simp]
theorem liftActiveFace_image_val {ι : Type u} [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {ρ : Finset ι} (hρ : ρ ∈ P) :
    (liftActiveFace ρ hρ).image Subtype.val = ρ := by
  ext a
  simp only [liftActiveFace, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨_, ⟨⟨x, hxr⟩, rfl⟩, rfl⟩; exact hxr
  · intro ha
    exact ⟨⟨a, PreAbstractSimplicialComplex.singleton_mem_of_mem hρ ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩

theorem liftActiveFace_mem {ι : Type u} [DecidableEq ι] {P : PreAbstractSimplicialComplex ι}
    {ρ : Finset ι} (hρ : ρ ∈ P) :
    liftActiveFace ρ hρ ∈ activeComplex P := by
  rw [mem_activeComplex_iff, liftActiveFace_image_val]
  exact hρ

theorem toPreAbstractSimplicialComplex_activeComplex_map {ι : Type u} [DecidableEq ι]
    (P : PreAbstractSimplicialComplex ι) :
    (activeComplex P).toPreAbstractSimplicialComplex.map Subtype.val = P := by
  apply SetLike.ext
  intro τ
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ hEq ▸ (mem_activeComplex_iff.mp hσ), fun hτ ↦
    ⟨liftActiveFace τ hτ, liftActiveFace_mem hτ, liftActiveFace_image_val hτ⟩⟩

theorem finite_faces_activeComplex_iff {ι : Type u} {P : PreAbstractSimplicialComplex ι} :
    (activeComplex P).faces.Finite ↔ P.faces.Finite := by
  classical
  rw [← PreAbstractSimplicialComplex.finite_faces_map_iff_of_injective
    (K := (activeComplex P).toPreAbstractSimplicialComplex) Subtype.val Subtype.val_injective,
    toPreAbstractSimplicialComplex_activeComplex_map]

theorem isWeakPseudomanifold_activeComplex_iff {ι : Type u}
    {P : PreAbstractSimplicialComplex ι} {m : ℕ} :
    (activeComplex P).IsWeakPseudomanifold m ↔ P.IsWeakPseudomanifold m := by
  classical
  rw [AbstractSimplicialComplex.isWeakPseudomanifold_iff,
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff,
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff]
  have hpure : (activeComplex P).toPreAbstractSimplicialComplex.IsPure m ↔ P.IsPure m := by
    have hmap : ((activeComplex P).toPreAbstractSimplicialComplex.map Subtype.val).IsPure m ↔
        (activeComplex P).toPreAbstractSimplicialComplex.IsPure m :=
      PreAbstractSimplicialComplex.isPure_map_iff Subtype.val Subtype.val_injective
    rw [toPreAbstractSimplicialComplex_activeComplex_map P] at hmap
    exact hmap.symm
  rw [hpure]
  have hinc_eq : ∀ (s : Finset (activeVert P)),
      (fun τ : Finset (activeVert P) ↦ τ.image Subtype.val) ''
        (activeComplex P).toPreAbstractSimplicialComplex.incidentFacets m s =
        P.incidentFacets m (s.image Subtype.val) := by
    intro s
    ext σ
    simp only [Set.mem_image, PreAbstractSimplicialComplex.mem_incidentFacets_iff,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_activeComplex_iff]
    constructor
    · rintro ⟨τ, ⟨hτP, hsτ, hτc⟩, rfl⟩
      exact ⟨hτP, Finset.image_subset_image hsτ,
        by rw [Finset.card_image_of_injective _ Subtype.val_injective, hτc]⟩
    · rintro ⟨hσP, hsσ, hσc⟩
      refine ⟨liftActiveFace σ hσP, ⟨by rwa [liftActiveFace_image_val], fun x hx ↦ ?_, ?_⟩,
        liftActiveFace_image_val hσP⟩
      · have hx_img : x.1 ∈ σ := hsσ (Finset.mem_image_of_mem Subtype.val hx)
        simp only [liftActiveFace, Finset.mem_image, Finset.mem_attach, true_and]
        exact ⟨⟨x.1, hx_img⟩, rfl⟩
      · rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftActiveFace_image_val,
          hσc]
  have hinj : Function.Injective (fun τ : Finset (activeVert P) ↦ τ.image Subtype.val) :=
    Finset.image_injective Subtype.val_injective
  refine and_congr_right fun _ ↦ ⟨fun h ρ hρ ↦ ?_, fun h s hs ↦ ?_⟩
  · obtain ⟨hρP, hρc⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
    let s : Finset (activeVert P) := liftActiveFace ρ hρP
    have hs_ridge : (activeComplex P).toPreAbstractSimplicialComplex.IsRidge m s :=
      PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨liftActiveFace_mem hρP, by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftActiveFace_image_val,
          hρc]⟩
    have hle := h hs_ridge
    have hEq := hinc_eq s
    rw [liftActiveFace_image_val hρP] at hEq
    rwa [← hinj.encard_image, hEq] at hle
  · obtain ⟨hsK, hsc⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hs
    have hρ_ridge : P.IsRidge m (s.image Subtype.val) :=
      PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨mem_activeComplex_iff.mp hsK, by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hsc]⟩
    have hle := h hρ_ridge
    rwa [← hinj.encard_image, hinc_eq s]

private theorem isInteriorRidge_activeComplex_iff {ι : Type u} [DecidableEq ι]
    {P : PreAbstractSimplicialComplex ι} {m : ℕ} {s : Finset (activeVert P)} :
    (activeComplex P).IsInteriorRidge m s ↔ P.IsInteriorRidge m (s.image Subtype.val) := by
  have hinc_eq : (fun τ : Finset (activeVert P) ↦ τ.image Subtype.val) ''
      (activeComplex P).toPreAbstractSimplicialComplex.incidentFacets m s =
      P.incidentFacets m (s.image Subtype.val) := by
    ext σ
    simp only [Set.mem_image, PreAbstractSimplicialComplex.mem_incidentFacets_iff,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_activeComplex_iff]
    constructor
    · rintro ⟨τ, ⟨hτP, hsτ, hτc⟩, rfl⟩
      exact ⟨hτP, Finset.image_subset_image hsτ,
        by rw [Finset.card_image_of_injective _ Subtype.val_injective, hτc]⟩
    · rintro ⟨hσP, hsσ, hσc⟩
      refine ⟨liftActiveFace σ hσP, ⟨by rwa [liftActiveFace_image_val], fun x hx ↦ ?_, ?_⟩,
        liftActiveFace_image_val hσP⟩
      · have hx_img : x.1 ∈ σ := hsσ (Finset.mem_image_of_mem Subtype.val hx)
        simp only [liftActiveFace, Finset.mem_image, Finset.mem_attach, true_and]
        exact ⟨⟨x.1, hx_img⟩, rfl⟩
      · rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftActiveFace_image_val,
          hσc]
  have hinj : Function.Injective (fun τ : Finset (activeVert P) ↦ τ.image Subtype.val) :=
    Finset.image_injective Subtype.val_injective
  rw [AbstractSimplicialComplex.isInteriorRidge_iff,
    PreAbstractSimplicialComplex.isInteriorRidge_iff,
    PreAbstractSimplicialComplex.isInteriorRidge_iff,
    PreAbstractSimplicialComplex.isRidge_iff, PreAbstractSimplicialComplex.isRidge_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_activeComplex_iff,
    Finset.card_image_of_injective _ Subtype.val_injective, ← hinj.encard_image, hinc_eq]

private theorem boundary_tupleChain_top_eq_of_fin_cons {ι : Type u} [LinearOrder ι]
    {n : ℕ} (w : ι) (g : Fin (n + 2) → ι) :
    let gExt : Fin (n + 3) → ι := Fin.cons w g
    OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) ℤ n
        (OrderedSimplicialChain.tupleChain ℤ g) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) ℤ n
          (OrderedSimplicialChain.tupleChain ℤ (gExt ∘ i.succ.succAbove)) := by
  intro gExt
  have hgExt_mem : Finset.univ.image gExt ∈ (⊤ : AbstractSimplicialComplex ι) :=
    TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.univ_nonempty.image gExt)
  have hbb := LinearMap.congr_fun
    (OrderedSimplicialChain.boundary_boundary (K := (⊤ : AbstractSimplicialComplex ι)) ℤ n)
    (OrderedSimplicialChain.tupleChain ℤ gExt)
  rw [LinearMap.comp_apply, LinearMap.zero_apply,
    OrderedSimplicialChain.boundary_tupleChain hgExt_mem, map_sum, Fin.sum_univ_succ] at hbb
  have h0 : gExt ∘ (0 : Fin (n + 3)).succAbove = g := by
    ext i
    rw [Function.comp_apply, Fin.succAbove_zero_apply]
    rfl
  simp only [Fin.val_zero, pow_zero, one_smul, h0, map_zsmul, Fin.val_succ] at hbb
  have hterm : ∀ i : Fin (n + 2),
      (-1 : ℤ) ^ ((i : ℕ) + 1) •
        OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) ℤ n
          (OrderedSimplicialChain.tupleChain ℤ (gExt ∘ i.succ.succAbove)) =
      -((-1 : ℤ) ^ (i : ℕ) •
        OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) ℤ n
          (OrderedSimplicialChain.tupleChain ℤ (gExt ∘ i.succ.succAbove))) := fun i ↦ by
    rw [pow_succ, mul_neg_one, neg_smul]
  simp_rw [hterm, Finset.sum_neg_distrib] at hbb
  exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hbb)

private theorem image_fin_cons_comp_succAbove {ι : Type u} [DecidableEq ι] {n : ℕ}
    (w : ι) (g : Fin (n + 2) → ι) (hg : Function.Injective g) (i : Fin (n + 2)) :
    Finset.univ.image (Fin.cons w g ∘ i.succ.succAbove) =
      insert w ((Finset.univ.image g).erase (g i)) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, Finset.mem_insert,
    Finset.mem_erase]
  constructor
  · rintro ⟨k, rfl⟩
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · left
      have h0 : i.succ.succAbove 0 = 0 :=
        (Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero i)).mpr rfl
      rw [h0, Fin.cons_zero]
    · right
      rw [Fin.succ_succAbove_succ, Fin.cons_succ]
      exact ⟨hg.ne (Fin.succAbove_ne i j), i.succAbove j, rfl⟩
  · rintro (rfl | ⟨hne, j, rfl⟩)
    · refine ⟨0, ?_⟩
      have h0 : i.succ.succAbove 0 = 0 :=
        (Fin.succAbove_eq_zero_iff (Fin.succ_ne_zero i)).mpr rfl
      rw [h0, Fin.cons_zero]
    · obtain ⟨j₀, hj₀⟩ := Fin.exists_succAbove_eq (fun heq ↦ hne (congrArg g heq))
      refine ⟨j₀.succ, ?_⟩
      rw [Fin.succ_succAbove_succ, Fin.cons_succ, hj₀]

private def liftValMap {ι : Type u} [DecidableEq ι] (P : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex.SimplicialMap
      (activeComplex P).toPreAbstractSimplicialComplex
      (⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex where
  toFun := Subtype.val
  map_face' σ hσ := by
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      TauCeti.AbstractSimplicialComplex.mem_top_iff]
    exact ((activeComplex P).isRelLowerSet_faces hσ).1.image Subtype.val

private theorem map_liftValMap_single {ι : Type u} [LinearOrder ι]
    (P : PreAbstractSimplicialComplex ι) {d : ℕ}
    (c : (activeComplex P).RealizationCell d) (r : ℤ) :
    OrderedSimplicialChain.map ℤ (liftValMap P) d (Finsupp.single c r) =
      Finsupp.single ⟨⟨c.1.1.image Subtype.val,
        TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
          (((activeComplex P).isRelLowerSet_faces c.1.2).1.image Subtype.val)⟩,
        by rw [Finset.card_image_of_injective _ Subtype.val_injective, c.2]⟩ r := by
  have hc_mono : StrictMonoOn (liftValMap P) (c.1.1 : Set (activeVert P)) :=
    fun _ _ _ _ hlt ↦ hlt
  rw [OrderedSimplicialChain.map_single_of_strictMonoOn (liftValMap P) c hc_mono r]
  congr 1
  apply RealizationCell.ext
  have h1 := congrArg (fun x : TauCeti.SetLike.Face (⊤ : AbstractSimplicialComplex ι) ↦ x.1)
    (RealizationCell.map_face c (liftValMap P) hc_mono.injOn)
  exact h1.trans (TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply
    (liftValMap P) c.1)

private theorem boundary_liftValMap_apply {ι : Type u} [LinearOrder ι]
    (P : PreAbstractSimplicialComplex ι) {n : ℕ}
    (z : OrderedSimplicialChain (activeComplex P) ℤ (n + 1))
    (ρ : (activeComplex P).RealizationCell n) :
    OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) ℤ n
        (OrderedSimplicialChain.map ℤ (liftValMap P) (n + 1) z)
        ⟨⟨ρ.1.1.image Subtype.val,
          TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
            (((activeComplex P).isRelLowerSet_faces ρ.1.2).1.image Subtype.val)⟩,
          by rw [Finset.card_image_of_injective _ Subtype.val_injective, ρ.2]⟩ =
      OrderedSimplicialChain.boundary (K := activeComplex P) ℤ n z ρ := by
  classical
  have hcomp := LinearMap.congr_fun
    (OrderedSimplicialChain.boundary_comp_map (K := activeComplex P)
      (L := (⊤ : AbstractSimplicialComplex ι)) (R := ℤ) (liftValMap P) n) z
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at hcomp
  rw [hcomp]
  let ρT : (⊤ : AbstractSimplicialComplex ι).RealizationCell n :=
    ⟨⟨ρ.1.1.image Subtype.val,
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
        (((activeComplex P).isRelLowerSet_faces ρ.1.2).1.image Subtype.val)⟩,
      by rw [Finset.card_image_of_injective _ Subtype.val_injective, ρ.2]⟩
  change (OrderedSimplicialChain.map ℤ (liftValMap P) n
      (OrderedSimplicialChain.boundary (K := activeComplex P) ℤ n z)) ρT =
    OrderedSimplicialChain.boundary (K := activeComplex P) ℤ n z ρ
  let b := OrderedSimplicialChain.boundary (K := activeComplex P) ℤ n z
  have hb_sum : (∑ η ∈ b.support, b η • Finsupp.single η (1 : ℤ)) = b := by
    ext x
    rw [Finsupp.finsetSum_apply]
    by_cases hx : x ∈ b.support
    · rw [Finset.sum_eq_single x
        (fun y _ hne ↦ by simp [Finsupp.single_eq_of_ne hne.symm])
        (fun h ↦ (h hx).elim), Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    · rw [Finset.sum_eq_zero fun y hy ↦ by
        have hne : y ≠ x := fun h ↦ hx (h ▸ hy)
        simp [Finsupp.single_eq_of_ne hne.symm], Finsupp.notMem_support_iff.mp hx]
  change (OrderedSimplicialChain.map ℤ (liftValMap P) n b) ρT = b ρ
  conv_lhs => rw [← hb_sum, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, map_liftValMap_single, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_apply]
  have hcell_eq : ∀ η : (activeComplex P).RealizationCell n,
      (⟨⟨η.1.1.image Subtype.val,
          TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
            (((activeComplex P).isRelLowerSet_faces η.1.2).1.image Subtype.val)⟩,
        by rw [Finset.card_image_of_injective _ Subtype.val_injective, η.2]⟩ :
        (⊤ : AbstractSimplicialComplex ι).RealizationCell n) = ρT ↔ η = ρ := fun η ↦ by
    constructor
    · intro h
      apply RealizationCell.ext
      exact Finset.image_injective Subtype.val_injective (congrArg (fun x ↦ x.1.1) h)
    · rintro rfl; rfl
  by_cases hρ : ρ ∈ b.support
  · rw [Finset.sum_eq_single ρ
      (fun η _ hne ↦ by
        rw [ite_eq_right (fun h ↦ hne ((hcell_eq η).mp h)), mul_zero])
      (fun h ↦ (h hρ).elim), ite_eq_left ((hcell_eq ρ).mpr rfl), mul_one]
  · rw [Finset.sum_eq_zero fun η hη ↦ by
      have hne : η ≠ ρ := fun h ↦ hρ (h ▸ hη)
      rw [ite_eq_right (fun h ↦ hne ((hcell_eq η).mp h)), mul_zero],
      (Finsupp.notMem_support_iff.mp hρ).symm]

private theorem tupleChain_comp_of_injective {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) {n : ℕ} {g : Fin (n + 2) → ι}
    (hg : Function.Injective g) (c : K.RealizationCell (n + 1))
    (hc : c.1.1 = Finset.univ.image g) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      OrderedSimplicialChain.tupleChain (K := K) ℤ g = ε • Finsupp.single c 1 := by
  have hK : Finset.univ.image g ∈ K := hc ▸ c.1.2
  obtain ⟨c', σ, hcomp⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hg hK
  have hcc' : c' = c := by
    apply RealizationCell.ext
    have h1 := congrArg (fun f : Fin (n + 2) → ι ↦ Finset.univ.image f) hcomp
    rw [Finset.image_comp, Finset.image_univ_equiv, c'.image_vertexEmbedding] at h1
    exact h1.symm.trans hc.symm
  subst hcc'
  refine ⟨Equiv.Perm.sign σ, ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> [left; right] <;> simp [h]
  · rw [hcomp, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def]

/-- Fundamental-chain preservation along single-facet stellar subdivision (**Definition 2.15**):
if `P` has finitely many faces, all faces of cardinality at most `m + 1` (`1 ≤ m`), and
`activeComplex P` admits a fundamental `m`-chain, then `activeComplex (stellarSubdivision P σ₀ w)`
also admits a fundamental `m`-chain whenever `σ₀ ∈ P`, `σ₀.card = m + 1`, and `{w} ∉ P`. -/
theorem exists_isFundamentalChain_activeComplex_stellarSubdivision {ι : Type u} [LinearOrder ι]
    {P : PreAbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m) (hfin : P.faces.Finite)
    (hle : ∀ τ ∈ P, τ.card ≤ m + 1) {c : OrderedSimplicialChain (activeComplex P) ℤ m}
    (hc : (activeComplex P).IsFundamentalChain m c) {σ₀ : Finset ι} (hσ₀P : σ₀ ∈ P)
    (hσ₀card : σ₀.card = m + 1) {w : ι} (hwP : ({w} : Finset ι) ∉ P) :
    ∃ c' : OrderedSimplicialChain (activeComplex (stellarSubdivision P σ₀ w)) ℤ m,
      (activeComplex (stellarSubdivision P σ₀ w)).IsFundamentalChain m c' := by
  classical
  cases m with
  | zero => omega
  | succ n =>
    let P' := stellarSubdivision P σ₀ w
    let K := activeComplex P
    let K' := activeComplex P'
    have hwσ₀ : w ∉ σ₀ := singleton_notMem_iff_forall_notMem.mp hwP σ₀ hσ₀P
    have hfinK : K.faces.Finite := finite_faces_activeComplex_iff.mpr hfin
    have hfin' : P'.faces.Finite := finite_faces_stellarSubdivision hfin
    have hfinK' : K'.faces.Finite := finite_faces_activeComplex_iff.mpr hfin'
    have _ : Finite K.faces := hfinK.to_subtype
    have _ : Finite (TauCeti.SetLike.Face K) :=
      Finite.of_injective (fun σ : TauCeti.SetLike.Face K ↦ (⟨σ.1, σ.2⟩ : K.faces))
        fun _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq)
    have _ : Finite K'.faces := hfinK'.to_subtype
    have _ : Finite (TauCeti.SetLike.Face K') :=
      Finite.of_injective (fun σ : TauCeti.SetLike.Face K' ↦ (⟨σ.1, σ.2⟩ : K'.faces))
        fun _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq)
    let _ := Fintype.ofFinite (K.RealizationCell (n + 1))
    let _ := Fintype.ofFinite (K'.RealizationCell (n + 1))
    have hK'_facets : ∀ τ : Finset ι,
        (τ ∈ P' ∧ τ.card = n + 2) ↔
          (τ ∈ P ∧ τ.card = n + 2 ∧ τ ≠ σ₀) ∨ ∃ v ∈ σ₀, τ = insert w (σ₀.erase v) :=
      fun τ ↦ facets_stellarSubdivision_of_maximal hle hσ₀P hσ₀card hwP τ
    have hσ₀_card_K : (liftActiveFace σ₀ hσ₀P).card = n + 2 := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftActiveFace_image_val,
        hσ₀card]
    let σ₀cell : K.RealizationCell (n + 1) := ⟨⟨liftActiveFace σ₀ hσ₀P, liftActiveFace_mem hσ₀P⟩,
      hσ₀_card_K⟩
    let s₀ : ℤ := c σ₀cell
    have hs₀ : s₀ = 1 ∨ s₀ = -1 := (AbstractSimplicialComplex.isFundamentalChain_iff.mp hc).1 σ₀cell
    let g₀ : Fin (n + 2) → ι := fun j ↦ (σ₀cell.vertexEmbedding j).1
    have hg₀_inj : Function.Injective g₀ :=
      Subtype.val_injective.comp σ₀cell.vertexEmbedding.injective
    have hg₀_img : Finset.univ.image g₀ = σ₀ := by
      have hcomp : Finset.univ.image g₀ =
          (Finset.univ.image σ₀cell.vertexEmbedding).image Subtype.val := by
        ext x
        simp only [g₀, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ₀cell.vertexEmbedding j, ⟨j, rfl⟩, hj⟩,
          fun ⟨v, ⟨j, hj⟩, hvx⟩ ↦ ⟨j, by rw [← hvx, hj]⟩⟩
      have himg : Finset.univ.image (⇑σ₀cell.vertexEmbedding) = liftActiveFace σ₀ hσ₀P := by
        convert σ₀cell.image_vertexEmbedding
      rw [hcomp, himg]
      exact liftActiveFace_image_val hσ₀P
    have hg₀_mem : Finset.univ.image g₀ ∈ (⊤ : AbstractSimplicialComplex ι) :=
      TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.univ_nonempty.image g₀)
    have hσ₀_top : OrderedSimplicialChain.map ℤ (liftValMap P) (n + 1)
        (Finsupp.single σ₀cell 1) = OrderedSimplicialChain.tupleChain ℤ g₀ := by
      have h1 : OrderedSimplicialChain.tupleChain (K := K) ℤ σ₀cell.vertexEmbedding =
          Finsupp.single σ₀cell 1 :=
        OrderedSimplicialChain.tupleChain_vertexEmbedding σ₀cell
      have hmap := OrderedSimplicialChain.map_tupleChain (K := K)
        (L := (⊤ : AbstractSimplicialComplex ι)) (R := ℤ) (liftValMap P)
        (g := σ₀cell.vertexEmbedding) (by rw [σ₀cell.image_vertexEmbedding]; exact σ₀cell.1.2)
      rw [h1] at hmap
      exact hmap
    let gExt : Fin (n + 3) → ι := Fin.cons w g₀
    have hgExt_inj : Function.Injective gExt := by
      intro a b hab
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
      · rfl
      · exfalso
        have hmem : g₀ b' ∈ σ₀ := hg₀_img ▸ Finset.mem_image_of_mem g₀ (Finset.mem_univ b')
        have hwb : w = g₀ b' := by simpa [gExt] using hab
        exact hwσ₀ (hwb ▸ hmem)
      · exfalso
        have hmem : g₀ a' ∈ σ₀ := hg₀_img ▸ Finset.mem_image_of_mem g₀ (Finset.mem_univ a')
        have hwa : w = g₀ a' := by simpa [gExt] using hab.symm
        exact hwσ₀ (hwa ▸ hmem)
      · exact congrArg Fin.succ (hg₀_inj (by simpa [gExt] using hab))
    let childTupleι (i : Fin (n + 2)) : Fin (n + 2) → ι := gExt ∘ i.succ.succAbove
    have hchild_inj : ∀ i, Function.Injective (childTupleι i) := fun i ↦
      hgExt_inj.comp Fin.succAbove_right_injective
    have hchild_img : ∀ i, Finset.univ.image (childTupleι i) =
        insert w (σ₀.erase (g₀ i)) := fun i ↦ by
      simpa [childTupleι, gExt, hg₀_img] using image_fin_cons_comp_succAbove w g₀ hg₀_inj i
    have hchild_memP' : ∀ i : Fin (n + 2), Finset.univ.image (childTupleι i) ∈ P' := fun i ↦ by
      rw [hchild_img i]
      have hg₀i : g₀ i ∈ σ₀ := hg₀_img ▸ Finset.mem_image_of_mem g₀ (Finset.mem_univ i)
      exact ((hK'_facets _).mpr (Or.inr ⟨g₀ i, hg₀i, rfl⟩)).1
    let childTuple (i : Fin (n + 2)) : Fin (n + 2) → activeVert P' := fun j ↦
      ⟨childTupleι i j, PreAbstractSimplicialComplex.singleton_mem_of_mem (hchild_memP' i)
        (Finset.mem_image_of_mem (childTupleι i) (Finset.mem_univ j))⟩
    have hchild_inj' : ∀ i, Function.Injective (childTuple i) := fun i j₁ j₂ h ↦
      hchild_inj i (congrArg Subtype.val h)
    have hchild_img' : ∀ i,
        (Finset.univ.image (childTuple i)).image Subtype.val =
          Finset.univ.image (childTupleι i) := fun i ↦ by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, childTuple]
      exact ⟨fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨childTuple i j, ⟨j, rfl⟩, hj⟩⟩
    have hchild_memK' : ∀ i : Fin (n + 2), Finset.univ.image (childTuple i) ∈ K' := fun i ↦ by
      rw [mem_activeComplex_iff, hchild_img' i]
      exact hchild_memP' i
    let childCell (i : Fin (n + 2)) : K'.RealizationCell (n + 1) :=
      ⟨⟨Finset.univ.image (childTuple i), hchild_memK' i⟩,
        by simp [Finset.card_image_of_injective _ (hchild_inj' i)]⟩
    have hchild_cell_img : ∀ i : Fin (n + 2),
        (childCell i).1.1.image Subtype.val = insert w (σ₀.erase (g₀ i)) := fun i ↦ by
      change (Finset.univ.image (childTuple i)).image Subtype.val = _
      rw [hchild_img' i, hchild_img i]
    have hchild_inj_cell : Function.Injective childCell := by
      intro i j hij
      have himg := congrArg (fun x : K'.RealizationCell (n + 1) ↦ x.1.1.image Subtype.val) hij
      rw [hchild_cell_img i, hchild_cell_img j] at himg
      have hg₀i : g₀ i ∈ σ₀ := hg₀_img ▸ Finset.mem_image_of_mem g₀ (Finset.mem_univ i)
      have hvi_not : g₀ i ∉ insert w (σ₀.erase (g₀ i)) := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with heq | her
        · exact hwσ₀ (heq ▸ hg₀i)
        · exact (Finset.mem_erase.mp her).1 rfl
      rw [himg] at hvi_not
      by_contra hne
      exact hvi_not (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨hg₀_inj.ne hne, hg₀i⟩))
    have hchild_map_top : ∀ i : Fin (n + 2),
        OrderedSimplicialChain.map ℤ (liftValMap P') (n + 1)
          (OrderedSimplicialChain.tupleChain (K := K') ℤ (childTuple i)) =
          OrderedSimplicialChain.tupleChain (K := (⊤ : AbstractSimplicialComplex ι)) ℤ
            (childTupleι i) := fun i ↦ by
      rw [OrderedSimplicialChain.map_tupleChain (K := K')
        (L := (⊤ : AbstractSimplicialComplex ι)) (R := ℤ) (liftValMap P')
        (g := childTuple i) (by convert hchild_memK' i)]
      rfl
    let oldCells := Finset.univ.filter fun η : K.RealizationCell (n + 1) ↦ η ≠ σ₀cell
    let liftOld (η : K.RealizationCell (n + 1)) (hη : η ∈ oldCells) :
        K'.RealizationCell (n + 1) :=
      have hη_ne : η ≠ σ₀cell := (Finset.mem_filter.mp hη).2
      have hη_img_ne : η.1.1.image Subtype.val ≠ σ₀ := fun heq ↦ by
        apply hη_ne
        apply RealizationCell.ext
        apply Finset.image_injective Subtype.val_injective
        change η.1.1.image Subtype.val = (liftActiveFace σ₀ hσ₀P).image Subtype.val
        rw [liftActiveFace_image_val, heq]
      have hη_memP' : η.1.1.image Subtype.val ∈ P' := ((hK'_facets _).mpr (Or.inl
        ⟨mem_activeComplex_iff.mp η.1.2, by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, η.2], hη_img_ne⟩)).1
      ⟨⟨liftActiveFace (η.1.1.image Subtype.val) hη_memP', liftActiveFace_mem hη_memP'⟩, by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftActiveFace_image_val,
          Finset.card_image_of_injective _ Subtype.val_injective, η.2]⟩
    have hliftOld_img : ∀ (η : K.RealizationCell (n + 1)) (hη : η ∈ oldCells),
        (liftOld η hη).1.1.image Subtype.val = η.1.1.image Subtype.val := fun η hη ↦ by
      simp only [liftOld, liftActiveFace_image_val]
    have hliftOld_inj : ∀ {η₁ η₂ : K.RealizationCell (n + 1)} (h₁ : η₁ ∈ oldCells)
        (h₂ : η₂ ∈ oldCells), liftOld η₁ h₁ = liftOld η₂ h₂ → η₁ = η₂ := by
      intro η₁ η₂ h₁ h₂ heq
      apply RealizationCell.ext
      apply Finset.image_injective Subtype.val_injective
      have himg := congrArg (fun x : K'.RealizationCell (n + 1) ↦ x.1.1.image Subtype.val) heq
      rwa [hliftOld_img η₁ h₁, hliftOld_img η₂ h₂] at himg
    have hliftOld_ne_child : ∀ (η : K.RealizationCell (n + 1)) (hη : η ∈ oldCells)
        (i : Fin (n + 2)), liftOld η hη ≠ childCell i := by
      intro η hη i heq
      have himg := congrArg (fun x : K'.RealizationCell (n + 1) ↦ x.1.1.image Subtype.val) heq
      rw [hliftOld_img η hη, hchild_cell_img i] at himg
      have hw_mem : w ∈ η.1.1.image Subtype.val := himg ▸ Finset.mem_insert_self _ _
      exact singleton_notMem_iff_forall_notMem.mp hwP _ (mem_activeComplex_iff.mp η.1.2) hw_mem
    have hpartition : ∀ τ : K'.RealizationCell (n + 1),
        (∃ (η : K.RealizationCell (n + 1)) (hη : η ∈ oldCells), τ = liftOld η hη) ∨
          (∃ i : Fin (n + 2), τ = childCell i) := by
      intro τ
      have hτP' : τ.1.1.image Subtype.val ∈ P' := mem_activeComplex_iff.mp τ.1.2
      have hτc' : (τ.1.1.image Subtype.val).card = n + 2 := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, τ.2]
      rcases (hK'_facets _).mp ⟨hτP', hτc'⟩ with ⟨hτP, hτc, hτne⟩ | ⟨v, hvσ₀, hv_eq⟩
      · left
        let η : K.RealizationCell (n + 1) :=
          ⟨⟨liftActiveFace (τ.1.1.image Subtype.val) hτP, liftActiveFace_mem hτP⟩, by
            rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftActiveFace_image_val,
              hτc]⟩
        have hη_old : η ∈ oldCells := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ by
          apply hτne
          have h1 := congrArg (fun x : K.RealizationCell (n + 1) ↦ x.1.1.image Subtype.val) heq
          change (liftActiveFace _ hτP).image Subtype.val =
            (liftActiveFace σ₀ hσ₀P).image Subtype.val at h1
          rwa [liftActiveFace_image_val, liftActiveFace_image_val] at h1⟩
        refine ⟨η, hη_old, RealizationCell.ext (Finset.image_injective Subtype.val_injective ?_)⟩
        rw [hliftOld_img η hη_old]
        change τ.1.1.image Subtype.val = (liftActiveFace _ hτP).image Subtype.val
        rw [liftActiveFace_image_val]
      · right
        have hv_mem : v ∈ Finset.univ.image g₀ := hg₀_img.symm ▸ hvσ₀
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv_mem
        refine ⟨i, RealizationCell.ext (Finset.image_injective Subtype.val_injective ?_)⟩
        rw [hchild_cell_img i, hv_eq]
    have hchild_ex : ∀ i : Fin (n + 2), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        OrderedSimplicialChain.tupleChain (K := K') ℤ (childTuple i) =
          ε • Finsupp.single (childCell i) 1 := fun i ↦
      tupleChain_comp_of_injective K' (hchild_inj' i) (childCell i) (by
        ext x; simp [childCell])
    let ε_child : Fin (n + 2) → ℤ := fun i ↦ (hchild_ex i).choose
    have hε_child_sign : ∀ i, ε_child i = 1 ∨ ε_child i = -1 := fun i ↦
      (hchild_ex i).choose_spec.1
    have hε_child_eq : ∀ i,
        OrderedSimplicialChain.tupleChain (K := K') ℤ (childTuple i) =
          ε_child i • Finsupp.single (childCell i) 1 := fun i ↦
      (hchild_ex i).choose_spec.2
    let c' : OrderedSimplicialChain K' ℤ (n + 1) :=
      (∑ η ∈ oldCells.attach, c η.1 • Finsupp.single (liftOld η.1 η.2) 1) +
        ∑ i : Fin (n + 2), (s₀ * (-1 : ℤ) ^ (i : ℕ)) •
          OrderedSimplicialChain.tupleChain (K := K') ℤ (childTuple i)
    refine ⟨c', AbstractSimplicialComplex.isFundamentalChain_iff.mpr ⟨fun τ ↦ ?_, fun ρ hρ ↦ ?_⟩⟩
    · have hc'τ : c' τ = (∑ η ∈ oldCells.attach,
            (c η.1 • Finsupp.single (liftOld η.1 η.2) (1 : ℤ)) τ) +
          ∑ i : Fin (n + 2),
            (((s₀ * (-1 : ℤ) ^ (i : ℕ)) * ε_child i) •
              Finsupp.single (childCell i) (1 : ℤ)) τ := by
        dsimp only [c']
        rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hε_child_eq i, smul_smul]
      rw [hc'τ]
      rcases hpartition τ with ⟨η₀, hη₀, rfl⟩ | ⟨i₀, rfl⟩
      · have h1 : (∑ η ∈ oldCells.attach,
            (c η.1 • Finsupp.single (liftOld η.1 η.2) (1 : ℤ)) (liftOld η₀ hη₀)) = c η₀ := by
          rw [Finset.sum_eq_single ⟨η₀, hη₀⟩
            (fun η _ hne ↦ by
              have hne_cell : liftOld η.1 η.2 ≠ liftOld η₀ hη₀ := fun heq ↦
                hne (Subtype.ext (hliftOld_inj η.2 hη₀ heq))
              simp [Finsupp.single_eq_of_ne hne_cell.symm])
            (fun h ↦ (h (Finset.mem_attach oldCells ⟨η₀, hη₀⟩)).elim)]
          simp
        have h2 : (∑ i : Fin (n + 2),
            (((s₀ * (-1 : ℤ) ^ (i : ℕ)) * ε_child i) •
              Finsupp.single (childCell i) (1 : ℤ)) (liftOld η₀ hη₀)) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            simp [Finsupp.single_eq_of_ne (hliftOld_ne_child η₀ hη₀ i)]
        rw [h1, h2, add_zero]
        exact (AbstractSimplicialComplex.isFundamentalChain_iff.mp hc).1 η₀
      · have h1 : (∑ η ∈ oldCells.attach,
            (c η.1 • Finsupp.single (liftOld η.1 η.2) (1 : ℤ)) (childCell i₀)) = 0 :=
          Finset.sum_eq_zero fun η _ ↦ by
            simp [Finsupp.single_eq_of_ne (hliftOld_ne_child η.1 η.2 i₀).symm]
        have h2 : (∑ i : Fin (n + 2),
            (((s₀ * (-1 : ℤ) ^ (i : ℕ)) * ε_child i) •
              Finsupp.single (childCell i) (1 : ℤ)) (childCell i₀)) =
            (s₀ * (-1 : ℤ) ^ (i₀ : ℕ)) * ε_child i₀ := by
          rw [Finset.sum_eq_single i₀
            (fun i _ hne ↦ by simp [Finsupp.single_eq_of_ne (hchild_inj_cell.ne hne).symm])
            (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
          simp
        rw [h1, h2, zero_add]
        rcases hs₀ with h1 | h1 <;>
          rcases neg_one_pow_eq_or ℤ (i₀ : ℕ) with h2 | h2 <;>
          rcases hε_child_sign i₀ with h3 | h3
        · rw [h1, h2, h3]; decide
        · rw [h1, h2, h3]; decide
        · rw [h1, h2, h3]; decide
        · rw [h1, h2, h3]; decide
        · rw [h1, h2, h3]; decide
        · rw [h1, h2, h3]; decide
        · rw [h1, h2, h3]; decide
        · rw [h1, h2, h3]; decide
    · change K'.outBoundary ℤ (n + 1) c' ρ = 0
      rw [K'.outBoundary_succ]
      rw [← boundary_liftValMap_apply P' c' ρ]
      let ρ_img := ρ.1.1.image Subtype.val
      let ρT : (⊤ : AbstractSimplicialComplex ι).RealizationCell n :=
        ⟨⟨ρ_img, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
          (((activeComplex P').isRelLowerSet_faces ρ.1.2).1.image Subtype.val)⟩,
          by rw [Finset.card_image_of_injective _ Subtype.val_injective, ρ.2]; omega⟩
      change OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) ℤ n
          (OrderedSimplicialChain.map ℤ (liftValMap P') (n + 1) c') ρT = 0
      have hρ_intP' : P'.IsInteriorRidge (n + 1) ρ_img :=
        isInteriorRidge_activeComplex_iff.mp hρ
      have hcm : OrderedSimplicialChain.map ℤ (liftValMap P) (n + 1) c =
          (∑ η ∈ oldCells.attach, c η.1 • Finsupp.single ⟨⟨η.1.1.1.image Subtype.val,
            TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
              (((activeComplex P).isRelLowerSet_faces η.1.1.2).1.image Subtype.val)⟩,
            by rw [Finset.card_image_of_injective _ Subtype.val_injective, η.1.2]⟩ 1) +
          s₀ • OrderedSimplicialChain.tupleChain (K := (⊤ : AbstractSimplicialComplex ι)) ℤ
            g₀ := by
        have hc_sum : (∑ η : K.RealizationCell (n + 1), c η • Finsupp.single η (1 : ℤ)) = c := by
          ext η; simp
        conv_lhs => rw [← hc_sum, map_sum]
        have hsplit : (∑ η : K.RealizationCell (n + 1),
            OrderedSimplicialChain.map ℤ (liftValMap P) (n + 1)
              (c η • Finsupp.single η 1)) =
            (∑ η ∈ oldCells,
              OrderedSimplicialChain.map ℤ (liftValMap P) (n + 1)
                (c η • Finsupp.single η 1)) +
            OrderedSimplicialChain.map ℤ (liftValMap P) (n + 1)
              (c σ₀cell • Finsupp.single σ₀cell 1) := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun η : K.RealizationCell (n + 1) ↦ η ≠ σ₀cell)]
          congr 1
          have hfilt : Finset.univ.filter (fun η : K.RealizationCell (n + 1) ↦ ¬ η ≠ σ₀cell) =
              {σ₀cell} := by ext η; simp
          rw [hfilt, Finset.sum_singleton]
        rw [hsplit]
        congr 1
        · rw [← Finset.sum_attach (s := oldCells)]
          refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [map_zsmul, map_liftValMap_single]
        · rw [map_zsmul, hσ₀_top]
      have hb_c' : OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) ℤ n
          (OrderedSimplicialChain.map ℤ (liftValMap P') (n + 1) c') =
          OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) ℤ n
            (OrderedSimplicialChain.map ℤ (liftValMap P) (n + 1) c) := by
        have hc'm : OrderedSimplicialChain.map ℤ (liftValMap P') (n + 1) c' =
            (∑ η ∈ oldCells.attach, c η.1 • Finsupp.single ⟨⟨η.1.1.1.image Subtype.val,
              TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
                (((activeComplex P).isRelLowerSet_faces η.1.1.2).1.image Subtype.val)⟩,
              by rw [Finset.card_image_of_injective _ Subtype.val_injective, η.1.2]⟩ 1) +
            ∑ i : Fin (n + 2), (s₀ * (-1 : ℤ) ^ (i : ℕ)) •
              OrderedSimplicialChain.tupleChain (K := (⊤ : AbstractSimplicialComplex ι)) ℤ
                (childTupleι i) := by
          dsimp only [c']
          rw [map_add, map_sum, map_sum]
          congr 1
          · refine Finset.sum_congr rfl fun η _ ↦ ?_
            rw [map_zsmul, map_liftValMap_single]
            congr 2
            exact RealizationCell.ext (hliftOld_img η.1 η.2)
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_zsmul, hchild_map_top i]
        rw [hc'm, hcm, map_add, map_add, map_sum, map_sum, map_zsmul,
          boundary_tupleChain_top_eq_of_fin_cons w g₀, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_zsmul, mul_smul]
      rw [hb_c']
      by_cases hwρ : w ∈ ρ_img
      · have hw_not_old : ∀ η ∈ oldCells.attach, ¬ ρT.1.1 ⊆ η.1.1.1.image Subtype.val := by
          intro η _ hsub
          exact singleton_notMem_iff_forall_notMem.mp hwP _
            (mem_activeComplex_iff.mp η.1.1.2) (hsub hwρ)
        have hw_not_g₀ : ¬ ρT.1.1 ⊆ σ₀ := fun hsub ↦ hwσ₀ (hsub hwρ)
        rw [hcm, map_add, Finsupp.add_apply, map_sum, Finsupp.finsetSum_apply]
        have hsum0 : (∑ η ∈ oldCells.attach,
            OrderedSimplicialChain.boundary (K := (⊤ : AbstractSimplicialComplex ι)) ℤ n
              (c η.1 • Finsupp.single ⟨⟨η.1.1.1.image Subtype.val,
                TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
                  (((activeComplex P).isRelLowerSet_faces η.1.1.2).1.image Subtype.val)⟩,
                by rw [Finset.card_image_of_injective _ Subtype.val_injective, η.1.2]⟩ 1) ρT) = 0 :=
          Finset.sum_eq_zero fun η hη ↦ by
            rw [map_zsmul, OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
              OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset _ _ _
                (hw_not_old η hη), smul_zero]
        rw [hsum0, zero_add]
        obtain ⟨c₀, σ₀p, hcomp⟩ := RealizationCell.exists_eq_vertexEmbedding_comp hg₀_inj hg₀_mem
        have hc₀_img : c₀.1.1 = σ₀ := by
          have h1 := congrArg (fun f : Fin (n + 2) → ι ↦ Finset.univ.image f) hcomp
          rw [Finset.image_comp, Finset.image_univ_equiv, c₀.image_vertexEmbedding] at h1
          exact h1.symm.trans hg₀_img
        rw [hcomp, OrderedSimplicialChain.tupleChain_vertexEmbedding_comp, Units.smul_def,
          map_zsmul, map_zsmul, OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
          Finsupp.smul_apply,
          OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset _ c₀ ρT
            (hc₀_img ▸ hw_not_g₀), smul_zero, smul_zero]
      · have hρP : ρ_img ∈ P := by
          have hρP' : ρ_img ∈ P' := mem_activeComplex_iff.mp ρ.1.2
          exact ((mem_stellarSubdivision_iff_of_notMem hwρ).mp hρP').1
        have hρ_card : ρ_img.card = n + 1 := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, ρ.2]; omega
        have hρ_ridgeP : P.IsRidge (n + 1) ρ_img :=
          PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hρP, hρ_card⟩
        have hρ_enc2 : (P'.incidentFacets (n + 1) ρ_img).encard = 2 :=
          (PreAbstractSimplicialComplex.isInteriorRidge_iff.mp hρ_intP').2
        have hρ_encP2 : (P.incidentFacets (n + 1) ρ_img).encard = 2 := by
          rw [incidentFacets_stellarSubdivision_of_facet hle hσ₀P hσ₀card hwP hρ_card] at hρ_enc2
          simp only [hwρ, ↓reduceIte] at hρ_enc2
          split_ifs at hρ_enc2 with hρσ₀
          · have hσ₀_mem : σ₀ ∈ P.incidentFacets (n + 1) ρ_img :=
              PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨hσ₀P, hρσ₀, hσ₀card⟩
            have hins_not : insert w ρ_img ∉ P.incidentFacets (n + 1) ρ_img \ {σ₀} := fun hm ↦
              singleton_notMem_iff_forall_notMem.mp hwP _
                (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hm.1).1
                (Finset.mem_insert_self w ρ_img)
            rwa [Set.encard_insert_of_notMem hins_not,
              Set.encard_sdiff_singleton_add_one hσ₀_mem] at hρ_enc2
          · exact hρ_enc2
        have hρ_intP : (activeComplex P).IsInteriorRidge (n + 1) (liftActiveFace ρ_img hρP) := by
          rw [isInteriorRidge_activeComplex_iff, liftActiveFace_image_val]
          exact PreAbstractSimplicialComplex.isInteriorRidge_iff.mpr ⟨hρ_ridgeP, hρ_encP2⟩
        let ρK : K.RealizationCell n := ⟨⟨liftActiveFace ρ_img hρP, liftActiveFace_mem hρP⟩, by
          rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftActiveFace_image_val,
            hρ_card]⟩
        have hρT_eq : (⟨⟨ρK.1.1.image Subtype.val,
            TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
              (((activeComplex P).isRelLowerSet_faces ρK.1.2).1.image Subtype.val)⟩,
            by rw [Finset.card_image_of_injective _ Subtype.val_injective, ρK.2]⟩ :
            (⊤ : AbstractSimplicialComplex ι).RealizationCell n) = ρT :=
          RealizationCell.ext (liftActiveFace_image_val hρP)
        rw [← hρT_eq, boundary_liftValMap_apply P c ρK, ← K.outBoundary_succ]
        exact (AbstractSimplicialComplex.isFundamentalChain_iff.mp hc).2 ρK hρ_intP

/-- Orientability preservation under single-facet stellar subdivision (**Definition 2.15**): if `P`
is a finite weak `m`-pseudomanifold (`1 ≤ m`) whose `activeComplex P` is an orientable weak
`m`-pseudomanifold, then `activeComplex (stellarSubdivision P σ₀ w)` is also an orientable weak
`m`-pseudomanifold whenever `σ₀ ∈ P`, `σ₀.card = m + 1`, and `{w} ∉ P`. -/
theorem isOrientablePseudomanifold_activeComplex_stellarSubdivision {ι : Type u} [LinearOrder ι]
    {P : PreAbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (horient : (activeComplex P).IsOrientablePseudomanifold m)
    {σ₀ : Finset ι} (hσ₀P : σ₀ ∈ P) (hσ₀card : σ₀.card = m + 1)
    {w : ι} (hwP : ({w} : Finset ι) ∉ P) :
    (activeComplex (stellarSubdivision P σ₀ w)).IsOrientablePseudomanifold m := by
  obtain ⟨hweakK, hfinK, c, hc⟩ :=
    AbstractSimplicialComplex.isOrientablePseudomanifold_iff.mp horient
  have hweakP : P.IsWeakPseudomanifold m := isWeakPseudomanifold_activeComplex_iff.mp hweakK
  have hfinP : P.faces.Finite := finite_faces_activeComplex_iff.mp hfinK
  have hle : ∀ τ ∈ P, τ.card ≤ m + 1 := fun τ hτ ↦ hweakP.isPure.card_le hτ
  have hpure' : (stellarSubdivision P σ₀ w).IsPure m := hweakP.isPure.stellarSubdivision hwP
  have hnb' : IsNonBranchingPre (stellarSubdivision P σ₀ w) m :=
    isNonBranchingPre_stellarSubdivision_of_facet hm hle
      ((isNonBranchingPre_def P m).mpr
        (PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hweakP).2)
      hσ₀P hσ₀card hwP
  have hweak' : (activeComplex (stellarSubdivision P σ₀ w)).IsWeakPseudomanifold m :=
    isWeakPseudomanifold_activeComplex_iff.mpr
      (PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
        ⟨hpure', (isNonBranchingPre_def _ _).mp hnb'⟩)
  have hfin' : (activeComplex (stellarSubdivision P σ₀ w)).faces.Finite :=
    finite_faces_activeComplex_iff.mpr (finite_faces_stellarSubdivision hfinP)
  obtain ⟨c', hc'⟩ :=
    exists_isFundamentalChain_activeComplex_stellarSubdivision hm hfinP hle hc hσ₀P hσ₀card hwP
  exact AbstractSimplicialComplex.isOrientablePseudomanifold_iff.mpr ⟨hweak', hfin', c', hc'⟩

/-- Orientability preservation under `iteratedStellarSubdivision` along a valid list of facet-vertex
pairs (`1 ≤ m`). -/
theorem isOrientablePseudomanifold_activeComplex_iteratedStellarSubdivision
    {ι : Type u} [LinearOrder ι] {P : PreAbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m) :
    ∀ {pairs : List (Finset ι × ι)}, ValidFacetSubdivisionPairs P m pairs →
      (activeComplex P).IsOrientablePseudomanifold m →
      (activeComplex (iteratedStellarSubdivision P pairs)).IsOrientablePseudomanifold m
  | [], _, horient => horient
  | (σ, w) :: pairs, h, horient => by
    have hσP : σ ∈ P := (h.2.2.2 (σ, w) List.mem_cons_self).1
    have hσcard : σ.card = m + 1 := (h.2.2.2 (σ, w) List.mem_cons_self).2.1
    have hwP : ({w} : Finset ι) ∉ P := (h.2.2.2 (σ, w) List.mem_cons_self).2.2
    rw [iteratedStellarSubdivision_cons]
    exact isOrientablePseudomanifold_activeComplex_iteratedStellarSubdivision hm
      h.tail_stellarSubdivision
      (isOrientablePseudomanifold_activeComplex_stellarSubdivision hm horient hσP hσcard hwP)

/-- `IsOrientableMComplex` bridge for `activeComplex P` when `activeComplex P` is an orientable
weak `m`-pseudomanifold (`1 ≤ m`). -/
theorem isOrientableMComplex_activeComplex_of_isOrientablePseudomanifold
    {ι : Type u} [LinearOrder ι] {P : PreAbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (horient : (activeComplex P).IsOrientablePseudomanifold m) :
    IsOrientableMComplex (activeComplex P) m := by
  obtain ⟨hweak, hfin, -⟩ := AbstractSimplicialComplex.isOrientablePseudomanifold_iff.mp horient
  exact (isOrientableMComplex_iff_isOrientablePseudomanifold hm hweak hfin).mpr horient

end OrientabilitySubdivision

end Papers.arxiv_1209_5091


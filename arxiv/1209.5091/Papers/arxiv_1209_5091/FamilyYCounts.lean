module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.FamilyYBase

/-!
# Boundary Faces, Exact Facet Counts, and Discrepancy Witness for Family $Y_k$

Boundary-face classification and exact counts for the recursive inner-facet stellar-subdivision
family $Y_k$ (`familyY m k`) from Section 2.6 of `arXiv:1209.5091` (*A Cheeger-type inequality on
simplicial complexes* by John Steenbergen, Caroline Klivans, and Sayan Mukherjee), proving:
1. invariance of the $m + 1$ boundary $(m - 1)$-faces across all $k \ge 1$
   (`ncard_isBoundaryFace_familyY_eq`),
2. exact inner and outer $m$-simplex counts (`innerFacetCount_familyY`, `outerFacetCount_familyY`),
3. the exact total $m$-simplex count $|S_m(Y_k)| = (m + 1) \sum_{j = 0}^{k - 1} m^j$
   (`facetCount_familyY_eq`), and
4. the concrete `m = 2, k = 2` (`9 ≠ 6`) witness (`facetCount_familyY_two_two_eq_nine`) for the
   Lemma 2.17 proof facet-count discrepancy.

## Main declarations

- **Boundary faces and fresh-vertex separation** (`Papers.arxiv_1209_5091`):
  `freshVertex_gt_centralVertex`, `freshVertex_ne_centralVertex`, `facet_familyY_one_iff`,
  `familyYPre_isBoundaryRidge_iff`, `isBoundaryFace_familyY_iff`,
  `ncard_isBoundaryFace_familyY_eq`.
- **Exact facet counts and discrepancy witness** (`Papers.arxiv_1209_5091`):
  `innerFacetCount_familyY`, `outerFacetCount_familyY`, `facetCount_familyY_eq`,
  `facetCount_familyY_two_two_eq_nine`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.6 (lines 554–566): boundary-face count $m + 1$ and $m$-simplex counts in the proof of
    Lemma 2.17.

## Formalization Notes

- In `Comb_Boundary_Cheeger_Inequality.tex` (lines 558–563), the proof of Lemma 2.17 claims
  $|S_m(Y_k)| = (m + 1) m^{k - 1}$ by summing the increments $(m + 1) m^j - (m + 1) m^{j - 1}$
  rather than accounting for both the $(m + 1) m^{k - 1}$ inner $m$-simplices and the
  $(m + 1) \sum_{j = 0}^{k - 2} m^j$ outer $m$-simplices preserved from previous steps. The exact
  facet count is $|S_m(Y_k)| = (m + 1) \sum_{j = 0}^{k - 1} m^j$ (`facetCount_familyY_eq`),
  witnessed at `m = 2, k = 2` by `facetCount_familyY_two_two_eq_nine` (`9 ≠ 6`).
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-! ### 1. Boundary faces, exact facet counts, and $m = 2, k = 2$ discrepancy witness -/

section FacetCountsAndBoundary

private theorem simplex_range_top_mem (m : ℕ) :
    Finset.range (m + 1) ∈ PreAbstractSimplicialComplex.simplex (Finset.range (m + 1)) :=
  PreAbstractSimplicialComplex.self_mem_simplex.mpr
    (Finset.card_pos.mp (by rw [Finset.card_range]; exact Nat.succ_pos m))

private theorem centralVertex_mem_familyYPre {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ({centralVertex m} : Finset ℕ) ∈ familyYPre m k := by
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      rw [familyYPre_one]
      exact PreAbstractSimplicialComplex.singleton_mem_stellarSubdivision_iff.mpr
        (simplex_range_top_mem m)
    | succ k'' =>
      have hk' : 1 ≤ k'' + 1 := Nat.succ_pos k''
      have hfin := familyYPre_finite (m := m) (k := k'' + 1) hm
      have hpure := familyYPre_isPure (m := m) (k := k'' + 1) hm
      obtain ⟨σ, hσP, hsubσ, hσc⟩ := hpure.exists_coface (ih hk')
      have hσ_inner : σ ∈ innerFacetsFinset m (familyYPre m (k'' + 1)) :=
        (mem_innerFacetsFinset_iff hfin).mpr ⟨hσP, hσc, hsubσ (Finset.mem_singleton_self _)⟩
      rw [familyYPre_succ hk', subdivideInnerStep_def]
      have hvalid := validFacetSubdivisionPairs_innerSubdivisionPairs hfin
        (fun _ hτ ↦ hpure.card_le hτ)
      obtain ⟨p, hp_mem, rfl⟩ := (innerFacetsFinset_sub_pairs_fst σ).mp hσ_inner
      obtain ⟨v, hvσ, hvne⟩ := Finset.exists_mem_ne (by omega : 1 < p.1.card) (centralVertex m)
      have hchild := (facets_iteratedStellarSubdivision hvalid (insert p.2 (p.1.erase v))).mpr
        (Or.inr ⟨p, hp_mem, v, hvσ, rfl⟩)
      exact PreAbstractSimplicialComplex.singleton_mem_of_mem hchild.1
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨hvne.symm, hsubσ (Finset.mem_singleton_self _)⟩))

private theorem supVertex_gt_centralVertex {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    centralVertex m < supVertex (familyYPre m k) :=
  lt_supVertex_of_mem (familyYPre_finite hm) (centralVertex_mem_familyYPre hm hk)
    (Finset.mem_singleton_self _)

/-- Every fresh vertex introduced at step $k \ge 1$ is strictly greater than `centralVertex m`. -/
theorem freshVertex_gt_centralVertex {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (idx : ℕ) :
    centralVertex m < freshVertex (familyYPre m k) idx := by
  have := supVertex_gt_centralVertex hm hk; rw [freshVertex_def]; omega

/-- Every fresh vertex introduced at step $k \ge 1$ is distinct from `centralVertex m`. -/
theorem freshVertex_ne_centralVertex {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (idx : ℕ) :
    freshVertex (familyYPre m k) idx ≠ centralVertex m :=
  (freshVertex_gt_centralVertex hm hk idx).ne'

/-- Explicit characterization of the $m + 1$ facets of $Y_1$ (`familyYPre m 1`). -/
theorem facet_familyY_one_iff {m : ℕ} (τ : Finset ℕ) :
    (τ ∈ familyYPre m 1 ∧ τ.card = m + 1) ↔
      ∃ i ∈ Finset.range (m + 1),
        τ = insert (centralVertex m) ((Finset.range (m + 1)).erase i) := by
  have hle : ∀ σ ∈ PreAbstractSimplicialComplex.simplex (Finset.range (m + 1)), σ.card ≤ m + 1 :=
    fun _ hσ ↦ (PreAbstractSimplicialComplex.isPure_simplex (Finset.card_range _)).card_le hσ
  rw [familyYPre_one, facets_stellarSubdivision_of_maximal hle (simplex_range_top_mem m)
    (Finset.card_range _) (centralVertex_notMem_simplex_range m) τ]
  refine ⟨fun h ↦ h.elim (fun ⟨hτS, hτc, hne⟩ ↦ (hne (Finset.eq_of_subset_of_card_le
    (PreAbstractSimplicialComplex.mem_simplex.mp hτS).2
    (by rw [Finset.card_range, hτc]))).elim) id, Or.inr⟩

/-- Characterization of boundary $m$-ridges of `familyYPre m k` as the facets of $\Sigma^m$. -/
theorem familyYPre_isBoundaryRidge_iff {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (ρ : Finset ℕ) :
    (familyYPre m k).IsBoundaryRidge m ρ ↔
      ∃ i ∈ Finset.range (m + 1), ρ = (Finset.range (m + 1)).erase i := by
  induction k generalizing ρ with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      rw [familyYPre_one]
      let S := PreAbstractSimplicialComplex.simplex (Finset.range (m + 1))
      have hvnot := centralVertex_notMem_simplex_range m
      have htop := simplex_range_top_mem m
      have hle : ∀ τ ∈ S, τ.card ≤ m + 1 := fun _ hτ ↦
        (PreAbstractSimplicialComplex.isPure_simplex (Finset.card_range _)).card_le hτ
      rw [isBoundaryRidge_stellarSubdivision_iff_of_facet hm hle htop (Finset.card_range _) hvnot ρ,
        PreAbstractSimplicialComplex.isBoundaryRidge_iff, PreAbstractSimplicialComplex.isRidge_iff]
      constructor
      · rintro ⟨_, ⟨hρS, hρc⟩, _⟩
        obtain ⟨i, hi, hi_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (by rw [Finset.card_range, hρc]; omega : ρ.card < (Finset.range (m + 1)).card)
        refine ⟨i, hi, Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr
          ⟨(PreAbstractSimplicialComplex.mem_simplex.mp hρS).2, hi_not⟩) ?_⟩
        rw [Finset.card_erase_of_mem hi, Finset.card_range, hρc]; omega
      · rintro ⟨i, hi, rfl⟩
        have hv_not : centralVertex m ∉ (Finset.range (m + 1)).erase i := fun hmem ↦ by
          have := Finset.mem_range.mp (Finset.erase_subset i _ hmem)
          rw [centralVertex_def] at this; omega
        have hcard : ((Finset.range (m + 1)).erase i).card = m := by
          rw [Finset.card_erase_of_mem hi, Finset.card_range]; omega
        have hinc : S.incidentFacets m ((Finset.range (m + 1)).erase i) =
            {Finset.range (m + 1)} := by
          ext σ; simp only [PreAbstractSimplicialComplex.mem_incidentFacets_iff,
            Set.mem_singleton_iff]
          exact ⟨fun ⟨hσS, _, hσc⟩ ↦ Finset.eq_of_subset_of_card_le
            (PreAbstractSimplicialComplex.mem_simplex.mp hσS).2 (by rw [Finset.card_range, hσc]),
            fun h ↦ by subst h; exact ⟨htop, Finset.erase_subset i _, Finset.card_range _⟩⟩
        refine ⟨hv_not, ⟨PreAbstractSimplicialComplex.mem_simplex.mpr
          ⟨Finset.card_pos.mp (by omega), Finset.erase_subset i _⟩, hcard⟩,
          by rw [hinc, Set.encard_singleton]⟩
    | succ k'' =>
      have hk'' : 1 ≤ k'' + 1 := Nat.succ_pos k''
      rw [familyYPre_succ hk'', subdivideInnerStep_def]
      have hvalid := validFacetSubdivisionPairs_innerSubdivisionPairs
        (familyYPre_finite (m := m) (k := k'' + 1) hm)
        (fun _ hτ ↦ (familyYPre_isPure (m := m) (k := k'' + 1) hm).card_le hτ)
      rw [isBoundaryRidge_iteratedStellarSubdivision_iff hm hvalid ρ, ih hk'' ρ]
      refine ⟨fun ⟨_, h⟩ ↦ h, fun ⟨i, hi, heq⟩ ↦ ⟨fun p hp hmem ↦ ?_, ⟨i, hi, heq⟩⟩⟩
      obtain ⟨-, j, hj⟩ := mem_innerSubdivisionPairs_iff hp
      have hlt := Finset.mem_range.mp (Finset.erase_subset i _ (heq ▸ hmem))
      have hgt : centralVertex m < p.2 := hj ▸ freshVertex_gt_centralVertex hm hk'' j
      rw [centralVertex_def] at hgt; omega

/-- Characterization of boundary $(m - 1)$-faces of `familyY m k`. -/
theorem isBoundaryFace_familyY_iff {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (ρ : Finset (familyYVert m k)) :
    IsBoundaryFace (familyY m k) m ρ ↔
      ∃ i ∈ Finset.range (m + 1), ρ.image Subtype.val = (Finset.range (m + 1)).erase i := by
  rw [isBoundaryFace_iff, AbstractSimplicialComplex.isBoundaryRidge_iff,
    PreAbstractSimplicialComplex.isBoundaryRidge_iff, PreAbstractSimplicialComplex.isRidge_iff,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_familyY_iff]
  have hinj : Function.Injective (fun τ : Finset (familyYVert m k) ↦ τ.image Subtype.val) :=
    Finset.image_injective Subtype.val_injective
  have hinc_eq : (fun τ : Finset (familyYVert m k) ↦ τ.image Subtype.val) ''
      (familyY m k).toPreAbstractSimplicialComplex.incidentFacets m ρ =
      (familyYPre m k).incidentFacets m (ρ.image Subtype.val) := by
    ext σ; simp only [Set.mem_image, PreAbstractSimplicialComplex.mem_incidentFacets_iff,
      AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_familyY_iff]
    refine ⟨fun ⟨τ, ⟨hτP, hρτ, hτc⟩, h⟩ ↦ h ▸ ⟨hτP, Finset.image_subset_image hρτ,
        by rw [Finset.card_image_of_injective _ Subtype.val_injective, hτc]⟩,
      fun ⟨hσP, hρσ, hσc⟩ ↦ ⟨liftActiveFace σ hσP, ⟨by rwa [liftActiveFace_image_val],
        fun x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (liftActiveFace_image_val hσP ▸
            hρσ (Finset.mem_image_of_mem Subtype.val hx))
          exact Subtype.val_injective hyx ▸ hy,
        by rw [← Finset.card_image_of_injective _ Subtype.val_injective,
          liftActiveFace_image_val, hσc]⟩, liftActiveFace_image_val hσP⟩⟩
  rw [← Finset.card_image_of_injective ρ Subtype.val_injective, ← hinj.encard_image, hinc_eq,
    ← PreAbstractSimplicialComplex.isRidge_iff, ← PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    familyYPre_isBoundaryRidge_iff hm hk]

/-- Exact boundary-face count of $Y_k$: for all $1 \le m$ and $k \ge 1$, `familyY m k` has
precisely $m + 1$ boundary $(m - 1)$-faces, corresponding to the $(m - 1)$-faces of $\Sigma^m$. -/
theorem ncard_isBoundaryFace_familyY_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    {ρ : (familyY m k).RealizationCell (m - 1) | IsBoundaryFace (familyY m k) m ρ.1.1}.ncard =
      m + 1 := by
  let S : Set ((familyY m k).RealizationCell (m - 1)) :=
    {ρ | IsBoundaryFace (familyY m k) m ρ.1.1}
  have hf_img : (fun ρ : (familyY m k).RealizationCell (m - 1) ↦ ρ.1.1.image Subtype.val) '' S =
      (((Finset.range (m + 1)).image fun i ↦ (Finset.range (m + 1)).erase i : Finset _) :
        Set _) := by
    ext A; simp only [Set.mem_image, Set.mem_ofPred_eq, S, Finset.mem_coe, Finset.mem_image,
      Finset.mem_range]
    refine ⟨fun ⟨ρ, hρ, h⟩ ↦ let ⟨i, hi, heq⟩ := (isBoundaryFace_familyY_iff hm hk ρ.1.1).mp hρ
        ⟨i, Finset.mem_range.mp hi, h ▸ heq.symm⟩,
      fun ⟨i, hi, h⟩ ↦ ?_⟩
    subst h
    obtain ⟨hmemP, hcardP⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp
        ((familyYPre_isBoundaryRidge_iff hm hk _).mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)).1
    let ρ₀ : (familyY m k).RealizationCell (m - 1) :=
      liftYCell ((Finset.range (m + 1)).erase i) hmemP (by rw [hcardP]; omega)
    exact ⟨ρ₀, (isBoundaryFace_familyY_iff hm hk ρ₀.1.1).mpr
      ⟨i, Finset.mem_range.mpr hi, liftYCell_image_val _ _ _⟩, liftYCell_image_val _ _ _⟩
  have hT_inj : Set.InjOn (fun i ↦ (Finset.range (m + 1)).erase i)
      ((Finset.range (m + 1) : Finset ℕ) : Set ℕ) := fun i₁ hi₁ i₂ _ heq ↦ by
    by_contra hne
    have hmem : i₁ ∈ (Finset.range (m + 1)).erase i₂ :=
      Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hi₁⟩
    dsimp only at heq; rw [← heq] at hmem; exact (Finset.mem_erase.mp hmem).1 rfl
  rw [← Set.ncard_image_of_injective S
      (fun _ _ h ↦ RealizationCell.ext (Finset.image_injective Subtype.val_injective h)),
    hf_img, Set.ncard_coe_finset, Finset.card_image_of_injOn hT_inj, Finset.card_range]

private theorem inner_outer_facets_familyY_succ {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (innerFacetsFinset m (familyYPre m (k + 1))).card =
        m * (innerFacetsFinset m (familyYPre m k)).card ∧
      (outerFacetsFinset m (familyYPre m (k + 1))).card =
        (outerFacetsFinset m (familyYPre m k)).card +
          (innerFacetsFinset m (familyYPre m k)).card := by
  have hfin := familyYPre_finite (m := m) (k := k) hm
  have hfin' := familyYPre_finite (m := m) (k := k + 1) hm
  have hvalid := validFacetSubdivisionPairs_innerSubdivisionPairs hfin
    (fun _ hτ ↦ (familyYPre_isPure hm).card_le hτ)
  have hfacets : ∀ τ, (τ ∈ familyYPre m (k + 1) ∧ τ.card = m + 1) ↔
      (τ ∈ familyYPre m k ∧ τ.card = m + 1 ∧ ∀ p ∈ innerSubdivisionPairs m (familyYPre m k),
        τ ≠ p.1) ∨ ∃ p ∈ innerSubdivisionPairs m (familyYPre m k),
        ∃ v ∈ p.1, τ = insert p.2 (p.1.erase v) := fun τ ↦ by
    rw [familyYPre_succ hk, subdivideInnerStep_def]
    exact facets_iteratedStellarSubdivision hvalid τ
  let I := innerFacetsFinset m (familyYPre m k)
  let O := outerFacetsFinset m (familyYPre m k)
  have hnew_inner : ∀ p ∈ innerSubdivisionPairs m (familyYPre m k), ∀ v ∈ p.1,
      centralVertex m ∈ insert p.2 (p.1.erase v) ↔ v ≠ centralVertex m := fun p hp v _ ↦ by
    obtain ⟨hpI, idx, hw_eq⟩ := mem_innerSubdivisionPairs_iff hp
    simp [Finset.mem_insert, Finset.mem_erase, hw_eq ▸ freshVertex_ne_centralVertex hm hk idx,
      ((mem_innerFacetsFinset_iff hfin).mp hpI).2.2, eq_comm]
  have hchild_inj : ∀ p₁ ∈ innerSubdivisionPairs m (familyYPre m k),
      ∀ v₁ ∈ p₁.1, ∀ p₂ ∈ innerSubdivisionPairs m (familyYPre m k), ∀ v₂ ∈ p₂.1,
      insert p₁.2 (p₁.1.erase v₁) = insert p₂.2 (p₂.1.erase v₂) → p₁ = p₂ ∧ v₁ = v₂ := by
    intro p₁ hp₁ v₁ hv₁ p₂ hp₂ v₂ hv₂ heq
    obtain ⟨hp1I, i₁, h1eq⟩ := mem_innerSubdivisionPairs_iff hp₁
    obtain ⟨hp2I, _, _⟩ := mem_innerSubdivisionPairs_iff hp₂
    have hsnd_eq : p₁.2 = p₂.2 := (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_self _ _ :
      p₁.2 ∈ insert p₂.2 (p₂.1.erase v₂))).elim id fun h ↦
        ((h1eq ▸ freshVertex_notMem_of_mem hfin i₁
          ((mem_innerFacetsFinset_iff hfin).mp hp2I).1) (Finset.erase_subset _ _ h)).elim
    obtain rfl := innerSubdivisionPairs_fst_eq_snd hp₁ hp₂ hsnd_eq
    refine ⟨rfl, ?_⟩; by_contra hne
    exact (Finset.mem_insert.mp (heq ▸ Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨hne, hv₁⟩) : v₁ ∈ insert p₁.2 (p₁.1.erase v₁))).elim
        (fun h ↦ (h1eq ▸ freshVertex_notMem_of_mem hfin i₁
          ((mem_innerFacetsFinset_iff hfin).mp hp1I).1) (h ▸ hv₁))
        (fun h ↦ (Finset.mem_erase.mp h).1 rfl)
  let pairsSet := (innerSubdivisionPairs m (familyYPre m k)).toFinset
  have hpairs_card : pairsSet.card = I.card := by
    rw [List.toFinset_card_of_nodup (innerSubdivisionPairs_nodup _), innerSubdivisionPairs_length]
  let innerChildSet := pairsSet.attach.sigma fun p ↦ (p.1.1.erase (centralVertex m)).attach
  have hI'_eq : innerFacetsFinset m (familyYPre m (k + 1)) =
      innerChildSet.image (fun x ↦ insert x.1.1.2 (x.1.1.1.erase x.2.1)) := by
    ext τ; rw [mem_innerFacetsFinset_iff hfin', Finset.mem_image]; constructor
    · rintro ⟨hτP', hτc, hcent⟩
      rcases (hfacets τ).mp ⟨hτP', hτc⟩ with ⟨hτP, _, hnone⟩ | ⟨p, hp, v, hv, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := (innerFacetsFinset_sub_pairs_fst τ).mp
          ((mem_innerFacetsFinset_iff hfin).mpr ⟨hτP, hτc, hcent⟩)
        exact (hnone q hq rfl).elim
      · exact ⟨⟨⟨p, List.mem_toFinset.mpr hp⟩,
          ⟨v, Finset.mem_erase.mpr ⟨(hnew_inner p hp v hv).mp hcent, hv⟩⟩⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩, rfl⟩
    · rintro ⟨⟨⟨p, hp⟩, ⟨v, hv⟩⟩, -, rfl⟩
      have hv_er := Finset.mem_erase.mp hv
      have hfac := (hfacets _).mpr (Or.inr ⟨p, List.mem_toFinset.mp hp, v, hv_er.2, rfl⟩)
      exact ⟨hfac.1, hfac.2, (hnew_inner p (List.mem_toFinset.mp hp) v hv_er.2).mpr hv_er.1⟩
  have hI'_inj : Set.InjOn
      (fun x : Σ p : {q // q ∈ pairsSet}, {u // u ∈ p.1.1.erase (centralVertex m)} ↦
        insert x.1.1.2 (x.1.1.1.erase x.2.1)) (innerChildSet : Set _) := by
    rintro ⟨⟨p₁, hp₁⟩, ⟨v₁, hv₁⟩⟩ _ ⟨⟨p₂, hp₂⟩, ⟨v₂, hv₂⟩⟩ _ heq
    obtain ⟨hp_eq, hv_eq⟩ := hchild_inj p₁ (List.mem_toFinset.mp hp₁) v₁
      (Finset.erase_subset _ _ hv₁) p₂ (List.mem_toFinset.mp hp₂) v₂
      (Finset.erase_subset _ _ hv₂) heq
    subst hp_eq hv_eq; rfl
  have hI'_card : (innerFacetsFinset m (familyYPre m (k + 1))).card = m * I.card := by
    rw [hI'_eq, Finset.card_image_of_injOn hI'_inj, Finset.card_sigma]
    have hconst : ∀ p ∈ pairsSet.attach, (p.1.1.erase (centralVertex m)).attach.card = m :=
      fun p _ ↦ by
        obtain ⟨_, hcard, hcent⟩ := (mem_innerFacetsFinset_iff hfin).mp
          (mem_innerSubdivisionPairs_iff (List.mem_toFinset.mp p.2)).1
        rw [Finset.card_attach, Finset.card_erase_of_mem hcent, hcard]; omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach, hpairs_card,
      smul_eq_mul, mul_comm]
  have hdisj : Disjoint O (pairsSet.image fun p ↦ insert p.2 (p.1.erase (centralVertex m))) :=
    Finset.disjoint_left.mpr fun τ hτO hτNew ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hτNew
      obtain ⟨-, idx, hidx⟩ := mem_innerSubdivisionPairs_iff (List.mem_toFinset.mp hp)
      exact freshVertex_notMem_of_mem hfin idx ((mem_outerFacetsFinset_iff hfin).mp hτO).1
        (hidx ▸ Finset.mem_insert_self _ _)
  have hO'_eq : outerFacetsFinset m (familyYPre m (k + 1)) =
      O ∪ pairsSet.image (fun p ↦ insert p.2 (p.1.erase (centralVertex m))) := by
    ext τ; rw [mem_outerFacetsFinset_iff hfin', Finset.mem_union, Finset.mem_image]; constructor
    · rintro ⟨hτP', hτc, hnot⟩
      rcases (hfacets τ).mp ⟨hτP', hτc⟩ with ⟨hτP, _, _⟩ | ⟨p, hp, v, hv, rfl⟩
      · exact Or.inl ((mem_outerFacetsFinset_iff hfin).mpr ⟨hτP, hτc, hnot⟩)
      · obtain rfl : v = centralVertex m := by
          by_contra hvne; exact hnot ((hnew_inner p hp v hv).mpr hvne)
        exact Or.inr ⟨p, List.mem_toFinset.mpr hp, rfl⟩
    · rintro (hτO | ⟨p, hp, rfl⟩)
      · obtain ⟨hτP, hτc, hnot⟩ := (mem_outerFacetsFinset_iff hfin).mp hτO
        have hfac := (hfacets τ).mpr (Or.inl ⟨hτP, hτc, fun q hq heq ↦
          hnot (heq ▸ ((mem_innerFacetsFinset_iff hfin).mp
            (mem_innerSubdivisionPairs_iff hq).1).2.2)⟩)
        exact ⟨hfac.1, hfac.2, hnot⟩
      · have hp_list := List.mem_toFinset.mp hp
        have hcent := ((mem_innerFacetsFinset_iff hfin).mp
          (mem_innerSubdivisionPairs_iff hp_list).1).2.2
        have hfac := (hfacets _).mpr (Or.inr ⟨p, hp_list, centralVertex m, hcent, rfl⟩)
        exact ⟨hfac.1, hfac.2, fun h ↦ ((hnew_inner p hp_list (centralVertex m) hcent).mp h) rfl⟩
  have hO_new_inj : Set.InjOn (fun p : Finset ℕ × ℕ ↦ insert p.2 (p.1.erase (centralVertex m)))
      (pairsSet : Set (Finset ℕ × ℕ)) := fun p₁ hp₁ p₂ hp₂ heq ↦
    (hchild_inj p₁ (List.mem_toFinset.mp hp₁) (centralVertex m)
      ((mem_innerFacetsFinset_iff hfin).mp
        (mem_innerSubdivisionPairs_iff (List.mem_toFinset.mp hp₁)).1).2.2
      p₂ (List.mem_toFinset.mp hp₂) (centralVertex m)
      ((mem_innerFacetsFinset_iff hfin).mp
        (mem_innerSubdivisionPairs_iff (List.mem_toFinset.mp hp₂)).1).2.2 heq).1
  exact ⟨hI'_card, by
    rw [hO'_eq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hO_new_inj,
      hpairs_card]⟩

/-- Exact inner $m$-simplex count of $Y_k$:
`|(innerFacetsFinset m (familyYPre m k))| = (m + 1) * m ^ (k - 1)` for all $1 \le m$ and $k \ge 1$.
-/
theorem innerFacetCount_familyY {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (innerFacetsFinset m (familyYPre m k)).card = (m + 1) * m ^ (k - 1) := by
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      simp only [Nat.sub_self, pow_zero, mul_one]
      have hfin1 := familyYPre_finite (m := m) (k := 1) hm
      have hI1 : innerFacetsFinset m (familyYPre m 1) = (Finset.range (m + 1)).image
          (fun i ↦ insert (centralVertex m) ((Finset.range (m + 1)).erase i)) := by
        ext τ; rw [mem_innerFacetsFinset_iff hfin1, Finset.mem_image]
        exact ⟨fun ⟨hτP, hτc, _⟩ ↦ let ⟨i, hi, heq⟩ := (facet_familyY_one_iff τ).mp ⟨hτP, hτc⟩
          ⟨i, hi, heq.symm⟩,
          fun ⟨i, hi, heq⟩ ↦ let h := (facet_familyY_one_iff τ).mpr ⟨i, hi, heq.symm⟩
            ⟨h.1, h.2, heq ▸ Finset.mem_insert_self _ _⟩⟩
      have hinj1 : Set.InjOn
          (fun i ↦ insert (centralVertex m) ((Finset.range (m + 1)).erase i))
          ((Finset.range (m + 1) : Finset ℕ) : Set ℕ) := fun i₁ hi₁ i₂ _ heq ↦ by
        by_contra hne
        have hmem : i₁ ∈ insert (centralVertex m) ((Finset.range (m + 1)).erase i₂) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_coe.mp hi₁⟩)
        dsimp only at heq; rw [← heq] at hmem
        exact (Finset.mem_insert.mp hmem).elim
          (fun h ↦ by
            have := Finset.mem_range.mp (Finset.mem_coe.mp hi₁); rw [centralVertex_def] at h; omega)
          (fun h ↦ (Finset.mem_erase.mp h).1 rfl)
      rw [hI1, Finset.card_image_of_injOn hinj1, Finset.card_range]
    | succ k'' =>
      have hk'' : 1 ≤ k'' + 1 := Nat.succ_pos k''
      rw [(inner_outer_facets_familyY_succ hm hk'').1, ih hk'']
      simp only [Nat.add_sub_cancel]; rw [pow_succ', mul_left_comm]

/-- Exact outer $m$-simplex count of $Y_k$:
`|(outerFacetsFinset m (familyYPre m k))| = (m + 1) * ∑ j ∈ Finset.range (k - 1), m ^ j` for all
$1 \le m$ and $k \ge 1$. -/
theorem outerFacetCount_familyY {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (outerFacetsFinset m (familyYPre m k)).card =
      (m + 1) * ∑ j ∈ Finset.range (k - 1), m ^ j := by
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, mul_zero,
        Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro τ hτ
      obtain ⟨hτP, hτc, hnot⟩ := (mem_outerFacetsFinset_iff (familyYPre_finite hm)).mp hτ
      obtain ⟨_, _, rfl⟩ := (facet_familyY_one_iff τ).mp ⟨hτP, hτc⟩
      exact hnot (Finset.mem_insert_self _ _)
    | succ k'' =>
      have hk'' : 1 ≤ k'' + 1 := Nat.succ_pos k''
      rw [(inner_outer_facets_familyY_succ hm hk'').2, ih hk'', innerFacetCount_familyY hm hk'']
      simp only [Nat.add_sub_cancel]; rw [Finset.sum_range_succ, mul_add]

/-- Exact total $m$-simplex count of $Y_k$: for all $1 \le m$ and $k \ge 1$,
$$
  |S_m(Y_k)| = (m + 1) \sum_{j = 0}^{k - 1} m^j.
$$
-/
theorem facetCount_familyY_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Nat.card ((familyY m k).RealizationCell m) =
      (m + 1) * ∑ j ∈ Finset.range k, m ^ j := by
  classical
  have _ := (isSimplicialMComplex_familyY (m := m) (k := k) hm).finite_face
  let _ := Fintype.ofFinite ((familyY m k).RealizationCell m)
  have hfin := familyYPre_finite (m := m) (k := k) hm
  let I := innerFacetsFinset m (familyYPre m k)
  let O := outerFacetsFinset m (familyYPre m k)
  have hdisj : Disjoint I O := Finset.disjoint_left.mpr fun σ hI hO ↦
    ((mem_outerFacetsFinset_iff hfin).mp hO).2.2 ((mem_innerFacetsFinset_iff hfin).mp hI).2.2
  have hunion_img :
      (fun σ : (familyY m k).RealizationCell m ↦ σ.1.1.image Subtype.val) ''
        (Set.univ : Set ((familyY m k).RealizationCell m)) =
        ((I ∪ O : Finset (Finset ℕ)) : Set _) := by
    ext τ; simp only [Set.mem_image, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union]
    rw [mem_innerFacetsFinset_iff hfin, mem_outerFacetsFinset_iff hfin]
    refine ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ (by_cases
      (fun hc : centralVertex m ∈ σ.1.1.image Subtype.val ↦ Or.inl ⟨mem_familyY_iff.mp σ.1.2,
        by rw [Finset.card_image_of_injective _ Subtype.val_injective, σ.2], hc⟩)
      (fun hc ↦ Or.inr ⟨mem_familyY_iff.mp σ.1.2,
        by rw [Finset.card_image_of_injective _ Subtype.val_injective, σ.2], hc⟩)),
      fun h ↦ h.elim (fun ⟨hP, hc, _⟩ ↦ ⟨liftYCell τ hP hc, liftYCell_image_val τ hP hc⟩)
        (fun ⟨hP, hc, _⟩ ↦ ⟨liftYCell τ hP hc, liftYCell_image_val τ hP hc⟩)⟩
  rw [← Set.ncard_univ, ← Set.ncard_image_of_injective _ (fun _ _ h ↦
      RealizationCell.ext (Finset.image_injective Subtype.val_injective h)),
    hunion_img, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
    innerFacetCount_familyY hm hk, outerFacetCount_familyY hm hk]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_sub_one, ← mul_add, add_comm (m ^ r), Finset.sum_range_succ]

/-- Concrete $m = 2, k = 2$ facet-count witness (`Comb_Boundary_Cheeger_Inequality.tex`,
lines 558–563): $|S_2(Y_2)| = 9 \neq 6 = (2 + 1) \cdot 2^{2 - 1}$, witnessing that the paper
omitted the $3$ outer $2$-simplices preserved from $Y_1$ in its facet-count summation. -/
theorem facetCount_familyY_two_two_eq_nine :
    Nat.card ((familyY 2 2).RealizationCell 2) = 9 ∧
      9 ≠ (2 + 1) * 2 ^ (2 - 1) := by
  have h := facetCount_familyY_eq (m := 2) (k := 2) (by omega) (by omega)
  exact ⟨h.trans (by decide), by decide⟩

end FacetCountsAndBoundary

end Papers.arxiv_1209_5091

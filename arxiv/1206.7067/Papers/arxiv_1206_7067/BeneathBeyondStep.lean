module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vissarion Fisikopoulos, Luis Peñaranda,
   "Faster Geometric Algorithms via Dynamic Determinant Computation", arXiv:1206.7067,
   https://arxiv.org/abs/1206.7067, DOI: https://doi.org/10.1016/j.comgeo.2015.12.001. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1206_7067.BeneathBeyondDefs
public import Papers.arxiv_1206_7067.GeometryDefs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_1206_7067.PolytopeDiamond
import Papers.arxiv_1206_7067.PolytopeHRep

/-!
# Invariant Preservation for the Beneath-and-Beyond Insertion Step

This module proves `bbInsertStep_invariant`: inserting a new general-position point `a ∉ conv(S)`
via `bbInsertStep` preserves all nine fields of `BBInvariant` (triangulation covering, pairwise
proper intersections, unique incident cells for hull facets, supporting hyperplanes including
horizon facets, interior two-cell sharing, and exact dynamic adjugate/determinant caches), adds
at least one new `d`-simplex cell, and obeys all per-predicate and cumulative arithmetic bounds.
-/

public section

namespace Papers.arxiv_1206_7067

open Set Finset
open scoped Matrix

/-! ## 1. Factored Step Lemmas -/

section StepHelpers

private theorem gp_subset_insert {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d)} (hgp : IsGeneralPosition (insert a S)) :
    IsGeneralPosition S := by
  rw [isGeneralPosition_iff_subset_card]
  intro T hTS hTcard
  exact (isGeneralPosition_iff_subset_card _).mp hgp T
    (hTS.trans (Finset.subset_insert a S)) hTcard

private theorem hullFacet_sub_card {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st)
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : F ∈ st.hullFacets) :
    F ⊆ S ∧ F.card = d := by
  rcases hinv.facets_unique_cell F hF with ⟨cell, ⟨hcell, hFcell⟩, _⟩
  rcases mem_cellFacets_iff.mp hFcell with ⟨hsub, hcard⟩
  exact ⟨hsub.trans (hinv.cells_subset cell hcell), hcard⟩

private theorem hullFacet_supp {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st)
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : F ∈ st.hullFacets) :
    IsSupportingHyperplane (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))
      (facetFunctional st F) ∧
    convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) =
      {x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) | facetFunctional st F x = 0} := by
  rcases hinv.facets_unique_cell F hF with ⟨cell, ⟨hcell, hFcell⟩, _⟩
  rcases cell.existsUnique_opposite_index (hinv.cells_indep cell hcell) hFcell with ⟨i, hFi, _⟩
  rw [hinv.facetFunctional_eq_of_mem hF hcell hFi]
  exact hinv.facets_supporting F hF cell hcell i hFi

private theorem facetFunctional_ne_zero_of_gp {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st) {a : EuclideanSpace ℝ (Fin d)}
    (hgp : IsGeneralPosition (insert a S)) (haS : a ∉ S)
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : F ∈ st.hullFacets) :
    facetFunctional st F a ≠ 0 := by
  intro h0
  have hsub := hullFacet_sub_card hinv hF
  have hsupp := hullFacet_supp hinv hF
  have haF : a ∈ F := mem_facet_of_generalPosition_of_eq_zero hgp
    (hsub.1.trans (Finset.subset_insert a S)) hsub.2 hsupp.1.linear_ne_zero
    (fun y hy ↦ by
      have hm : y ∈ convexHull ℝ (F : Set _) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hy)
      rw [hsupp.2] at hm; exact hm.2)
    (Finset.mem_insert_self a S) h0
  exact haS (hsub.1 haF)

private theorem visibleFacets_nonempty {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {st : BBState d} (hinv : BBInvariant S st)
    {a : EuclideanSpace ℝ (Fin d)}
    (ha_out : a ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :
    (st.hullFacets.filter (fun F ↦ facetFunctional st F a < 0)).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  apply ha_out
  rw [hinv.mem_convexHull_iff hd]
  intro F hF
  by_contra hlt
  push Not at hlt
  have hmem : F ∈ st.hullFacets.filter (fun F ↦ facetFunctional st F a < 0) :=
    Finset.mem_filter.mpr ⟨hF, hlt⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty F hmem

/-- Every visible facet `F ∈ V` produces a valid cached cell in `(bbLoop st.cells a Q.toList).1`. -/
private theorem newCell_of_visible {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st) {a : EuclideanSpace ℝ (Fin d)}
    (hgp : IsGeneralPosition (insert a S)) (haS : a ∉ S)
    {F : Finset (EuclideanSpace ℝ (Fin d))}
    (hFQ : F ∈ st.hullFacets) (hlt : facetFunctional st F a < 0) :
    ∃ cell' ∈ (bbLoop st.cells a st.hullFacets.toList).1,
      cell'.vertexSet = insert a F ∧
      AffineIndependent ℝ cell'.verts ∧
      cell'.adj = (orientationMatrix cell'.verts).adjugate ∧
      cell'.det = orientationDet cell'.verts ∧ cell'.det ≠ 0 := by
  classical
  have hsub := hullFacet_sub_card hinv hFQ
  rcases hinv.facets_unique_cell F hFQ with ⟨cell, ⟨hcell, hFcell⟩, _⟩
  rcases cell.existsUnique_opposite_index (hinv.cells_indep cell hcell) hFcell with ⟨i, hFi, _⟩
  have hspec := bbFacetStep_spec hinv hFQ hcell hFi (a := a)
  simp only [hlt, ↓reduceIte] at hspec
  set cell' : CellRecord d :=
    ⟨Function.update cell.verts i a,
      (orientationMatrix (Function.update cell.verts i a)).adjugate,
      orientationDet (Function.update cell.verts i a)⟩
  have hcell'_mem : cell' ∈ (bbLoop st.cells a st.hullFacets.toList).1 :=
    (bbLoop_mem_newCells_iff st.cells a st.hullFacets.toList cell').mpr
      ⟨F, Finset.mem_toList.mpr hFQ, hspec⟩
  have hvs : cell'.vertexSet = insert a F :=
    CellRecord.vertexSet_update_eq_insert (hinv.cells_indep cell hcell) hFi a _ _
  have haF : a ∉ F := fun h ↦ haS (hsub.1 h)
  let C' : Finset (EuclideanSpace ℝ (Fin d)) := insert a F
  have hcard' : C'.card = d + 1 := by rw [Finset.card_insert_of_notMem haF, hsub.2]
  have hind_set : AffineIndependent ℝ ((↑) : C' → EuclideanSpace ℝ (Fin d)) :=
    (isGeneralPosition_iff_subset_card _).mp hgp C' (Finset.insert_subset_insert a hsub.1) hcard'
  have hinj' : Function.Injective cell'.verts := by
    intro j₁ j₂ heq
    by_cases h1 : j₁ = i
    · by_cases h2 : j₂ = i
      · exact h1.trans h2.symm
      · subst h1
        simp only [cell', Function.update_self, Function.update_of_ne h2] at heq
        have : a ∈ F := by
          rw [heq, hFi]
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ h2 ((hinv.cells_indep cell hcell).injective h),
             cell.mem_vertexSet_iff.mpr ⟨j₂, rfl⟩⟩
        exact (haF this).elim
    · by_cases h2 : j₂ = i
      · subst h2
        simp only [cell', Function.update_self, Function.update_of_ne h1] at heq
        have : a ∈ F := by
          rw [← heq, hFi]
          exact Finset.mem_erase.mpr
            ⟨fun h ↦ h1 ((hinv.cells_indep cell hcell).injective h),
             cell.mem_vertexSet_iff.mpr ⟨j₁, rfl⟩⟩
        exact (haF this).elim
      · simp only [cell', Function.update_of_ne h1, Function.update_of_ne h2] at heq
        exact (hinv.cells_indep cell hcell).injective heq
  let emb : Fin (d + 1) ↪ C' :=
    ⟨fun j ↦ ⟨cell'.verts j, by
        change cell'.verts j ∈ insert a F
        rw [← hvs]; exact cell'.mem_vertexSet_iff.mpr ⟨j, rfl⟩⟩,
     fun _ _ h ↦ hinj' (congrArg Subtype.val h)⟩
  have hind' : AffineIndependent ℝ cell'.verts := hind_set.comp_embedding emb
  have hdet' : cell'.det ≠ 0 := (affineIndependent_iff_orientationDet_ne_zero cell'.verts).mp hind'
  exact ⟨cell', hcell'_mem, hvs, hind', rfl, rfl, hdet'⟩

/-- Every cell produced in `(bbLoop st.cells a Q.toList).1` comes from a visible facet `F ∈ V`. -/
private theorem visible_of_newCell {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st) {a : EuclideanSpace ℝ (Fin d)}
    (hgp : IsGeneralPosition (insert a S)) (haS : a ∉ S)
    {cell' : CellRecord d}
    (hcell' : cell' ∈ (bbLoop st.cells a st.hullFacets.toList).1) :
    ∃ F ∈ st.hullFacets, facetFunctional st F a < 0 ∧
      cell'.vertexSet = insert a F ∧
      AffineIndependent ℝ cell'.verts ∧
      cell'.adj = (orientationMatrix cell'.verts).adjugate ∧
      cell'.det = orientationDet cell'.verts ∧ cell'.det ≠ 0 := by
  classical
  rcases (bbLoop_mem_newCells_iff st.cells a st.hullFacets.toList cell').mp hcell' with
    ⟨F, hFlist, hstep⟩
  have hFQ : F ∈ st.hullFacets := Finset.mem_toList.mp hFlist
  rcases hinv.facets_unique_cell F hFQ with ⟨cell, ⟨hcell, hFcell⟩, _⟩
  rcases cell.existsUnique_opposite_index (hinv.cells_indep cell hcell) hFcell with ⟨i, hFi, _⟩
  have hspec := bbFacetStep_spec hinv hFQ hcell hFi (a := a)
  by_cases hlt : facetFunctional st F a < 0
  · simp only [hlt, ↓reduceIte] at hspec
    obtain ⟨r₁, hr₁_mem, hvs, hind', hadj', hdet', hdet_ne'⟩ :=
      newCell_of_visible hinv hgp haS hFQ hlt
    have hr₁_eq : r₁ = cell' := by
      rcases (bbLoop_mem_newCells_iff st.cells a st.hullFacets.toList r₁).mp hr₁_mem with
        ⟨F', hF'l, hF'step⟩
      have hF'Q : F' ∈ st.hullFacets := Finset.mem_toList.mp hF'l
      rcases hinv.facets_unique_cell F' hF'Q with ⟨r', ⟨hr', hF'r'⟩, _⟩
      rcases r'.existsUnique_opposite_index (hinv.cells_indep r' hr') hF'r' with ⟨j', hF'j', _⟩
      have hs' := bbFacetStep_spec hinv hF'Q hr' hF'j' (a := a)
      split_ifs at hs' with hv'
      · rw [hF'step] at hs'
        have hr₁_def := Option.some.inj hs'
        have hvs1 : r₁.vertexSet = insert a F' := by
          rw [hr₁_def]
          exact CellRecord.vertexSet_update_eq_insert (hinv.cells_indep r' hr') hF'j' a _ _
        have haF : a ∉ F := fun h ↦ haS ((hullFacet_sub_card hinv hFQ).1 h)
        have haF' : a ∉ F' := fun h ↦ haS ((hullFacet_sub_card hinv hF'Q).1 h)
        have hFF' : F' = F := by
          have h1 : insert a F' = insert a F := hvs1.symm.trans hvs
          ext y
          by_cases hya : y = a
          · subst hya; simp [haF, haF']
          · have hy := Finset.ext_iff.mp h1 y
            simpa [Finset.mem_insert, hya] using hy
        subst hFF'
        rw [hstep] at hF'step
        exact Option.some.inj hF'step.symm
      · rw [hF'step] at hs'; cases hs'
    subst hr₁_eq
    exact ⟨F, hFQ, hlt, hvs, hind', hadj', hdet', hdet_ne'⟩
  · simp only [hlt, ↓reduceIte] at hspec
    rw [hstep] at hspec; cases hspec

/-- Exact characterization of `(bbInsertStep st a).hullFacets` (`Q'`). -/
private theorem bbInsertStep_hullFacets_iff {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {st : BBState d} (hinv : BBInvariant S st)
    {a : EuclideanSpace ℝ (Fin d)} (hgp : IsGeneralPosition (insert a S)) (haS : a ∉ S)
    (G : Finset (EuclideanSpace ℝ (Fin d))) :
    G ∈ (bbInsertStep st a).hullFacets ↔
      (G ∈ st.hullFacets ∧ G ∉ st.hullFacets.filter (fun F ↦ facetFunctional st F a < 0)) ∨
      (a ∈ G ∧ G.card = d ∧
        ((st.hullFacets.filter (fun F ↦ facetFunctional st F a < 0)).filter
          (fun F ↦ G.erase a ⊆ F)).card = 1) := by
  classical
  rw [bbInsertStep_hullFacets, Finset.mem_symmDiff, bbLoop_mem_symAcc_iff]
  set Q := st.hullFacets
  set V := Q.filter (fun F ↦ facetFunctional st F a < 0)
  have hodd1 : Odd (1 : ℕ) := ⟨0, rfl⟩
  have hgpS : IsGeneralPosition S := gp_subset_insert hgp
  let p : Finset (EuclideanSpace ℝ (Fin d)) → Bool := fun F ↦
    match (bbFacetStep st.cells a F).1 with
    | some rec' => @decide (G ∈ cellFacets rec'.vertexSet) (Classical.propDecidable _)
    | none => false
  have hcount_eq :
      Q.toList.countP p = (V.filter (fun F ↦ G ∈ cellFacets (insert a F))).card := by
    have h1 : Q.toList.countP p = (Q.filter (fun F ↦ p F = true)).card := by
      rw [List.countP_eq_length_filter]
      have hnd : (Q.toList.filter p).Nodup := (Finset.nodup_toList Q).filter p
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext F; simp
    rw [h1]
    congr 1; ext F
    simp only [Finset.mem_filter, V]
    constructor
    · rintro ⟨hFQ, hp⟩
      rcases hinv.facets_unique_cell F hFQ with ⟨cell, ⟨hcell, hFcell⟩, _⟩
      rcases cell.existsUnique_opposite_index (hinv.cells_indep cell hcell) hFcell with
        ⟨i, hFi, _⟩
      have hspec := bbFacetStep_spec hinv hFQ hcell hFi (a := a)
      by_cases hlt : facetFunctional st F a < 0
      · simp only [hlt, ↓reduceIte] at hspec
        simp only [p, hspec, decide_eq_true_eq] at hp
        rw [CellRecord.vertexSet_update_eq_insert (hinv.cells_indep cell hcell) hFi a] at hp
        exact ⟨⟨hFQ, hlt⟩, hp⟩
      · simp only [hlt, ↓reduceIte] at hspec
        simp [p, hspec] at hp
    · rintro ⟨⟨hFQ, hlt⟩, hG⟩
      refine ⟨hFQ, ?_⟩
      rcases hinv.facets_unique_cell F hFQ with ⟨cell, ⟨hcell, hFcell⟩, _⟩
      rcases cell.existsUnique_opposite_index (hinv.cells_indep cell hcell) hFcell with
        ⟨i, hFi, _⟩
      have hspec := bbFacetStep_spec hinv hFQ hcell hFi (a := a)
      simp only [hlt, ↓reduceIte] at hspec
      simp only [p, hspec, decide_eq_true_eq]
      rwa [CellRecord.vertexSet_update_eq_insert (hinv.cells_indep cell hcell) hFi a]
  have h_eq : ∀ q : Finset (EuclideanSpace ℝ (Fin d)) → Bool, (∀ F, q F = p F) →
      Q.toList.countP q = (V.filter (fun F ↦ G ∈ cellFacets (insert a F))).card := by
    intro q hq; rw [show q = p from funext hq]; exact hcount_eq
  rw [h_eq]
  on_goal 2 =>
    intro F; dsimp only [p]; cases (bbFacetStep st.cells a F).1 <;> simp
  by_cases haG : a ∈ G
  · have hGnotQ : G ∉ Q := fun hGQ ↦ haS ((hullFacet_sub_card hinv hGQ).1 haG)
    simp only [hGnotQ, false_and, not_false_eq_true, and_true, false_or, haG, true_and]
    by_cases hGcard : G.card = d
    · have hfilt_eq : V.filter (fun F ↦ G ∈ cellFacets (insert a F)) =
          V.filter (fun F ↦ G.erase a ⊆ F) := by
        ext F
        simp only [Finset.mem_filter, mem_cellFacets_iff, hGcard, and_true]
        constructor
        · rintro ⟨hFV, hsub⟩
          refine ⟨hFV, fun y hy ↦ ?_⟩
          rcases Finset.mem_erase.mp hy with ⟨hya, hyG⟩
          exact (Finset.mem_insert.mp (hsub hyG)).resolve_left hya
        · rintro ⟨hFV, hsub⟩
          refine ⟨hFV, fun y hy ↦ ?_⟩
          by_cases hya : y = a
          · subst hya; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hsub (Finset.mem_erase.mpr ⟨hya, hy⟩))
      rw [hfilt_eq]
      simp only [hGcard, true_and]
      have hcard_le2 : (V.filter (fun F ↦ G.erase a ⊆ F)).card ≤ 2 := by
        by_cases hne : (V.filter (fun F ↦ G.erase a ⊆ F)).Nonempty
        · obtain ⟨F₀, hF₀⟩ := hne
          rcases Finset.mem_filter.mp hF₀ with ⟨hF₀V, hRF₀⟩
          have hF₀Q : F₀ ∈ Q := (Finset.mem_filter.mp hF₀V).1
          have hRcard : (G.erase a).card = d - 1 := by
            rw [Finset.card_erase_of_mem haG, hGcard]
          have hQ2 := hinv.ridge_card_eq_two hd hgpS hF₀Q hRF₀ hRcard
          have hsub :
              V.filter (fun F ↦ G.erase a ⊆ F) ⊆ Q.filter (fun F ↦ G.erase a ⊆ F) :=
            fun F hF ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).1, (Finset.mem_filter.mp hF).2⟩
          calc
            (V.filter (fun F ↦ G.erase a ⊆ F)).card
                ≤ (Q.filter (fun F ↦ G.erase a ⊆ F)).card := Finset.card_le_card hsub
            _ = 2 := hQ2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      constructor
      · intro hodd; rcases hodd with ⟨k, hk⟩; omega
      · intro h1; rw [h1]; exact hodd1
    · have hemp : V.filter (fun F ↦ G ∈ cellFacets (insert a F)) = ∅ := by
        ext F; simp [mem_cellFacets_iff, hGcard]
      rw [hemp]; simp [hGcard]
  · have hfilt_eq : V.filter (fun F ↦ G ∈ cellFacets (insert a F)) =
        if G ∈ V then {G} else ∅ := by
      split_ifs with hGV
      · ext F
        simp only [Finset.mem_filter, Finset.mem_singleton, mem_cellFacets_iff]
        constructor
        · rintro ⟨hFV, hGsub, hGcard⟩
          have hsubF : G ⊆ F := fun y hy ↦ by
            have hya : y ≠ a := fun h ↦ haG (h ▸ hy)
            exact (Finset.mem_insert.mp (hGsub hy)).resolve_left hya
          exact (Finset.eq_of_subset_of_card_le hsubF
            (by rw [hGcard, (hullFacet_sub_card hinv (Finset.mem_filter.mp hFV).1).2])).symm
        · rintro rfl
          exact ⟨hGV, Finset.subset_insert a F,
            (hullFacet_sub_card hinv (Finset.mem_filter.mp hGV).1).2⟩
      · ext F
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, mem_cellFacets_iff]
        intro hFV hGsub hGcard
        have hsubF : G ⊆ F := fun y hy ↦ by
          have hya : y ≠ a := fun h ↦ haG (h ▸ hy)
          exact (Finset.mem_insert.mp (hGsub hy)).resolve_left hya
        have hEq : G = F := Finset.eq_of_subset_of_card_le hsubF
          (by rw [hGcard, (hullFacet_sub_card hinv (Finset.mem_filter.mp hFV).1).2])
        exact hGV (hEq ▸ hFV)
    rw [hfilt_eq]
    by_cases hGV : G ∈ V
    · have hGQ : G ∈ Q := (Finset.mem_filter.mp hGV).1
      simp [hGV, hGQ, haG, hodd1]
    · simp [hGV, haG]

private theorem bbInsertStep_cellFinset_iff {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {st : BBState d} (hinv : BBInvariant S st) {a : EuclideanSpace ℝ (Fin d)}
    (hgp : IsGeneralPosition (insert a S)) (haS : a ∉ S)
    (C : Finset (EuclideanSpace ℝ (Fin d))) :
    C ∈ (bbInsertStep st a).cellFinset ↔
      C ∈ st.cellFinset ∨
      ∃ F ∈ st.hullFacets.filter (fun F ↦ facetFunctional st F a < 0), C = insert a F := by
  classical
  rw [BBState.mem_cellFinset_iff, bbInsertStep_cells]
  constructor
  · rintro ⟨cell, hcell, rfl⟩
    rcases List.mem_append.mp hcell with hold | hnew
    · exact Or.inl (st.mem_cellFinset_iff.mpr ⟨cell, hold, rfl⟩)
    · rcases visible_of_newCell hinv hgp haS hnew with ⟨F, hFQ, hlt, hvs, _⟩
      exact Or.inr ⟨F, Finset.mem_filter.mpr ⟨hFQ, hlt⟩, hvs⟩
  · rintro (hold | ⟨F, hFV, rfl⟩)
    · rcases st.mem_cellFinset_iff.mp hold with ⟨cell, hcell, rfl⟩
      exact ⟨cell, List.mem_append_left _ hcell, rfl⟩
    · rcases Finset.mem_filter.mp hFV with ⟨hFQ, hlt⟩
      rcases newCell_of_visible hinv hgp haS hFQ hlt with ⟨cell', hcell', hvs, _⟩
      exact ⟨cell', List.mem_append_right _ hcell', hvs⟩

/-- Preservation of triangulation covering (`triangulation_union`). -/
private theorem bbInsertStep_union {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {st : BBState d} (hinv : BBInvariant S st)
    {a : EuclideanSpace ℝ (Fin d)} (hgp : IsGeneralPosition (insert a S)) (haS : a ∉ S)
    (ha_out : a ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :
    (⋃ C ∈ (bbInsertStep st a).cellFinset,
      convexHull ℝ (C : Set (EuclideanSpace ℝ (Fin d)))) =
    convexHull ℝ ((insert a S : Finset (EuclideanSpace ℝ (Fin d))) :
      Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  set Q := st.hullFacets
  set V := Q.filter (fun F ↦ facetFunctional st F a < 0)
  have hV_ne : V.Nonempty := visibleFacets_nonempty hd hinv ha_out
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.iUnion₂_subset fun C hC ↦ convexHull_mono ?_
    rcases (bbInsertStep_cellFinset_iff hinv hgp haS C).mp hC with hold | ⟨F, hFV, rfl⟩
    · rcases st.mem_cellFinset_iff.mp hold with ⟨cell, hcell, rfl⟩
      exact_mod_cast (hinv.cells_subset cell hcell).trans (Finset.subset_insert a S)
    · exact_mod_cast Finset.insert_subset_insert a
        (hullFacet_sub_card hinv (Finset.mem_filter.mp hFV).1).1
  · intro x hx
    rw [Finset.coe_insert] at hx
    by_cases hxS : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
    · rw [← hinv.triangulation_union] at hxS
      rcases Set.mem_iUnion₂.mp hxS with ⟨C, hC, hxC⟩
      exact Set.mem_iUnion₂.mpr
        ⟨C, (bbInsertStep_cellFinset_iff hinv hgp haS C).mpr (Or.inl hC), hxC⟩
    · by_cases hxa : x = a
      · subst hxa
        obtain ⟨F₀, hF₀V⟩ := hV_ne
        refine Set.mem_iUnion₂.mpr
          ⟨insert x F₀,
           (bbInsertStep_cellFinset_iff hinv hgp haS _).mpr (Or.inr ⟨F₀, hF₀V, rfl⟩), ?_⟩
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self x F₀))
      · have hSne : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
          rcases List.exists_mem_of_ne_nil st.cells hinv.cells_nonempty with ⟨cell, hcell⟩
          exact ⟨cell.verts ⟨0, by omega⟩, Finset.mem_coe.mpr
            (hinv.cells_subset cell hcell (cell.mem_vertexSet_iff.mpr ⟨⟨0, by omega⟩, rfl⟩))⟩
        obtain ⟨y, hyS, lam, ⟨hlam0, hlam1⟩, hx_eq⟩ := (mem_convexHull_insert_iff hSne).mp hx
        have hlam_pos : 0 < lam := by
          refine lt_of_le_of_ne hlam0 ?_
          intro h0
          rw [← h0, sub_zero, one_smul, zero_smul, add_zero] at hx_eq
          exact hxS (hx_eq ▸ hyS)
        let ratio : Finset (EuclideanSpace ℝ (Fin d)) → ℝ :=
          fun F ↦ facetFunctional st F y / (facetFunctional st F y - facetFunctional st F a)
        obtain ⟨Fstar, hFstarV, hFstar_min⟩ := Finset.exists_min_image V ratio hV_ne
        set tstar : ℝ := ratio Fstar
        have hFstarQ : Fstar ∈ Q := (Finset.mem_filter.mp hFstarV).1
        have hFstar_a : facetFunctional st Fstar a < 0 := (Finset.mem_filter.mp hFstarV).2
        have hFstar_y : 0 ≤ facetFunctional st Fstar y :=
          (hullFacet_supp hinv hFstarQ).1.nonneg_of_mem hyS
        have hdenom_pos : 0 < facetFunctional st Fstar y - facetFunctional st Fstar a := by
          linarith
        have htstar0 : 0 ≤ tstar := div_nonneg hFstar_y (le_of_lt hdenom_pos)
        have htstar_lt1 : tstar < 1 := (div_lt_one hdenom_pos).mpr (by linarith)
        let z : EuclideanSpace ℝ (Fin d) := (1 - tstar) • y + tstar • a
        have hzS : z ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [hinv.mem_convexHull_iff hd]
          intro F hFQ
          rw [affineMap_line]
          have hFy : 0 ≤ facetFunctional st F y := (hullFacet_supp hinv hFQ).1.nonneg_of_mem hyS
          by_cases hFV : F ∈ V
          · have hFa : facetFunctional st F a < 0 := (Finset.mem_filter.mp hFV).2
            have hd_pos : 0 < facetFunctional st F y - facetFunctional st F a := by linarith
            have hle : tstar ≤ ratio F := hFstar_min F hFV
            have hmul : tstar * (facetFunctional st F y - facetFunctional st F a) ≤
                facetFunctional st F y := (le_div_iff₀ hd_pos).mp hle
            linarith
          · have hFa : 0 ≤ facetFunctional st F a := by
              by_contra hlt; push Not at hlt
              exact hFV (Finset.mem_filter.mpr ⟨hFQ, hlt⟩)
            nlinarith
        have hz_Fstar : z ∈ convexHull ℝ (Fstar : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [(hullFacet_supp hinv hFstarQ).2]
          refine ⟨hzS, ?_⟩
          rw [affineMap_line]
          simp only [tstar, ratio]
          field_simp [ne_of_gt hdenom_pos]
          ring
        have htstar_lt_lam : tstar < lam := by
          by_contra hge
          push Not at hge
          apply hxS
          rw [hinv.mem_convexHull_iff hd]
          intro F hFQ
          rw [hx_eq, affineMap_line]
          have hFy : 0 ≤ facetFunctional st F y := (hullFacet_supp hinv hFQ).1.nonneg_of_mem hyS
          by_cases hFV : F ∈ V
          · have hFa : facetFunctional st F a < 0 := (Finset.mem_filter.mp hFV).2
            have hd_pos : 0 < facetFunctional st F y - facetFunctional st F a := by linarith
            have hle : lam ≤ ratio F := hge.trans (hFstar_min F hFV)
            have hmul : lam * (facetFunctional st F y - facetFunctional st F a) ≤
                facetFunctional st F y := (le_div_iff₀ hd_pos).mp hle
            linarith
          · have hFa : 0 ≤ facetFunctional st F a := by
              by_contra hlt; push Not at hlt
              exact hFV (Finset.mem_filter.mpr ⟨hFQ, hlt⟩)
            nlinarith
        have h1t_pos : 0 < 1 - tstar := sub_pos.mpr htstar_lt1
        let μ : ℝ := (lam - tstar) / (1 - tstar)
        have hμ0 : 0 ≤ μ := div_nonneg (by linarith) (le_of_lt h1t_pos)
        have hμ1 : μ ≤ 1 := (div_le_one h1t_pos).mpr (by linarith)
        have hx_comb : x = (1 - μ) • z + μ • a := by
          have h1μ : 1 - μ = (1 - lam) / (1 - tstar) := by
            simp only [μ]; field_simp [ne_of_gt h1t_pos]; ring
          have hc1 : (1 - μ) * (1 - tstar) = 1 - lam := by
            rw [h1μ]; field_simp [ne_of_gt h1t_pos]
          have hc2 : (1 - μ) * tstar + μ = lam := by
            simp only [μ]; field_simp [ne_of_gt h1t_pos]; ring
          rw [hx_eq]
          calc
            (1 - lam) • y + lam • a
                = ((1 - μ) * (1 - tstar)) • y + ((1 - μ) * tstar + μ) • a := by rw [hc1, hc2]
            _ = (1 - μ) • ((1 - tstar) • y + tstar • a) + μ • a := by
                  simp only [smul_add, smul_smul, add_smul]; abel
        refine Set.mem_iUnion₂.mpr
          ⟨insert a Fstar,
           (bbInsertStep_cellFinset_iff hinv hgp haS _).mpr (Or.inr ⟨Fstar, hFstarV, rfl⟩), ?_⟩
        rw [Finset.coe_insert]
        have hFne : (Fstar : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
          have hc : 0 < Fstar.card := by rw [(hullFacet_sub_card hinv hFstarQ).2]; omega
          exact Finset.coe_nonempty.mpr (Finset.card_pos.mp hc)
        exact (mem_convexHull_insert_iff hFne).mpr ⟨z, hz_Fstar, μ, ⟨hμ0, hμ1⟩, hx_comb⟩

/-- Preservation of pairwise cell intersections (`triangulation_inter`). -/
private theorem bbInsertStep_inter {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {st : BBState d} (hinv : BBInvariant S st)
    {a : EuclideanSpace ℝ (Fin d)} (hgp : IsGeneralPosition (insert a S)) (haS : a ∉ S)
    {C₁ C₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hC₁ : C₁ ∈ (bbInsertStep st a).cellFinset) (hC₂ : C₂ ∈ (bbInsertStep st a).cellFinset) :
    convexHull ℝ (C₁ : Set (EuclideanSpace ℝ (Fin d))) ∩
      convexHull ℝ (C₂ : Set (EuclideanSpace ℝ (Fin d))) =
      convexHull ℝ ((C₁ ∩ C₂ : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
  classical
  set V := st.hullFacets.filter (fun F ↦ facetFunctional st F a < 0)
  refine Set.Subset.antisymm ?_
    (Set.subset_inter (convexHull_mono (by exact_mod_cast Finset.inter_subset_left))
      (convexHull_mono (by exact_mod_cast Finset.inter_subset_right)))
  rintro x ⟨hx₁, hx₂⟩
  have hOldNew : ∀ {Cold F : Finset (EuclideanSpace ℝ (Fin d))},
      Cold ∈ st.cellFinset → F ∈ V →
      x ∈ convexHull ℝ (Cold : Set (EuclideanSpace ℝ (Fin d))) →
      x ∈ convexHull ℝ ((insert a F : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) →
      x ∈ convexHull ℝ ((Cold ∩ insert a F : Finset (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
    intro Cold F hCold hFV hxCold hxNew
    have hFQ : F ∈ st.hullFacets := (Finset.mem_filter.mp hFV).1
    have hFa : facetFunctional st F a < 0 := (Finset.mem_filter.mp hFV).2
    have hFne : (F : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
      Finset.coe_nonempty.mpr
        (Finset.card_pos.mp (by rw [(hullFacet_sub_card hinv hFQ).2]; omega))
    rw [Finset.coe_insert] at hxNew
    obtain ⟨y, hyF, t, ⟨ht0, ht1⟩, hx_eq⟩ := (mem_convexHull_insert_iff hFne).mp hxNew
    have hxS : x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))) := by
      rcases st.mem_cellFinset_iff.mp hCold with ⟨cell, hcell, rfl⟩
      exact convexHull_mono (by exact_mod_cast hinv.cells_subset cell hcell) hxCold
    have hphi_x : 0 ≤ facetFunctional st F x := (hullFacet_supp hinv hFQ).1.nonneg_of_mem hxS
    have hphi_y : facetFunctional st F y = 0 := by
      rw [(hullFacet_supp hinv hFQ).2] at hyF; exact hyF.2
    rw [hx_eq, affineMap_line, hphi_y, mul_zero, zero_add] at hphi_x
    have ht_zero : t = 0 := by nlinarith
    have hxy : x = y := by rw [hx_eq, ht_zero]; simp
    have hxF : x ∈ convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin d))) := hxy ▸ hyF
    rcases hinv.facets_unique_cell F hFQ with ⟨cellF, ⟨hcellF, hFcellF⟩, _⟩
    have hx_inter := mem_convexHull_inter_facets hinv hCold
      (st.mem_cellFinset_iff.mpr ⟨cellF, hcellF, rfl⟩) Finset.Subset.rfl
      (mem_cellFacets_iff.mp hFcellF).1 hxCold hxF
    exact convexHull_mono
      (by exact_mod_cast Finset.inter_subset_inter_left (Finset.subset_insert a F)) hx_inter
  rcases (bbInsertStep_cellFinset_iff hinv hgp haS C₁).mp hC₁ with h1 | ⟨F₁, hF₁V, rfl⟩
  · rcases (bbInsertStep_cellFinset_iff hinv hgp haS C₂).mp hC₂ with h2 | ⟨F₂, hF₂V, rfl⟩
    · rw [← hinv.triangulation_inter C₁ h1 C₂ h2]; exact ⟨hx₁, hx₂⟩
    · exact hOldNew h1 hF₂V hx₁ hx₂
  · rcases (bbInsertStep_cellFinset_iff hinv hgp haS C₂).mp hC₂ with h2 | ⟨F₂, hF₂V, rfl⟩
    · rw [Finset.inter_comm]; exact hOldNew h2 hF₁V hx₂ hx₁
    · by_cases hxa : x = a
      · subst hxa
        exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
          (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩))
      · have hF₁Q : F₁ ∈ st.hullFacets := (Finset.mem_filter.mp hF₁V).1
        have hF₂Q : F₂ ∈ st.hullFacets := (Finset.mem_filter.mp hF₂V).1
        have hF₁ne : (F₁ : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
          Finset.coe_nonempty.mpr
            (Finset.card_pos.mp (by rw [(hullFacet_sub_card hinv hF₁Q).2]; omega))
        have hF₂ne : (F₂ : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
          Finset.coe_nonempty.mpr
            (Finset.card_pos.mp (by rw [(hullFacet_sub_card hinv hF₂Q).2]; omega))
        rw [Finset.coe_insert] at hx₁ hx₂
        obtain ⟨y₁, hy₁, t₁, ⟨ht₁0, ht₁1⟩, hx_eq₁⟩ := (mem_convexHull_insert_iff hF₁ne).mp hx₁
        obtain ⟨y₂, hy₂, t₂, ⟨ht₂0, ht₂1⟩, hx_eq₂⟩ := (mem_convexHull_insert_iff hF₂ne).mp hx₂
        have ht₁_lt : t₁ < 1 := lt_of_le_of_ne ht₁1 fun h1 ↦ hxa (by rw [hx_eq₁, h1]; simp)
        have ht₂_lt : t₂ < 1 := lt_of_le_of_ne ht₂1 fun h1 ↦ hxa (by rw [hx_eq₂, h1]; simp)
        have ht_eq : t₁ = t₂ := by
          rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
          · exfalso
            have h1t₁ : 0 < 1 - t₁ := sub_pos.mpr ht₁_lt
            have hy₁_eq : y₁ = ((1 - t₂) / (1 - t₁)) • y₂ + ((t₂ - t₁) / (1 - t₁)) • a := by
              have hdiff : (1 - t₁) • y₁ = (1 - t₂) • y₂ + (t₂ - t₁) • a := by
                have h := hx_eq₁.symm.trans hx_eq₂
                calc
                  (1 - t₁) • y₁ = ((1 - t₁) • y₁ + t₁ • a) - t₁ • a := by abel
                  _ = ((1 - t₂) • y₂ + t₂ • a) - t₁ • a := by rw [h]
                  _ = (1 - t₂) • y₂ + (t₂ - t₁) • a := by rw [sub_smul t₂ t₁ a]; abel
              have := congrArg ((1 - t₁)⁻¹ • ·) hdiff
              simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt h1t₁), one_smul] at this
              simpa [div_eq_inv_mul] using this
            have hcoeff : (1 - t₂) / (1 - t₁) = 1 - (t₂ - t₁) / (1 - t₁) := by
              field_simp [ne_of_gt h1t₁]; ring
            rw [hcoeff] at hy₁_eq
            have hphi1 : 0 ≤ facetFunctional st F₂ y₁ :=
              (hullFacet_supp hinv hF₂Q).1.nonneg_of_mem
                (convexHull_mono (by exact_mod_cast (hullFacet_sub_card hinv hF₁Q).1) hy₁)
            have hphi2 : facetFunctional st F₂ y₂ = 0 := by
              rw [(hullFacet_supp hinv hF₂Q).2] at hy₂; exact hy₂.2
            have hFa2 : facetFunctional st F₂ a < 0 := (Finset.mem_filter.mp hF₂V).2
            rw [hy₁_eq, affineMap_line, hphi2, mul_zero, zero_add] at hphi1
            have hpos_r : 0 < (t₂ - t₁) / (1 - t₁) := div_pos (by linarith) h1t₁
            nlinarith
          · exact heq
          · exfalso
            have h1t₂ : 0 < 1 - t₂ := sub_pos.mpr ht₂_lt
            have hy₂_eq : y₂ = ((1 - t₁) / (1 - t₂)) • y₁ + ((t₁ - t₂) / (1 - t₂)) • a := by
              have hdiff : (1 - t₂) • y₂ = (1 - t₁) • y₁ + (t₁ - t₂) • a := by
                have h := hx_eq₂.symm.trans hx_eq₁
                calc
                  (1 - t₂) • y₂ = ((1 - t₂) • y₂ + t₂ • a) - t₂ • a := by abel
                  _ = ((1 - t₁) • y₁ + t₁ • a) - t₂ • a := by rw [h]
                  _ = (1 - t₁) • y₁ + (t₁ - t₂) • a := by rw [sub_smul t₁ t₂ a]; abel
              have := congrArg ((1 - t₂)⁻¹ • ·) hdiff
              simp only [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt h1t₂), one_smul] at this
              simpa [div_eq_inv_mul] using this
            have hcoeff : (1 - t₁) / (1 - t₂) = 1 - (t₁ - t₂) / (1 - t₂) := by
              field_simp [ne_of_gt h1t₂]; ring
            rw [hcoeff] at hy₂_eq
            have hphi2 : 0 ≤ facetFunctional st F₁ y₂ :=
              (hullFacet_supp hinv hF₁Q).1.nonneg_of_mem
                (convexHull_mono (by exact_mod_cast (hullFacet_sub_card hinv hF₂Q).1) hy₂)
            have hphi1 : facetFunctional st F₁ y₁ = 0 := by
              rw [(hullFacet_supp hinv hF₁Q).2] at hy₁; exact hy₁.2
            have hFa1 : facetFunctional st F₁ a < 0 := (Finset.mem_filter.mp hF₁V).2
            rw [hy₂_eq, affineMap_line, hphi1, mul_zero, zero_add] at hphi2
            have hpos_r : 0 < (t₁ - t₂) / (1 - t₂) := div_pos (by linarith) h1t₂
            nlinarith
        have hy_eq : y₁ = y₂ := by
          subst ht_eq
          have h1t₁ : 1 - t₁ ≠ 0 := ne_of_gt (sub_pos.mpr ht₁_lt)
          have hsmul : (1 - t₁) • y₁ = (1 - t₁) • y₂ := by
            have h := hx_eq₁.symm.trans hx_eq₂
            calc
              (1 - t₁) • y₁ = ((1 - t₁) • y₁ + t₁ • a) - t₁ • a := by abel
              _ = ((1 - t₁) • y₂ + t₁ • a) - t₁ • a := by rw [h]
              _ = (1 - t₁) • y₂ := by abel
          exact smul_right_injective _ h1t₁ hsmul
        rcases hinv.facets_unique_cell F₁ hF₁Q with ⟨r₁, ⟨hr₁, hFr₁⟩, _⟩
        rcases hinv.facets_unique_cell F₂ hF₂Q with ⟨r₂, ⟨hr₂, hFr₂⟩, _⟩
        have hy_inter := mem_convexHull_inter_facets hinv
          (st.mem_cellFinset_iff.mpr ⟨r₁, hr₁, rfl⟩)
          (st.mem_cellFinset_iff.mpr ⟨r₂, hr₂, rfl⟩)
          (mem_cellFacets_iff.mp hFr₁).1 (mem_cellFacets_iff.mp hFr₂).1 hy₁ (hy_eq ▸ hy₂)
        have hsub_inter : F₁ ∩ F₂ ⊆ insert a F₁ ∩ insert a F₂ := fun p hp ↦
          Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hp).1,
            Finset.mem_insert_of_mem (Finset.mem_inter.mp hp).2⟩
        have hy_in : y₁ ∈ convexHull ℝ ((insert a F₁ ∩ insert a F₂ : Finset _) :
            Set (EuclideanSpace ℝ (Fin d))) :=
          convexHull_mono (by exact_mod_cast hsub_inter) hy_inter
        have ha_in : a ∈ convexHull ℝ ((insert a F₁ ∩ insert a F₂ : Finset _) :
            Set (EuclideanSpace ℝ (Fin d))) :=
          subset_convexHull ℝ _ (Finset.mem_coe.mpr
            (Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩))
        rw [hx_eq₁]
        exact (convex_convexHull ℝ _) hy_in ha_in (sub_nonneg.mpr ht₁1) ht₁0 (by ring)

/-- Preservation of unique incident cell for every new hull facet (`facets_unique_cell`). -/
private theorem bbInsertStep_facets_uniq {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {st : BBState d} (hinv : BBInvariant S st)
    {a : EuclideanSpace ℝ (Fin d)} (hgp : IsGeneralPosition (insert a S)) (haS : a ∉ S)
    {G : Finset (EuclideanSpace ℝ (Fin d))} (hG : G ∈ (bbInsertStep st a).hullFacets) :
    ∃! cell, cell ∈ (bbInsertStep st a).cells ∧ G ∈ cellFacets cell.vertexSet := by
  classical
  set Q := st.hullFacets
  set V := Q.filter (fun F ↦ facetFunctional st F a < 0)
  have hQ' := (bbInsertStep_hullFacets_iff hd hinv hgp haS G).mp hG
  rcases hQ' with ⟨hGQ, hGnotV⟩ | ⟨haG, hGcard, hcard1⟩
  · rcases hinv.facets_unique_cell G hGQ with ⟨cell₀, ⟨hcell₀, hGcell₀⟩, huniq⟩
    refine ⟨cell₀, ⟨by rw [bbInsertStep_cells]; exact List.mem_append_left _ hcell₀, hGcell₀⟩, ?_⟩
    rintro cell ⟨hcell_mem, hGcell⟩
    rw [bbInsertStep_cells] at hcell_mem
    rcases List.mem_append.mp hcell_mem with hold | hnew
    · exact huniq cell ⟨hold, hGcell⟩
    · exfalso
      rcases visible_of_newCell hinv hgp haS hnew with ⟨F, hFQ, hlt, hvs, _⟩
      rw [hvs, mem_cellFacets_iff] at hGcell
      have haG' : a ∉ G := fun h ↦ haS ((hullFacet_sub_card hinv hGQ).1 h)
      have hGF : G ⊆ F := fun y hy ↦
        (Finset.mem_insert.mp (hGcell.1 hy)).resolve_left (fun h ↦ haG' (h ▸ hy))
      have hEq : G = F := Finset.eq_of_subset_of_card_le hGF
        (by rw [hGcell.2, (hullFacet_sub_card hinv hFQ).2])
      exact hGnotV (hEq ▸ Finset.mem_filter.mpr ⟨hFQ, hlt⟩)
  · obtain ⟨F₁, hF₁_eq⟩ := Finset.card_eq_one.mp hcard1
    have hF₁_mem : F₁ ∈ V.filter (fun F ↦ G.erase a ⊆ F) := by
      rw [hF₁_eq]; exact Finset.mem_singleton_self F₁
    rcases Finset.mem_filter.mp hF₁_mem with ⟨hF₁V, hRF₁⟩
    rcases Finset.mem_filter.mp hF₁V with ⟨hF₁Q, hF₁lt⟩
    obtain ⟨cell₁, hcell₁_new, hvs₁, _⟩ := newCell_of_visible hinv hgp haS hF₁Q hF₁lt
    have hG_cell₁ : G ∈ cellFacets cell₁.vertexSet := by
      rw [hvs₁, mem_cellFacets_iff]
      refine ⟨fun y hy ↦ ?_, hGcard⟩
      by_cases hya : y = a
      · subst hya; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hRF₁ (Finset.mem_erase.mpr ⟨hya, hy⟩))
    refine ⟨cell₁,
      ⟨by rw [bbInsertStep_cells]; exact List.mem_append_right _ hcell₁_new, hG_cell₁⟩, ?_⟩
    rintro cell ⟨hcell_mem, hGcell⟩
    rw [bbInsertStep_cells] at hcell_mem
    rcases List.mem_append.mp hcell_mem with hold | hnew
    · exfalso
      exact haS (hinv.cells_subset cell hold ((mem_cellFacets_iff.mp hGcell).1 haG))
    · rcases visible_of_newCell hinv hgp haS hnew with ⟨F₂, hF₂Q, hF₂lt, hvs₂, _⟩
      have hRF₂ : G.erase a ⊆ F₂ := fun y hy ↦ by
        rcases Finset.mem_erase.mp hy with ⟨hya, hyG⟩
        rw [hvs₂, mem_cellFacets_iff] at hGcell
        exact (Finset.mem_insert.mp (hGcell.1 hyG)).resolve_left hya
      have hF₂_mem : F₂ ∈ V.filter (fun F ↦ G.erase a ⊆ F) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hF₂Q, hF₂lt⟩, hRF₂⟩
      rw [hF₁_eq, Finset.mem_singleton] at hF₂_mem
      subst hF₂_mem
      have hnd := bbLoop_newCells_nodup hinv haS (fun F hF ↦ Finset.mem_toList.mp hF)
        (Finset.nodup_toList Q)
      have hidx : ∀ {l : List (CellRecord d)}, (l.map CellRecord.vertexSet).Nodup →
          ∀ x ∈ l, ∀ y ∈ l, x.vertexSet = y.vertexSet → x = y := by
        intro l hl
        induction l with
        | nil => intro x hx; cases hx
        | cons c0 tl ih =>
          simp only [List.map_cons, List.nodup_cons] at hl
          intro x hx y hy hxy
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact (hl.1 (List.mem_map.mpr ⟨y, hy', hxy.symm⟩)).elim
          · exact (hl.1 (List.mem_map.mpr ⟨x, hx', hxy⟩)).elim
          · exact ih hl.2 x hx' y hy' hxy
      exact hidx hnd cell hnew cell₁ hcell₁_new (hvs₂.trans hvs₁.symm)

/-- Preservation of supporting hyperplanes for all non-visible and horizon facets. -/
private theorem bbInsertStep_facets_supp {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {st : BBState d} (hinv : BBInvariant S st)
    {a : EuclideanSpace ℝ (Fin d)} (hgp : IsGeneralPosition (insert a S)) (haS : a ∉ S)
    {G : Finset (EuclideanSpace ℝ (Fin d))} (hG : G ∈ (bbInsertStep st a).hullFacets)
    {cell : CellRecord d} (hcell : cell ∈ (bbInsertStep st a).cells) {i : Fin (d + 1)}
    (hGi : G = cell.vertexSet.erase (cell.verts i)) :
    IsSupportingHyperplane (convexHull ℝ ((insert a S : Finset _) :
        Set (EuclideanSpace ℝ (Fin d)))) (simplexFacetFunctional cell.verts i) ∧
    convexHull ℝ (G : Set (EuclideanSpace ℝ (Fin d))) =
      {x ∈ convexHull ℝ ((insert a S : Finset _) : Set (EuclideanSpace ℝ (Fin d))) |
        simplexFacetFunctional cell.verts i x = 0} := by
  classical
  set Q := st.hullFacets
  set V := Q.filter (fun F ↦ facetFunctional st F a < 0)
  have hgpS : IsGeneralPosition S := gp_subset_insert hgp
  have hSne : (S : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
    rcases List.exists_mem_of_ne_nil st.cells hinv.cells_nonempty with ⟨r₀, hr₀⟩
    exact ⟨r₀.verts ⟨0, by omega⟩, Finset.mem_coe.mpr
      (hinv.cells_subset r₀ hr₀ (r₀.mem_vertexSet_iff.mpr ⟨⟨0, by omega⟩, rfl⟩))⟩
  rcases (bbInsertStep_hullFacets_iff hd hinv hgp haS G).mp hG with
    ⟨hGQ, hGnotV⟩ | ⟨haG, hGcard, hcard1⟩
  · -- Non-visible old facet `G ∈ Q \ V`.
    have hcell_old : cell ∈ st.cells := by
      rw [bbInsertStep_cells] at hcell
      rcases List.mem_append.mp hcell with hold | hnew
      · exact hold
      · rcases visible_of_newCell hinv hgp haS hnew with ⟨F, hFQ, hlt, hvs, hind', _⟩
        have hGcell : G ∈ cellFacets cell.vertexSet :=
          hGi ▸ cell.erase_mem_cellFacets hind' i
        rw [hvs, mem_cellFacets_iff] at hGcell
        have haG' : a ∉ G := fun h ↦ haS ((hullFacet_sub_card hinv hGQ).1 h)
        have hGF : G ⊆ F := fun y hy ↦
          (Finset.mem_insert.mp (hGcell.1 hy)).resolve_left (fun h ↦ haG' (h ▸ hy))
        have hEq : G = F := Finset.eq_of_subset_of_card_le hGF
          (by rw [hGcell.2, (hullFacet_sub_card hinv hFQ).2])
        exact (hGnotV (hEq ▸ Finset.mem_filter.mpr ⟨hFQ, hlt⟩)).elim
    have hphi_eq := hinv.facetFunctional_eq_of_mem hGQ hcell_old hGi
    rcases hinv.facets_supporting G hGQ cell hcell_old i hGi with ⟨hsupp, hface⟩
    have hphi_a_pos : 0 < simplexFacetFunctional cell.verts i a := by
      rw [← hphi_eq]
      have hge : 0 ≤ facetFunctional st G a := by
        by_contra hlt; push Not at hlt
        exact hGnotV (Finset.mem_filter.mpr ⟨hGQ, hlt⟩)
      exact lt_of_le_of_ne hge (Ne.symm (facetFunctional_ne_zero_of_gp hinv hgp haS hGQ))
    have hnonneg' : ∀ x ∈ convexHull ℝ ((insert a S : Finset _) :
        Set (EuclideanSpace ℝ (Fin d))), 0 ≤ simplexFacetFunctional cell.verts i x := by
      intro x hx
      rw [Finset.coe_insert] at hx
      obtain ⟨y, hyS, t, ⟨ht0, ht1⟩, rfl⟩ := (mem_convexHull_insert_iff hSne).mp hx
      rw [affineMap_line]
      have hy0 := hsupp.nonneg_of_mem hyS
      nlinarith
    constructor
    · rw [isSupportingHyperplane_iff]
      refine ⟨hsupp.linear_ne_zero, hnonneg', ?_⟩
      obtain ⟨x₀, hx₀S, hx₀0⟩ := hsupp.exists_eq_zero
      exact ⟨x₀, convexHull_mono (by exact_mod_cast Finset.subset_insert a S) hx₀S, hx₀0⟩
    · ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hxG
        rw [hface] at hxG
        exact ⟨convexHull_mono (by exact_mod_cast Finset.subset_insert a S) hxG.1, hxG.2⟩
      · rintro ⟨hx', hx0⟩
        rw [Finset.coe_insert] at hx'
        obtain ⟨y, hyS, t, ⟨ht0, ht1⟩, hx_eq⟩ := (mem_convexHull_insert_iff hSne).mp hx'
        rw [hx_eq, affineMap_line] at hx0
        have hy0 := hsupp.nonneg_of_mem hyS
        have ht_zero : t = 0 := by nlinarith
        have hy_zero : simplexFacetFunctional cell.verts i y = 0 := by
          rw [ht_zero, sub_zero, one_mul, zero_mul, add_zero] at hx0; exact hx0
        have hxy : x = y := by rw [hx_eq, ht_zero]; simp
        rw [hface]; exact ⟨hxy ▸ hyS, hxy ▸ hy_zero⟩
  · -- Horizon facet `G = insert a R` (`R = G.erase a`, shared by `F₁ ∈ V` and `F₂ ∈ Q \ V`).
    obtain ⟨F₁, hF₁_eq⟩ := Finset.card_eq_one.mp hcard1
    have hF₁_mem : F₁ ∈ V.filter (fun F ↦ G.erase a ⊆ F) := by
      rw [hF₁_eq]; exact Finset.mem_singleton_self F₁
    rcases Finset.mem_filter.mp hF₁_mem with ⟨hF₁V, hRF₁⟩
    have hF₁Q : F₁ ∈ Q := (Finset.mem_filter.mp hF₁V).1
    set R : Finset (EuclideanSpace ℝ (Fin d)) := G.erase a
    have hRcard : R.card = d - 1 := by rw [Finset.card_erase_of_mem haG, hGcard]
    have hQ_R_card : (Q.filter (fun F ↦ R ⊆ F)).card = 2 :=
      hinv.ridge_card_eq_two hd hgpS hF₁Q hRF₁ hRcard
    have hF₁_QR : F₁ ∈ Q.filter (fun F ↦ R ⊆ F) := Finset.mem_filter.mpr ⟨hF₁Q, hRF₁⟩
    have hother_card : ((Q.filter (fun F ↦ R ⊆ F)).erase F₁).card = 1 := by
      rw [Finset.card_erase_of_mem hF₁_QR, hQ_R_card]
    obtain ⟨F₂, hF₂_eq⟩ := Finset.card_eq_one.mp hother_card
    have hF₂_er : F₂ ∈ (Q.filter (fun F ↦ R ⊆ F)).erase F₁ := by
      rw [hF₂_eq]; exact Finset.mem_singleton_self F₂
    have hF₂_ne : F₂ ≠ F₁ := (Finset.mem_erase.mp hF₂_er).1
    rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase hF₂_er) with ⟨hF₂Q, hRF₂⟩
    have hF₂_notV : F₂ ∉ V := by
      intro hF₂V
      have hmem : F₂ ∈ V.filter (fun F ↦ R ⊆ F) := Finset.mem_filter.mpr ⟨hF₂V, hRF₂⟩
      rw [hF₁_eq, Finset.mem_singleton] at hmem
      exact hF₂_ne hmem
    have hφ₁_a : facetFunctional st F₁ a < 0 := (Finset.mem_filter.mp hF₁V).2
    have hφ₂_a : 0 < facetFunctional st F₂ a := by
      have hge : 0 ≤ facetFunctional st F₂ a := by
        by_contra hlt; push Not at hlt
        exact hF₂_notV (Finset.mem_filter.mpr ⟨hF₂Q, hlt⟩)
      exact lt_of_le_of_ne hge (Ne.symm (facetFunctional_ne_zero_of_gp hinv hgp haS hF₂Q))
    have hcell_new : cell ∈ (bbLoop st.cells a Q.toList).1 := by
      rw [bbInsertStep_cells] at hcell
      rcases List.mem_append.mp hcell with hold | hnew
      · exfalso
        have ha_cell : a ∈ cell.vertexSet := by
          have hGsub : G ⊆ cell.vertexSet := by rw [hGi]; exact Finset.erase_subset _ _
          exact hGsub haG
        exact haS (hinv.cells_subset cell hold ha_cell)
      · exact hnew
    rcases visible_of_newCell hinv hgp haS hcell_new with ⟨F', hF'Q, hF'lt, hvs_cell, hind_cell, _⟩
    have hRF' : R ⊆ F' := fun y hy ↦ by
      rcases Finset.mem_erase.mp hy with ⟨hya, hyG⟩
      have hy_cell : y ∈ cell.vertexSet := by rw [hGi] at hyG; exact (Finset.mem_erase.mp hyG).2
      rw [hvs_cell] at hy_cell
      exact (Finset.mem_insert.mp hy_cell).resolve_left hya
    have hF'_eq : F' = F₁ := by
      have hm : F' ∈ V.filter (fun F ↦ R ⊆ F) :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hF'Q, hF'lt⟩, hRF'⟩
      rw [hF₁_eq, Finset.mem_singleton] at hm; exact hm
    rw [hF'_eq] at hvs_cell
    let c₁ : ℝ := facetFunctional st F₂ a
    let c₂ : ℝ := -facetFunctional st F₁ a
    let ψ : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
      { toFun := fun x ↦ c₁ * facetFunctional st F₁ x + c₂ * facetFunctional st F₂ x
        linear := c₁ • (facetFunctional st F₁).linear + c₂ • (facetFunctional st F₂).linear
        map_vadd' := fun p v ↦ by
          rw [AffineMap.map_vadd, AffineMap.map_vadd]
          simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, vadd_eq_add]
          ring }
    have hψ_apply : ∀ x, ψ x = facetFunctional st F₂ a * facetFunctional st F₁ x +
        (-facetFunctional st F₁ a) * facetFunctional st F₂ x := fun _ ↦ rfl
    have hψ_a : ψ a = 0 := by rw [hψ_apply]; ring
    have hφ_van : ∀ F ∈ Q, ∀ y ∈ F, facetFunctional st F y = 0 := fun F hFQ y hy ↦ by
      have hm : y ∈ convexHull ℝ (F : Set _) := subset_convexHull ℝ _ (Finset.mem_coe.mpr hy)
      rw [(hullFacet_supp hinv hFQ).2] at hm; exact hm.2
    have hψ_G : ∀ y ∈ G, ψ y = 0 := by
      intro y hy
      by_cases hya : y = a
      · subst hya; exact hψ_a
      · have hyR : y ∈ R := Finset.mem_erase.mpr ⟨hya, hy⟩
        rw [hψ_apply, hφ_van F₁ hF₁Q y (hRF₁ hyR), hφ_van F₂ hF₂Q y (hRF₂ hyR)]
        ring
    have hv₁_in_F₁ : cell.verts i ∈ F₁ := by
      have h1 : cell.verts i ∈ insert a F₁ := by
        rw [← hvs_cell]; exact cell.mem_vertexSet_iff.mpr ⟨i, rfl⟩
      have hne_a : cell.verts i ≠ a := fun h ↦ by
        have : a ∉ G := by rw [hGi, ← h]; exact Finset.notMem_erase _ _
        exact this haG
      exact (Finset.mem_insert.mp h1).resolve_left hne_a
    have hv₁_notF₂ : cell.verts i ∉ F₂ := by
      intro hv₁F₂
      have hv₁_notR : cell.verts i ∉ R := fun h ↦ by
        have : cell.verts i ∈ G := (Finset.mem_erase.mp h).2
        rw [hGi] at this; exact Finset.notMem_erase _ _ this
      have hsub : insert (cell.verts i) R ⊆ F₁ ∩ F₂ := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyR
        · exact Finset.mem_inter.mpr ⟨hv₁_in_F₁, hv₁F₂⟩
        · exact Finset.mem_inter.mpr ⟨hRF₁ hyR, hRF₂ hyR⟩
      have hcard_ins : (insert (cell.verts i) R).card = d := by
        rw [Finset.card_insert_of_notMem hv₁_notR, hRcard]; omega
      have hF₁_eq_inter : insert (cell.verts i) R = F₁ := Finset.eq_of_subset_of_card_le
        (hsub.trans Finset.inter_subset_left)
        (by rw [hcard_ins, (hullFacet_sub_card hinv hF₁Q).2])
      have hF₂_eq_inter : insert (cell.verts i) R = F₂ := Finset.eq_of_subset_of_card_le
        (hsub.trans Finset.inter_subset_right)
        (by rw [hcard_ins, (hullFacet_sub_card hinv hF₂Q).2])
      exact hF₂_ne (hF₂_eq_inter.symm.trans hF₁_eq_inter)
    have hφ₂_v₁_pos : 0 < facetFunctional st F₂ (cell.verts i) := by
      have hv₁S : cell.verts i ∈ S := (hullFacet_sub_card hinv hF₁Q).1 hv₁_in_F₁
      have hge := (hullFacet_supp hinv hF₂Q).1.nonneg_of_mem
        (subset_convexHull ℝ _ (Finset.mem_coe.mpr hv₁S))
      refine lt_of_le_of_ne hge fun h0 ↦ hv₁_notF₂ ?_
      exact mem_facet_of_generalPosition_of_eq_zero hgpS (hullFacet_sub_card hinv hF₂Q).1
        (hullFacet_sub_card hinv hF₂Q).2 (hullFacet_supp hinv hF₂Q).1.linear_ne_zero
        (hφ_van F₂ hF₂Q) hv₁S h0.symm
    have hψ_v₁_pos : 0 < ψ (cell.verts i) := by
      rw [hψ_apply, hφ_van F₁ hF₁Q _ hv₁_in_F₁, mul_zero, zero_add]
      exact mul_pos (by linarith) hφ₂_v₁_pos
    have hvan_j : ∀ j : Fin (d + 1), j ≠ i → ψ (cell.verts j) = 0 := by
      intro j hji
      refine hψ_G (cell.verts j) ?_
      rw [hGi]
      exact Finset.mem_erase.mpr ⟨fun h ↦ hji (hind_cell.injective h),
        cell.mem_vertexSet_iff.mpr ⟨j, rfl⟩⟩
    have hprop := affineMap_eq_smul_orientationAffineMap hind_cell i ψ hvan_j
    have hdet_r : orientationDet cell.verts ≠ 0 :=
      (affineIndependent_iff_orientationDet_ne_zero cell.verts).mp hind_cell
    have hscale : ∀ x, ψ x = (ψ (cell.verts i) / orientationDet cell.verts ^ 2) *
        simplexFacetFunctional cell.verts i x := fun x ↦ by
      rw [hprop x, simplexFacetFunctional_apply, orientationAffineMap_apply]
      field_simp [hdet_r]
    have hc_pos : 0 < ψ (cell.verts i) / orientationDet cell.verts ^ 2 :=
      div_pos hψ_v₁_pos (sq_pos_of_ne_zero hdet_r)
    have hψ_nonneg : ∀ x ∈ convexHull ℝ ((insert a S : Finset _) :
        Set (EuclideanSpace ℝ (Fin d))), 0 ≤ ψ x := by
      intro x hx
      rw [Finset.coe_insert] at hx
      obtain ⟨y, hyS, t, ⟨ht0, ht1⟩, rfl⟩ := (mem_convexHull_insert_iff hSne).mp hx
      rw [affineMap_line, hψ_a, mul_zero, add_zero, hψ_apply]
      have h1 := (hullFacet_supp hinv hF₁Q).1.nonneg_of_mem hyS
      have h2 := (hullFacet_supp hinv hF₂Q).1.nonneg_of_mem hyS
      have hsum : 0 ≤ facetFunctional st F₂ a * facetFunctional st F₁ y +
          (-facetFunctional st F₁ a) * facetFunctional st F₂ y := by nlinarith
      exact mul_nonneg (sub_nonneg.mpr ht1) hsum
    have hsf_nonneg : ∀ x ∈ convexHull ℝ ((insert a S : Finset _) :
        Set (EuclideanSpace ℝ (Fin d))), 0 ≤ simplexFacetFunctional cell.verts i x := by
      intro x hx
      have h := hψ_nonneg x hx
      rw [hscale x] at h
      nlinarith
    constructor
    · rw [isSupportingHyperplane_iff]
      refine ⟨simplexFacetFunctional_linear_ne_zero hd hind_cell i, hsf_nonneg, ?_⟩
      refine ⟨a, subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_insert_self a S)), ?_⟩
      have h := hscale a
      rw [hψ_a] at h
      nlinarith
    · ext x
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hxG
        have hGsub : G ⊆ insert a S := by
          intro y hy
          have hyr : y ∈ cell.vertexSet := by rw [hGi] at hy; exact (Finset.mem_erase.mp hy).2
          rw [hvs_cell] at hyr
          exact Finset.insert_subset_insert a (hullFacet_sub_card hinv hF₁Q).1 hyr
        refine ⟨convexHull_mono (by exact_mod_cast hGsub) hxG, ?_⟩
        rw [Finset.mem_convexHull] at hxG
        rcases hxG with ⟨w, _, hw1, hcm⟩
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
        have hψx : ψ x = 0 := by
          rw [← hcm, affineMap_sum_smul _ _ _ _ hw1]
          simp only [id_eq]
          exact Finset.sum_eq_zero fun y hy ↦ by rw [hψ_G y hy, mul_zero]
        have h := hscale x
        rw [hψx] at h
        nlinarith
      · rintro ⟨hx', hsf0⟩
        have hψx : ψ x = 0 := by rw [hscale x, hsf0, mul_zero]
        rw [Finset.mem_convexHull] at hx'
        rcases hx' with ⟨w, hw0, hw1, hcm⟩
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
        have hsum_zero : ∑ p ∈ insert a S, w p * ψ p = 0 := by
          have := affineMap_sum_smul ψ (insert a S) w id hw1
          simp only [id_eq] at this hcm
          rw [← this, hcm, hψx]
        have hterm_nonneg : ∀ p ∈ insert a S, 0 ≤ w p * ψ p := fun p hp ↦
          mul_nonneg (hw0 p hp) (hψ_nonneg p (subset_convexHull ℝ _ (Finset.mem_coe.mpr hp)))
        have hw_zero_off : ∀ p ∈ insert a S, p ∉ G → w p = 0 := by
          intro p hp hpG
          have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero p hp
          have hψp_pos : 0 < ψ p := by
            have hne_a : p ≠ a := fun h ↦ hpG (h ▸ haG)
            have hpS : p ∈ S := (Finset.mem_insert.mp hp).resolve_left hne_a
            have hp_notR : p ∉ R := fun h ↦ hpG (Finset.mem_erase.mp h).2
            have hge1 := (hullFacet_supp hinv hF₁Q).1.nonneg_of_mem
              (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpS))
            have hge2 := (hullFacet_supp hinv hF₂Q).1.nonneg_of_mem
              (subset_convexHull ℝ _ (Finset.mem_coe.mpr hpS))
            have hnot_both : ¬ (p ∈ F₁ ∧ p ∈ F₂) := by
              rintro ⟨hp1, hp2⟩
              have hR_eq : F₁ ∩ F₂ = R := by
                refine Finset.Subset.antisymm ?_ (Finset.subset_inter hRF₁ hRF₂)
                by_contra hnot
                have hlt : R.card < (F₁ ∩ F₂).card :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.subset_inter hRF₁ hRF₂, fun h ↦ hnot (h ▸ Finset.Subset.rfl)⟩)
                have hle : (F₁ ∩ F₂).card ≤ F₁.card :=
                  Finset.card_le_card Finset.inter_subset_left
                have heq_card : (F₁ ∩ F₂).card = F₁.card := by
                  rw [hRcard] at hlt
                  rw [(hullFacet_sub_card hinv hF₁Q).2] at hle ⊢
                  omega
                have hF₁_sub : F₁ ⊆ F₂ := by
                  have h1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
                    (le_of_eq heq_card.symm)
                  rw [← h1]; exact Finset.inter_subset_right
                exact hF₂_ne (Finset.eq_of_subset_of_card_le hF₁_sub
                  (by rw [(hullFacet_sub_card hinv hF₁Q).2,
                    (hullFacet_sub_card hinv hF₂Q).2])).symm
              exact hp_notR (hR_eq ▸ Finset.mem_inter.mpr ⟨hp1, hp2⟩)
            by_cases hp1 : p ∈ F₁
            · have hp2 : p ∉ F₂ := fun h ↦ hnot_both ⟨hp1, h⟩
              have hpos2 : 0 < facetFunctional st F₂ p := lt_of_le_of_ne hge2 fun h0 ↦ hp2
                (mem_facet_of_generalPosition_of_eq_zero hgpS (hullFacet_sub_card hinv hF₂Q).1
                  (hullFacet_sub_card hinv hF₂Q).2 (hullFacet_supp hinv hF₂Q).1.linear_ne_zero
                  (hφ_van F₂ hF₂Q) hpS h0.symm)
              rw [hψ_apply]
              nlinarith
            · have hpos1 : 0 < facetFunctional st F₁ p := lt_of_le_of_ne hge1 fun h0 ↦ hp1
                (mem_facet_of_generalPosition_of_eq_zero hgpS (hullFacet_sub_card hinv hF₁Q).1
                  (hullFacet_sub_card hinv hF₁Q).2 (hullFacet_supp hinv hF₁Q).1.linear_ne_zero
                  (hφ_van F₁ hF₁Q) hpS h0.symm)
              rw [hψ_apply]
              nlinarith
          exact (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt hψp_pos)
        have hGsub : G ⊆ insert a S := fun y hy ↦ by
          have hyr : y ∈ cell.vertexSet := by rw [hGi] at hy; exact (Finset.mem_erase.mp hy).2
          rw [hvs_cell] at hyr
          exact Finset.insert_subset_insert a (hullFacet_sub_card hinv hF₁Q).1 hyr
        have hwG_sum : ∑ p ∈ G, w p = 1 := by
          rw [← hw1]
          exact Finset.sum_subset hGsub fun p hp hpG ↦ hw_zero_off p hp hpG
        rw [Finset.mem_convexHull]
        refine ⟨w, fun p hp ↦ hw0 p (hGsub hp), hwG_sum, ?_⟩
        rw [Finset.centerMass_eq_of_sum_1 _ _ hwG_sum, ← hcm]
        exact Finset.sum_subset hGsub fun p hp hpG ↦ by
          simp only [id_eq]; rw [hw_zero_off p hp hpG, zero_smul]

/-- Preservation of two-cell sharing for non-boundary facets (`interior_facets`). -/
private theorem bbInsertStep_interior {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {st : BBState d} (hinv : BBInvariant S st)
    {a : EuclideanSpace ℝ (Fin d)} (hgp : IsGeneralPosition (insert a S)) (haS : a ∉ S)
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC : C ∈ (bbInsertStep st a).cellFinset)
    {G : Finset (EuclideanSpace ℝ (Fin d))} (hGC : G ∈ cellFacets C) :
    G ∈ (bbInsertStep st a).hullFacets ∨
    ∃ C₂ ∈ (bbInsertStep st a).cellFinset, C₂ ≠ C ∧ G ∈ cellFacets C₂ := by
  classical
  set Q := st.hullFacets
  set V := Q.filter (fun F ↦ facetFunctional st F a < 0)
  have hgpS : IsGeneralPosition S := gp_subset_insert hgp
  rcases (bbInsertStep_cellFinset_iff hinv hgp haS C).mp hC with hCold | ⟨F₁, hF₁V, rfl⟩
  · rcases hinv.interior_facets C hCold G hGC with hGQ | ⟨C₂, hC₂old, hne, hGC₂⟩
    · by_cases hGV : G ∈ V
      · right
        refine ⟨insert a G,
          (bbInsertStep_cellFinset_iff hinv hgp haS _).mpr (Or.inr ⟨G, hGV, rfl⟩), ?_, ?_⟩
        · intro hEq
          have haC : a ∈ C := hEq ▸ Finset.mem_insert_self a G
          rcases st.mem_cellFinset_iff.mp hCold with ⟨cell, hcell, rfl⟩
          exact haS (hinv.cells_subset cell hcell haC)
        · rw [mem_cellFacets_iff]
          exact ⟨Finset.subset_insert a G, (mem_cellFacets_iff.mp hGC).2⟩
      · exact Or.inl ((bbInsertStep_hullFacets_iff hd hinv hgp haS G).mpr (Or.inl ⟨hGQ, hGV⟩))
    · exact Or.inr
        ⟨C₂, (bbInsertStep_cellFinset_iff hinv hgp haS C₂).mpr (Or.inl hC₂old), hne, hGC₂⟩
  · have hF₁Q : F₁ ∈ Q := (Finset.mem_filter.mp hF₁V).1
    rcases mem_cellFacets_iff.mp hGC with ⟨hGsub, hGcard⟩
    by_cases haG : a ∈ G
    · set R := G.erase a
      have hRcard : R.card = d - 1 := by rw [Finset.card_erase_of_mem haG, hGcard]
      have hRF₁ : R ⊆ F₁ := fun y hy ↦ by
        rcases Finset.mem_erase.mp hy with ⟨hya, hyG⟩
        exact (Finset.mem_insert.mp (hGsub hyG)).resolve_left hya
      have hQ_R_card : (Q.filter (fun F ↦ R ⊆ F)).card = 2 :=
        hinv.ridge_card_eq_two hd hgpS hF₁Q hRF₁ hRcard
      have hF₁_QR : F₁ ∈ Q.filter (fun F ↦ R ⊆ F) := Finset.mem_filter.mpr ⟨hF₁Q, hRF₁⟩
      have hother_card : ((Q.filter (fun F ↦ R ⊆ F)).erase F₁).card = 1 := by
        rw [Finset.card_erase_of_mem hF₁_QR, hQ_R_card]
      obtain ⟨F₂, hF₂_eq⟩ := Finset.card_eq_one.mp hother_card
      have hF₂_er : F₂ ∈ (Q.filter (fun F ↦ R ⊆ F)).erase F₁ := by
        rw [hF₂_eq]; exact Finset.mem_singleton_self F₂
      have hF₂_ne : F₂ ≠ F₁ := (Finset.mem_erase.mp hF₂_er).1
      rcases Finset.mem_filter.mp (Finset.mem_of_mem_erase hF₂_er) with ⟨hF₂Q, hRF₂⟩
      by_cases hF₂V : F₂ ∈ V
      · right
        refine ⟨insert a F₂,
          (bbInsertStep_cellFinset_iff hinv hgp haS _).mpr (Or.inr ⟨F₂, hF₂V, rfl⟩), ?_, ?_⟩
        · intro hEq
          have haF₁ : a ∉ F₁ := fun h ↦ haS ((hullFacet_sub_card hinv hF₁Q).1 h)
          have haF₂ : a ∉ F₂ := fun h ↦ haS ((hullFacet_sub_card hinv hF₂Q).1 h)
          apply hF₂_ne
          ext y
          by_cases hya : y = a
          · subst hya; simp [haF₁, haF₂]
          · have hy := Finset.ext_iff.mp hEq y
            simpa [Finset.mem_insert, hya] using hy
        · rw [mem_cellFacets_iff]
          refine ⟨fun y hy ↦ ?_, hGcard⟩
          by_cases hya : y = a
          · subst hya; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (hRF₂ (Finset.mem_erase.mpr ⟨hya, hy⟩))
      · left
        rw [bbInsertStep_hullFacets_iff hd hinv hgp haS G]
        right
        refine ⟨haG, hGcard, ?_⟩
        have hfilt_eq : V.filter (fun F ↦ R ⊆ F) = {F₁} := by
          ext F
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hFV, hRF⟩
            have hFQR : F ∈ Q.filter (fun F ↦ R ⊆ F) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hFV).1, hRF⟩
            by_cases hFF₁ : F = F₁
            · exact hFF₁
            · have hmem : F ∈ (Q.filter (fun F ↦ R ⊆ F)).erase F₁ :=
                Finset.mem_erase.mpr ⟨hFF₁, hFQR⟩
              rw [hF₂_eq, Finset.mem_singleton] at hmem
              exact (hF₂V (hmem ▸ hFV)).elim
          · rintro rfl; exact ⟨hF₁V, hRF₁⟩
        rw [hfilt_eq, Finset.card_singleton]
    · have hGF₁ : G ⊆ F₁ := fun y hy ↦
        (Finset.mem_insert.mp (hGsub hy)).resolve_left (fun h ↦ haG (h ▸ hy))
      have hEq : G = F₁ := Finset.eq_of_subset_of_card_le hGF₁
        (by rw [hGcard, (hullFacet_sub_card hinv hF₁Q).2])
      subst hEq
      rcases hinv.facets_unique_cell G hF₁Q with ⟨cellOld, ⟨hcellOld, hGcellOld⟩, _⟩
      right
      refine ⟨cellOld.vertexSet,
        (bbInsertStep_cellFinset_iff hinv hgp haS _).mpr
          (Or.inl (st.mem_cellFinset_iff.mpr ⟨cellOld, hcellOld, rfl⟩)),
        ?_, hGcellOld⟩
      intro hEq
      have ha_old : a ∈ cellOld.vertexSet := hEq ▸ Finset.mem_insert_self a G
      exact haS (hinv.cells_subset cellOld hcellOld ha_old)

end StepHelpers

/-! ## 2. Main Step Invariant Theorem -/

/-- **Main step theorem for Algorithm 1 (`AlgBB`)**: inserting a new general-position point
`a ∉ conv(S)` via `bbInsertStep` preserves `BBInvariant` on `insert a S`, strictly increases
the number of cells by at least `1`, and respects all per-predicate and cumulative operation
bounds. -/
theorem bbInsertStep_invariant {d : ℕ} (hd : 1 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))} {st : BBState d}
    (hinv : BBInvariant S st)
    {a : EuclideanSpace ℝ (Fin d)}
    (hgp : IsGeneralPosition (insert a S))
    (haS : a ∉ S)
    (ha_out : a ∉ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :
    BBInvariant (insert a S) (bbInsertStep st a) ∧
    st.cells.length + 1 ≤ (bbInsertStep st a).cells.length ∧
    (bbInsertStep st a).predicateOps ≤
      st.predicateOps + st.hullFacets.card * bbPredicateOpBound d ∧
    (bbInsertStep st a).predicateCount = st.predicateCount + st.hullFacets.card ∧
    (bbInsertStep st a).maxPredicateOps ≤ max st.maxPredicateOps (bbPredicateOpBound d) := by
  classical
  set Q := st.hullFacets
  have hcells_nodup : ((bbInsertStep st a).cells.map CellRecord.vertexSet).Nodup := by
    rw [bbInsertStep_cells, List.map_append, List.nodup_append]
    refine ⟨hinv.cells_nodup,
      bbLoop_newCells_nodup hinv haS (fun F hF ↦ Finset.mem_toList.mp hF) (Finset.nodup_toList Q),
      ?_⟩
    intro C₁ hC₁ C₂ hC₂ hEq
    subst hEq
    rcases List.mem_map.mp hC₁ with ⟨r₁, hr₁, rfl⟩
    rcases List.mem_map.mp hC₂ with ⟨r₂, hr₂, hvs⟩
    rcases visible_of_newCell hinv hgp haS hr₂ with ⟨F, _, _, hvs₂, _⟩
    have ha_in : a ∈ r₁.vertexSet := by rw [← hvs, hvs₂]; exact Finset.mem_insert_self a F
    exact haS (hinv.cells_subset r₁ hr₁ ha_in)
  have hcells_len : st.cells.length + 1 ≤ (bbInsertStep st a).cells.length := by
    rw [bbInsertStep_cells, List.length_append]
    obtain ⟨F₀, hF₀V⟩ := visibleFacets_nonempty hd hinv ha_out
    rcases Finset.mem_filter.mp hF₀V with ⟨hF₀Q, hF₀lt⟩
    obtain ⟨cell₀, hcell₀, _⟩ := newCell_of_visible hinv hgp haS hF₀Q hF₀lt
    have hpos : 0 < (bbLoop st.cells a st.hullFacets.toList).1.length :=
      List.length_pos_of_mem hcell₀
    omega
  have hloop_ops := bbLoop_ops_le st.cells a Q.toList
  have hlen_list : Q.toList.length = Q.card := Finset.length_toList Q
  refine ⟨{
    cells_nodup := hcells_nodup
    cells_nonempty := by
      intro hemp
      rw [bbInsertStep_cells, List.append_eq_nil_iff] at hemp
      exact hinv.cells_nonempty hemp.1
    cells_indep := by
      intro cell hcell
      rw [bbInsertStep_cells] at hcell
      rcases List.mem_append.mp hcell with hold | hnew
      · exact hinv.cells_indep cell hold
      · rcases visible_of_newCell hinv hgp haS hnew with ⟨_, _, _, _, hind', _⟩; exact hind'
    cells_subset := by
      intro cell hcell
      rw [bbInsertStep_cells] at hcell
      rcases List.mem_append.mp hcell with hold | hnew
      · exact (hinv.cells_subset cell hold).trans (Finset.subset_insert a S)
      · rcases visible_of_newCell hinv hgp haS hnew with ⟨F, hFQ, _, hvs, _⟩
        rw [hvs]
        exact Finset.insert_subset_insert a (hullFacet_sub_card hinv hFQ).1
    cells_cache := by
      intro cell hcell
      rw [bbInsertStep_cells] at hcell
      rcases List.mem_append.mp hcell with hold | hnew
      · exact hinv.cells_cache cell hold
      · rcases visible_of_newCell hinv hgp haS hnew with ⟨_, _, _, _, _, hadj', hdet', hdet_ne'⟩
        exact ⟨hadj', hdet', hdet_ne'⟩
    triangulation_union := bbInsertStep_union hd hinv hgp haS ha_out
    triangulation_inter := fun _ hC₁ _ hC₂ ↦ bbInsertStep_inter hd hinv hgp haS hC₁ hC₂
    facets_unique_cell := fun _ hG ↦ bbInsertStep_facets_uniq hd hinv hgp haS hG
    facets_supporting := fun _ hG _ hcell _ hGi ↦
      bbInsertStep_facets_supp hd hinv hgp haS hG hcell hGi
    interior_facets := fun _ hC _ hGC ↦ bbInsertStep_interior hd hinv hgp haS hC hGC
  }, hcells_len, ?_, bbInsertStep_predicateCount st a, ?_⟩
  · rw [bbInsertStep_predicateOps, ← hlen_list]
    exact Nat.add_le_add_left hloop_ops.1 _
  · rw [bbInsertStep_maxPredicateOps]
    exact max_le_max_left _ hloop_ops.2

end Papers.arxiv_1206_7067

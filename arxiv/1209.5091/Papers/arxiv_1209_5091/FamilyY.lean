module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.FamilyYCounts
import Mathlib.Algebra.Field.ZMod

/-!
# Cheeger Bounds, Proposition 2.10(2), and Lower-Bound Impossibility on Family $Y_k$

Lemma 2.16 ($h^{m - 1}(Y_k) \ge 1 / k$), Lemma 2.17 ($h_m(Y_k) \le 1 / m^{k - 1}$ and the sharp
bound $1 / \sum_{j = 0}^{k - 1} m^j$), Proposition 2.10(2)
($\lambda^{m - 1}(Y_k) \le 1 / m^{k - 1}$), maximum codimension-one coface degree $\le 2$, and
Section 1.2 lower-bound impossibility on the simplicial $m$-ball family $Y_k$ (`familyY m k`)
from `arXiv:1209.5091` (*A Cheeger-type inequality on simplicial complexes* by John Steenbergen,
Caroline Klivans, and Sayan Mukherjee).

## Main declarations

- **Lemma 2.16 and depth invariant** (`Papers.arxiv_1209_5091`):
  `exists_coboundary_eq_single_avoiding_centralVertex`, `simplicialRadius_familyY_le`,
  `coboundaryCheeger_familyY_ge`.
- **Lemma 2.17, Proposition 2.10(2), and lower-bound impossibility** (`Papers.arxiv_1209_5091`):
  `boundaryCheeger_familyY_le_sharp`, `boundaryCheeger_familyY_le`, `upSpectralGap_familyY_le`,
  `tendsto_upSpectralGap_familyY`, `cofaceCount_familyY_le_two`,
  `not_exists_cheeger_lower_bound_familyY`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.6 (lines 543–552): Lemma 2.16 ($h^{m - 1}(Y_k) \ge 1 / k$).
  - Section 2.6 (lines 554–567): Lemma 2.17 ($h_m(Y_k) \le 1 / m^{k - 1}$) and Proposition
    2.10(2) ($\lambda^{m - 1}(Y_k) \le 1 / m^{k - 1}$).
  - Section 1.2 (lines 128–131) and Section 2.6 (lines 425–438): failure of the lower bound
    $\lambda^{m - 1} \ge C (h^{m - 1})^{p_2} / \max d_s$ on the non-branching $m$-balls $Y_k$.

## Formalization Notes

- As formalized in `Papers.arxiv_1209_5091.FamilyYCounts`, the proof of Lemma 2.17
  (`Comb_Boundary_Cheeger_Inequality.tex`, lines 558–563) omits the $(m + 1) \sum_{j = 0}^{k - 2}
  m^j$ preserved outer $m$-simplices, giving $|S_m(Y_k)| = (m + 1) \sum_{j = 0}^{k - 1} m^j$.
  Since $\sum_{j = 0}^{k - 1} m^j \ge m^{k - 1}$, the upper bound $h_m(Y_k) \le 1 / m^{k - 1}$ of
  Lemma 2.17 holds unconditionally and strengthens to `boundaryCheeger_familyY_le_sharp`.
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-! ### 1. Lemma 2.16, Lemma 2.17, Proposition 2.10(2), and lower-bound impossibility -/

section Lemma216And217

private theorem facet_of_familyY_succ_iff {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (τ : Finset ℕ) :
    (τ ∈ familyYPre m (k + 1) ∧ τ.card = m + 1) ↔
      (τ ∈ familyYPre m k ∧ τ.card = m + 1 ∧ centralVertex m ∉ τ) ∨
        ∃ p ∈ innerSubdivisionPairs m (familyYPre m k),
          ∃ v ∈ p.1, τ = insert p.2 (p.1.erase v) := by
  have hfin := familyYPre_finite (m := m) (k := k) hm
  have hvalid := validFacetSubdivisionPairs_innerSubdivisionPairs hfin
    (fun _ hσ ↦ (familyYPre_isPure hm).card_le hσ)
  rw [familyYPre_succ hk, subdivideInnerStep_def, facets_iteratedStellarSubdivision hvalid τ]
  refine or_congr_left (and_congr_right fun hτP ↦ and_congr_right fun hτc ↦ ⟨fun h hc ↦ ?_,
    fun hnot p hp heq ↦ hnot (heq ▸ ((mem_innerFacetsFinset_iff hfin).mp
      (mem_innerSubdivisionPairs_iff hp).1).2.2)⟩)
  obtain ⟨q, hq, rfl⟩ := (innerFacetsFinset_sub_pairs_fst τ).mp
    ((mem_innerFacetsFinset_iff hfin).mpr ⟨hτP, hτc, hc⟩)
  exact h q hq rfl

private theorem cell_img_card {m k d : ℕ} (s : (familyY m k).RealizationCell d) :
    (s.1.1.image Subtype.val).card = d + 1 := by
  rw [Finset.card_image_of_injective _ Subtype.val_injective, s.2]

private theorem cell_ext_img {m k d : ℕ} {s t : (familyY m k).RealizationCell d}
    (h : s.1.1.image Subtype.val = t.1.1.image Subtype.val) : s = t :=
  RealizationCell.ext (Finset.image_injective Subtype.val_injective h)

private theorem liftYCell_subset_iff {m k d₁ d₂ : ℕ} {τ : Finset ℕ}
    (hτP : τ ∈ familyYPre m k) (hτc : τ.card = d₁ + 1)
    {η : (familyY m k).RealizationCell d₂} :
    (liftYCell τ hτP hτc).1.1 ⊆ η.1.1 ↔ τ ⊆ η.1.1.image Subtype.val := by
  refine ⟨fun h ↦ liftYCell_image_val τ hτP hτc ▸ Finset.image_subset_image h, fun h x hx ↦ ?_⟩
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp
    (h (liftYCell_image_val τ hτP hτc ▸ Finset.mem_image_of_mem Subtype.val hx))
  exact Subtype.val_injective hyx ▸ hy

private def pushforwardCochain {q k : ℕ} (ϕ : SimplicialCochain (familyY (q + 1) k) (ZMod 2) q) :
    SimplicialCochain (familyY (q + 1) (k + 1)) (ZMod 2) q := fun s ↦
  let _ := Classical.propDecidable
  let _ := instDecidableEqNat
  if hmem : centralVertex (q + 1) ∉ s.1.1.image Subtype.val ∧
      s.1.1.image Subtype.val ∈ familyYPre (q + 1) k then
    ϕ (liftYCell (s.1.1.image Subtype.val) hmem.2 (cell_img_card s))
  else 0

private theorem pushforwardCochain_apply_of_mem {q k : ℕ}
    (ϕ : SimplicialCochain (familyY (q + 1) k) (ZMod 2) q)
    {s : (familyY (q + 1) (k + 1)).RealizationCell q}
    (hmem : centralVertex (q + 1) ∉ s.1.1.image Subtype.val ∧
      s.1.1.image Subtype.val ∈ familyYPre (q + 1) k) :
    pushforwardCochain ϕ s = ϕ (liftYCell (s.1.1.image Subtype.val) hmem.2 (cell_img_card s)) := by
  unfold pushforwardCochain
  dsimp only
  exact dite_eq_left hmem

private theorem pushforwardCochain_apply_of_notMem {q k : ℕ}
    (ϕ : SimplicialCochain (familyY (q + 1) k) (ZMod 2) q)
    {s : (familyY (q + 1) (k + 1)).RealizationCell q}
    (hnot : ¬ (centralVertex (q + 1) ∉ s.1.1.image Subtype.val ∧
      s.1.1.image Subtype.val ∈ familyYPre (q + 1) k)) :
    pushforwardCochain ϕ s = 0 := by
  unfold pushforwardCochain
  dsimp only
  exact dite_eq_right hnot

private theorem pushforwardCochain_props {q k : ℕ} (hm : 1 ≤ q + 1)
    (ϕ : SimplicialCochain (familyY (q + 1) k) (ZMod 2) q) :
    cochainHammingNorm (pushforwardCochain ϕ) ≤ cochainHammingNorm ϕ ∧
      ∀ s ∈ Function.support (pushforwardCochain ϕ),
        centralVertex (q + 1) ∉ s.1.1.image Subtype.val := by
  classical
  have _ := (isSimplicialMComplex_familyY (m := q + 1) (k := k) hm).finite_face
  have _ := (isSimplicialMComplex_familyY (m := q + 1) (k := k + 1) hm).finite_face
  have hmem_of : ∀ s ∈ Function.support (pushforwardCochain ϕ),
      centralVertex (q + 1) ∉ s.1.1.image Subtype.val ∧
        s.1.1.image Subtype.val ∈ familyYPre (q + 1) k := fun s hs ↦ by
    by_contra hnot; exact hs (pushforwardCochain_apply_of_notMem ϕ hnot)
  refine ⟨?_, fun s hs ↦ (hmem_of s hs).1⟩
  by_cases hemp : (Function.support (pushforwardCochain ϕ)).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hemp
    let f : (familyY (q + 1) (k + 1)).RealizationCell q →
        (familyY (q + 1) k).RealizationCell q := fun s ↦
      if h : centralVertex (q + 1) ∉ s.1.1.image Subtype.val ∧
          s.1.1.image Subtype.val ∈ familyYPre (q + 1) k then
        liftYCell (s.1.1.image Subtype.val) h.2 (cell_img_card s)
      else liftYCell (s₀.1.1.image Subtype.val) (hmem_of s₀ hs₀).2 (cell_img_card s₀)
    have hf_inj : Set.InjOn f (Function.support (pushforwardCochain ϕ)) :=
      fun s₁ hs₁ s₂ hs₂ hfeq ↦ cell_ext_img <| by
        simpa only [f, dite_eq_left (hmem_of s₁ hs₁), dite_eq_left (hmem_of s₂ hs₂),
          liftYCell_image_val] using congrArg
          (fun c : (familyY (q + 1) k).RealizationCell q ↦ c.1.1.image Subtype.val) hfeq
    have hf_maps : f '' Function.support (pushforwardCochain ϕ) ⊆ Function.support ϕ := by
      rintro _ ⟨s, hs, rfl⟩
      have hm' := hmem_of s hs; dsimp only [f]; rw [dite_eq_left hm']
      exact fun h0 ↦ hs ((pushforwardCochain_apply_of_mem ϕ hm').trans h0)
    rw [cochainHammingNorm_def, cochainHammingNorm_def, ← Set.InjOn.ncard_image hf_inj]
    exact Set.ncard_le_ncard hf_maps (Set.toFinite _)
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [cochainHammingNorm_def, hemp, Set.ncard_empty]; exact Nat.zero_le _

private theorem coboundaryMap_zmod2_eq_sum_filter {ι₀ : Type} [LinearOrder ι₀] {q : ℕ}
    (K₀ : AbstractSimplicialComplex ι₀) [Fintype (K₀.RealizationCell q)]
    (ψ : SimplicialCochain K₀ (ZMod 2) q) (τ : K₀.RealizationCell (q + 1))
    [DecidablePred (fun s : K₀.RealizationCell q ↦ s.1.1 ⊆ τ.1.1)] :
    coboundaryMap K₀ (ZMod 2) q ψ τ =
      ∑ s ∈ Finset.univ.filter (fun s : K₀.RealizationCell q ↦ s.1.1 ⊆ τ.1.1), ψ s := by
  classical
  rw [coboundaryMap_zmod2_apply]
  have hbij : Finset.univ.image τ.face =
      Finset.univ.filter (fun s : K₀.RealizationCell q ↦ s.1.1 ⊆ τ.1.1) := by
    ext s; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ τ.face_val_subset j,
      fun hsub ↦ (τ.exists_face_eq_iff_subset s).mpr hsub⟩
  rw [← hbij, Finset.sum_image (fun j₁ _ j₂ _ heq ↦ τ.face_injective heq)]

private theorem coboundary_single_apply_of_subset {ι₀ : Type} [LinearOrder ι₀] {q : ℕ}
    {K₀ : AbstractSimplicialComplex ι₀} [DecidableEq (K₀.RealizationCell q)]
    (s : K₀.RealizationCell q)
    {τ : K₀.RealizationCell (q + 1)} (hsub : s.1.1 ⊆ τ.1.1) :
    coboundaryMap K₀ (ZMod 2) q (Pi.single s (1 : ZMod 2)) τ = 1 := by
  rw [coboundaryMap_zmod2_apply]
  obtain ⟨j₀, hj₀⟩ := (τ.exists_face_eq_iff_subset s).mpr hsub
  rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ by
      rw [Pi.single_apply, ite_eq_right_iff.mpr fun h ↦
        (hj (τ.face_injective (h.trans hj₀.symm))).elim])
    (fun h ↦ (h (Finset.mem_univ j₀)).elim)]
  simp [hj₀]

private theorem coboundary_single_apply_of_not_subset {ι₀ : Type} [LinearOrder ι₀] {q : ℕ}
    {K₀ : AbstractSimplicialComplex ι₀} [DecidableEq (K₀.RealizationCell q)]
    (s : K₀.RealizationCell q)
    {τ : K₀.RealizationCell (q + 1)} (hnsub : ¬ s.1.1 ⊆ τ.1.1) :
    coboundaryMap K₀ (ZMod 2) q (Pi.single s (1 : ZMod 2)) τ = 0 := by
  rw [coboundaryMap_zmod2_apply]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [Pi.single_apply, ite_eq_right_iff.mpr fun h ↦
      (hnsub (by rw [← h]; exact τ.face_val_subset j)).elim]

private theorem pushforwardCochain_coboundary_old {q k : ℕ} (hm : 1 ≤ q + 1)
    (ϕ : SimplicialCochain (familyY (q + 1) k) (ZMod 2) q)
    (η : (familyY (q + 1) k).RealizationCell (q + 1))
    (hη_outer : centralVertex (q + 1) ∉ η.1.1.image Subtype.val)
    (η' : (familyY (q + 1) (k + 1)).RealizationCell (q + 1))
    (hη'_img : η'.1.1.image Subtype.val = η.1.1.image Subtype.val) :
    coboundaryMap (familyY (q + 1) (k + 1)) (ZMod 2) q (pushforwardCochain ϕ) η' =
      coboundaryMap (familyY (q + 1) k) (ZMod 2) q ϕ η := by
  have _ := (isSimplicialMComplex_familyY (m := q + 1) (k := k) hm).finite_face
  have _ := (isSimplicialMComplex_familyY (m := q + 1) (k := k + 1) hm).finite_face
  let _ := Fintype.ofFinite ((familyY (q + 1) k).RealizationCell q)
  let _ := Fintype.ofFinite ((familyY (q + 1) (k + 1)).RealizationCell q)
  rw [coboundaryMap_zmod2_eq_sum_filter, coboundaryMap_zmod2_eq_sum_filter]
  have hs_memP : ∀ s : (familyY (q + 1) (k + 1)).RealizationCell q, s.1.1 ⊆ η'.1.1 →
      s.1.1.image Subtype.val ∈ familyYPre (q + 1) k := fun s hsub ↦
    (familyYPre (q + 1) k).isRelLowerSet_faces (mem_familyY_iff.mp η.1.2) |>.2
      (hη'_img ▸ Finset.image_subset_image hsub)
      (Finset.card_pos.mp ((cell_img_card s).symm ▸ Nat.succ_pos q))
  refine Finset.sum_bij (fun s hs ↦
      liftYCell (s.1.1.image Subtype.val) (hs_memP s (Finset.mem_filter.mp hs).2) (cell_img_card s))
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (liftYCell_subset_iff _ _).mpr
      (hη'_img ▸ Finset.image_subset_image (Finset.mem_filter.mp hs).2)⟩)
    (fun _ _ _ _ heq ↦ cell_ext_img (by
      simpa using congrArg (fun c : (familyY (q + 1) k).RealizationCell q ↦
        c.1.1.image Subtype.val) heq))
    (fun s₀ hs₀ ↦ by
      have hsub' : s₀.1.1.image Subtype.val ⊆ η'.1.1.image Subtype.val :=
        hη'_img ▸ Finset.image_subset_image (Finset.mem_filter.mp hs₀).2
      have hmemP' : s₀.1.1.image Subtype.val ∈ familyYPre (q + 1) (k + 1) :=
        (familyYPre (q + 1) (k + 1)).isRelLowerSet_faces (mem_familyY_iff.mp η'.1.2) |>.2
          hsub' (Finset.card_pos.mp ((cell_img_card s₀).symm ▸ Nat.succ_pos q))
      exact ⟨liftYCell (s₀.1.1.image Subtype.val) hmemP' (cell_img_card s₀),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (liftYCell_subset_iff _ _).mpr hsub'⟩,
        cell_ext_img (by simp)⟩)
    (fun s hs ↦ pushforwardCochain_apply_of_mem ϕ ⟨fun h ↦ hη_outer
      (hη'_img ▸ Finset.image_subset_image (Finset.mem_filter.mp hs).2 h),
      hs_memP s (Finset.mem_filter.mp hs).2⟩)

private theorem pushforwardCochain_coboundary_new {q k : ℕ} (hm : 1 ≤ q + 1)
    (ϕ : SimplicialCochain (familyY (q + 1) k) (ZMod 2) q)
    (hϕ_avoid : ∀ s ∈ Function.support ϕ, centralVertex (q + 1) ∉ s.1.1.image Subtype.val)
    (p : Finset ℕ × ℕ) (hp : p ∈ innerSubdivisionPairs (q + 1) (familyYPre (q + 1) k))
    (v : ℕ) (hv : v ∈ p.1) (τ : (familyY (q + 1) (k + 1)).RealizationCell (q + 1))
    (hτ_img : τ.1.1.image Subtype.val = insert p.2 (p.1.erase v)) :
    coboundaryMap (familyY (q + 1) (k + 1)) (ZMod 2) q (pushforwardCochain ϕ) τ =
      if v = centralVertex (q + 1) then
        let hpI := (mem_innerFacetsFinset_iff (familyYPre_finite hm)).mp
          (mem_innerSubdivisionPairs_iff hp).1
        coboundaryMap (familyY (q + 1) k) (ZMod 2) q ϕ (liftYCell p.1 hpI.1 hpI.2.1)
      else 0 := by
  classical
  have hfin := familyYPre_finite (m := q + 1) (k := k) hm
  have _ := (isSimplicialMComplex_familyY (m := q + 1) (k := k) hm).finite_face
  have _ := (isSimplicialMComplex_familyY (m := q + 1) (k := k + 1) hm).finite_face
  let _ := Fintype.ofFinite ((familyY (q + 1) k).RealizationCell q)
  let _ := Fintype.ofFinite ((familyY (q + 1) (k + 1)).RealizationCell q)
  obtain ⟨hpP, hpc, hcent⟩ :=
    (mem_innerFacetsFinset_iff hfin).mp (mem_innerSubdivisionPairs_iff hp).1
  obtain ⟨-, idx, hidx⟩ := mem_innerSubdivisionPairs_iff hp
  have hpush_sub : ∀ {s : (familyY (q + 1) (k + 1)).RealizationCell q},
      s.1.1 ⊆ τ.1.1 → pushforwardCochain ϕ s ≠ 0 →
        centralVertex (q + 1) ∉ s.1.1.image Subtype.val ∧
          s.1.1.image Subtype.val ⊆ p.1.erase v := fun {s} hsub hne ↦ by
    have hm' : centralVertex (q + 1) ∉ s.1.1.image Subtype.val ∧
        s.1.1.image Subtype.val ∈ familyYPre (q + 1) k := by
      by_contra hnot; exact hne (pushforwardCochain_apply_of_notMem ϕ hnot)
    refine ⟨hm'.1, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp (hτ_img ▸ Finset.image_subset_image hsub hx) with rfl | h
    · exact ((hidx ▸ freshVertex_notMem_of_mem hfin idx hm'.2) hx).elim
    · exact h
  by_cases hv_cent : v = centralVertex (q + 1)
  · subst hv_cent
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, coboundaryMap_zmod2_eq_sum_filter,
      coboundaryMap_zmod2_eq_sum_filter]
    have her_card : (p.1.erase (centralVertex (q + 1))).card = q + 1 := by
      rw [Finset.card_erase_of_mem hcent, hpc, Nat.add_sub_cancel]
    have her_pos : (p.1.erase (centralVertex (q + 1))).Nonempty :=
      Finset.card_pos.mp (by rw [her_card]; exact Nat.succ_pos q)
    have her_memP := (familyYPre (q + 1) k).isRelLowerSet_faces hpP |>.2
      (Finset.erase_subset _ _) her_pos
    have her_memP' := (familyYPre (q + 1) (k + 1)).isRelLowerSet_faces (mem_familyY_iff.mp τ.1.2)
      |>.2 (hτ_img ▸ Finset.subset_insert p.2 _) her_pos
    let sK := liftYCell (p.1.erase (centralVertex (q + 1))) her_memP her_card
    let sK' := liftYCell (p.1.erase (centralVertex (q + 1))) her_memP' her_card
    rw [Finset.sum_eq_single sK'
        (fun s hs hne ↦ by
          by_contra h0; apply hne
          have hsub := (hpush_sub (Finset.mem_filter.mp hs).2 h0).2
          exact cell_ext_img ((Finset.eq_of_subset_of_card_le hsub
            (by rw [cell_img_card s, her_card])).trans (liftYCell_image_val _ _ _).symm))
        (fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (liftYCell_subset_iff _ _).mpr
          (hτ_img ▸ Finset.subset_insert p.2 _)⟩)).elim),
      Finset.sum_eq_single sK
        (fun s hs hne ↦ by
          by_contra h0; apply hne
          have hsub_p : s.1.1.image Subtype.val ⊆ p.1 := by
            rw [← liftYCell_image_val p.1 hpP hpc]
            exact Finset.image_subset_image (Finset.mem_filter.mp hs).2
          exact cell_ext_img ((Finset.eq_of_subset_of_card_le (Finset.subset_erase.mpr
            ⟨hsub_p, hϕ_avoid s (Function.mem_support.mpr h0)⟩)
            (by rw [cell_img_card s, her_card])).trans (liftYCell_image_val _ _ _).symm))
        (fun h ↦ (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (liftYCell_subset_iff _ _).mpr
          (by simpa using Finset.erase_subset _ _)⟩)).elim)]
    have hnot_c : centralVertex (q + 1) ∉ sK'.1.1.image Subtype.val := by simp [sK']
    have hmem_k : sK'.1.1.image Subtype.val ∈ familyYPre (q + 1) k := by
      rw [liftYCell_image_val]; exact her_memP
    rw [pushforwardCochain_apply_of_mem ϕ ⟨hnot_c, hmem_k⟩]
    exact congrArg ϕ (cell_ext_img (by simp [sK, sK']))
  · rw [ite_eq_right_iff.mpr fun h ↦ (hv_cent h).elim, coboundaryMap_zmod2_eq_sum_filter]
    refine Finset.sum_eq_zero fun s hs ↦ by_contra fun hne ↦ ?_
    obtain ⟨hc, hsub⟩ := hpush_sub (Finset.mem_filter.mp hs).2 hne
    have hcard_er : ((p.1.erase v).erase (centralVertex (q + 1))).card = q := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hv_cent, hcent⟩),
        Finset.card_erase_of_mem hv, hpc]; omega
    have hle := Finset.card_le_card (Finset.subset_erase.mpr ⟨hsub, hc⟩)
    rw [cell_img_card s, hcard_er] at hle; exact Nat.not_succ_le_self q hle

private theorem pair_eq_of_fresh_mem_insert {m k : ℕ} (hm : 1 ≤ m) {p p' : Finset ℕ × ℕ}
    (hp : p ∈ innerSubdivisionPairs m (familyYPre m k))
    (hp' : p' ∈ innerSubdivisionPairs m (familyYPre m k))
    {v' : ℕ} (hmem : p.2 ∈ insert p'.2 (p'.1.erase v')) : p' = p := by
  have hfin := familyYPre_finite (m := m) (k := k) hm
  obtain ⟨-, idx, hidx⟩ := mem_innerSubdivisionPairs_iff hp
  have hpP' := ((mem_innerFacetsFinset_iff hfin).mp (mem_innerSubdivisionPairs_iff hp').1).1
  exact (Finset.mem_insert.mp hmem).elim (fun h ↦ innerSubdivisionPairs_fst_eq_snd hp' hp h.symm)
    fun h ↦ ((hidx ▸ freshVertex_notMem_of_mem hfin idx hpP') (Finset.erase_subset _ _ h)).elim

private theorem exists_coboundary_eq_single_avoiding_step {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k)
    (ih : ∀ σ : (familyY (q + 1) k).RealizationCell (q + 1),
      ∃ ϕ : SimplicialCochain (familyY (q + 1) k) (ZMod 2) q,
        coboundaryMap (familyY (q + 1) k) (ZMod 2) q ϕ = Pi.single σ 1 ∧
          cochainHammingNorm ϕ ≤ k ∧
          ∀ s ∈ Function.support ϕ, centralVertex (q + 1) ∉ s.1.1.image Subtype.val) :
    ∀ σ : (familyY (q + 1) (k + 1)).RealizationCell (q + 1),
      ∃ ϕ : SimplicialCochain (familyY (q + 1) (k + 1)) (ZMod 2) q,
        coboundaryMap (familyY (q + 1) (k + 1)) (ZMod 2) q ϕ = Pi.single σ 1 ∧
          cochainHammingNorm ϕ ≤ k + 1 ∧
          ∀ s ∈ Function.support ϕ, centralVertex (q + 1) ∉ s.1.1.image Subtype.val := by
  classical
  have hm1 : 1 ≤ q + 1 := by omega
  have hfin := familyYPre_finite (m := q + 1) (k := k) hm1
  intro σ
  rcases (facet_of_familyY_succ_iff hm1 hk _).mp
      ⟨mem_familyY_iff.mp σ.1.2, cell_img_card σ⟩ with
    ⟨hσP, hσc, hnot_cent⟩ | ⟨p, hp, v, hv, heq_τ⟩
  · let σ_old := liftYCell (σ.1.1.image Subtype.val) hσP hσc
    obtain ⟨ϕ, hδϕ, hnorm, havoid⟩ := ih σ_old
    have hprops := pushforwardCochain_props hm1 ϕ
    refine ⟨pushforwardCochain ϕ, ?_, hprops.1.trans (hnorm.trans (Nat.le_succ k)), hprops.2⟩
    ext η
    rcases (facet_of_familyY_succ_iff hm1 hk _).mp
        ⟨mem_familyY_iff.mp η.1.2, cell_img_card η⟩ with
      ⟨hηP, hηc, hη_outer⟩ | ⟨p', hp', v', hv', heq_η⟩
    · let η_old := liftYCell (η.1.1.image Subtype.val) hηP hηc
      rw [pushforwardCochain_coboundary_old hm1 ϕ η_old (by simpa [η_old] using hη_outer)
        η (by simp [η_old]), hδϕ]
      by_cases hησ : η = σ
      · subst hησ; simp [cell_ext_img (by simp [η_old, σ_old] :
          η_old.1.1.image Subtype.val = σ_old.1.1.image Subtype.val)]
      · have hne : η_old ≠ σ_old := fun h ↦ hησ (cell_ext_img (by
          simpa [η_old, σ_old] using congrArg (fun x :
            (familyY (q + 1) k).RealizationCell (q + 1) ↦ x.1.1.image Subtype.val) h))
        simp [hησ, hne]
    · rw [pushforwardCochain_coboundary_new hm1 ϕ havoid p' hp' v' hv' η heq_η]
      have hη_ne_σ : η ≠ σ := fun heq ↦ by
        obtain ⟨-, idx', hidx'⟩ := mem_innerSubdivisionPairs_iff hp'
        exact freshVertex_notMem_of_mem hfin idx' hσP
          (hidx' ▸ (heq ▸ heq_η ▸ Finset.mem_insert_self _ _))
      rw [Pi.single_eq_of_ne hη_ne_σ]
      split_ifs
      · rw [hδϕ]
        have hpI' := (mem_innerFacetsFinset_iff hfin).mp (mem_innerSubdivisionPairs_iff hp').1
        have hp_ne_σ : liftYCell p'.1 hpI'.1 hpI'.2.1 ≠ σ_old := fun h ↦ hnot_cent (by
          have himg := congrArg (fun x : (familyY (q + 1) k).RealizationCell (q + 1) ↦
            x.1.1.image Subtype.val) h
          simp only [σ_old, liftYCell_image_val] at himg
          rw [← himg]; exact hpI'.2.2)
        rw [Pi.single_eq_of_ne hp_ne_σ]
      · rfl
  · obtain ⟨hpP, hpc, hcent⟩ :=
      (mem_innerFacetsFinset_iff hfin).mp (mem_innerSubdivisionPairs_iff hp).1
    obtain ⟨-, idx, hidx⟩ := mem_innerSubdivisionPairs_iff hp
    have hp2_not : p.2 ∉ p.1 := hidx ▸ freshVertex_notMem_of_mem hfin idx hpP
    have hp2_ne : p.2 ≠ centralVertex (q + 1) := hidx ▸ freshVertex_ne_centralVertex hm1 hk idx
    let pCell := liftYCell p.1 hpP hpc
    obtain ⟨ϕ, hδϕ, hnorm, havoid⟩ := ih pCell
    let ϕ_push := pushforwardCochain ϕ
    have hϕ_props := pushforwardCochain_props hm1 ϕ
    have hδpush : ∀ η : (familyY (q + 1) (k + 1)).RealizationCell (q + 1),
        coboundaryMap (familyY (q + 1) (k + 1)) (ZMod 2) q ϕ_push η =
          if η.1.1.image Subtype.val = insert p.2 (p.1.erase (centralVertex (q + 1))) then 1
          else 0 := fun η ↦ by
      rcases (facet_of_familyY_succ_iff hm1 hk _).mp
          ⟨mem_familyY_iff.mp η.1.2, cell_img_card η⟩ with
        ⟨hηP, hηc, hη_outer⟩ | ⟨p', hp', v', hv', heq_η⟩
      · let η_old := liftYCell (η.1.1.image Subtype.val) hηP hηc
        rw [pushforwardCochain_coboundary_old hm1 ϕ η_old (by simpa [η_old] using hη_outer)
          η (by simp [η_old]), hδϕ]
        have hne_old : η_old ≠ pCell := fun h ↦ hη_outer (by
          have himg := congrArg (fun x : (familyY (q + 1) k).RealizationCell (q + 1) ↦
            x.1.1.image Subtype.val) h
          simp only [η_old, pCell, liftYCell_image_val] at himg; rw [himg]; exact hcent)
        have hne_ins : η.1.1.image Subtype.val ≠
            insert p.2 (p.1.erase (centralVertex (q + 1))) := fun h ↦
          freshVertex_notMem_of_mem hfin idx hηP (hidx ▸ (h ▸ Finset.mem_insert_self _ _))
        rw [Pi.single_eq_of_ne hne_old, ite_eq_right_iff.mpr fun h ↦ (hne_ins h).elim]
      · rw [pushforwardCochain_coboundary_new hm1 ϕ havoid p' hp' v' hv' η heq_η]
        by_cases himg : η.1.1.image Subtype.val = insert p.2 (p.1.erase (centralVertex (q + 1)))
        · obtain rfl := pair_eq_of_fresh_mem_insert hm1 hp hp'
            (heq_η ▸ himg ▸ Finset.mem_insert_self _ _)
          have hv'c : v' = centralVertex (q + 1) := by
            by_contra hne
            rcases Finset.mem_insert.mp (heq_η ▸ himg ▸ Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hne, hv'⟩)) with h | h
            · exact hp2_not (h ▸ hv')
            · exact (Finset.mem_erase.mp h).1 rfl
          simp only [hv'c, himg, ↓reduceIte, hδϕ]
          have hcell_eq : ∀ hp1 hpc1, liftYCell p'.1 hp1 hpc1 = pCell := fun _ _ ↦
            cell_ext_img (by simp [pCell])
          rw [hcell_eq _ _, Pi.single_eq_same]
        · simp only [himg, ↓reduceIte]
          split_ifs with hv'c
          · rw [hδϕ]
            have hpI' :=
              (mem_innerFacetsFinset_iff hfin).mp (mem_innerSubdivisionPairs_iff hp').1
            have hpCell_ne : liftYCell p'.1 hpI'.1 hpI'.2.1 ≠ pCell := fun h ↦ himg <| by
              have := innerSubdivisionPairs_eq_of_fst hp' hp (by
                simpa only [pCell, liftYCell_image_val] using congrArg (fun x :
                  (familyY (q + 1) k).RealizationCell (q + 1) ↦ x.1.1.image Subtype.val) h)
              rw [heq_η, this, hv'c]
            rw [Pi.single_eq_of_ne hpCell_ne]
          · rfl
    by_cases hv_cent : v = centralVertex (q + 1)
    · refine ⟨ϕ_push, ?_, hϕ_props.1.trans (hnorm.trans (Nat.le_succ k)), hϕ_props.2⟩
      ext η; rw [hδpush η]
      by_cases hησ : η = σ
      · subst hησ; simp only [heq_τ, hv_cent, ↓reduceIte, Pi.single_eq_same]
      · have hne : η.1.1.image Subtype.val ≠
            insert p.2 (p.1.erase (centralVertex (q + 1))) := fun h ↦
          hησ (cell_ext_img (h.trans (heq_τ.trans (by rw [hv_cent])).symm))
        simp only [hne, ↓reduceIte, Pi.single_eq_of_ne hησ]
    · let t_img : Finset ℕ := insert p.2 ((p.1.erase (centralVertex (q + 1))).erase v)
      have ht_sub_σ : t_img ⊆ insert p.2 (p.1.erase v) :=
        Finset.insert_subset_insert p.2 (Finset.erase_subset_erase v (Finset.erase_subset _ _))
      have ht_memP' : t_img ∈ familyYPre (q + 1) (k + 1) :=
        (familyYPre (q + 1) (k + 1)).isRelLowerSet_faces
          (heq_τ ▸ mem_familyY_iff.mp σ.1.2) |>.2 ht_sub_σ ⟨p.2, Finset.mem_insert_self _ _⟩
      have hp2_not_er : p.2 ∉ (p.1.erase (centralVertex (q + 1))).erase v := fun h ↦
        hp2_not (Finset.erase_subset _ _ (Finset.erase_subset _ _ h))
      have ht_card : t_img.card = q + 1 := by
        rw [Finset.card_insert_of_notMem hp2_not_er,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv_cent, hv⟩),
          Finset.card_erase_of_mem hcent, hpc]; omega
      let t_cell := liftYCell t_img ht_memP' ht_card
      have ht_star : ∀ η : (familyY (q + 1) (k + 1)).RealizationCell (q + 1),
          t_cell.1.1 ⊆ η.1.1 ↔
            η = σ ∨ η.1.1.image Subtype.val =
              insert p.2 (p.1.erase (centralVertex (q + 1))) := fun η ↦ by
        rw [liftYCell_subset_iff ht_memP' ht_card]
        refine ⟨fun hsub ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ heq_τ ▸ ht_sub_σ)
          (fun h ↦ h ▸ Finset.insert_subset_insert p.2 (Finset.erase_subset _ _))⟩
        rcases (facet_of_familyY_succ_iff hm1 hk _).mp
            ⟨mem_familyY_iff.mp η.1.2, cell_img_card η⟩ with
          ⟨hηP, _, _⟩ | ⟨p', hp', v', hv', heq_η⟩
        · exact (freshVertex_notMem_of_mem hfin idx hηP
            (hidx ▸ hsub (Finset.mem_insert_self _ _))).elim
        · obtain rfl := pair_eq_of_fresh_mem_insert hm1 hp hp'
            (heq_η ▸ hsub (Finset.mem_insert_self _ _))
          have hv'_cases : v' = v ∨ v' = centralVertex (q + 1) := by
            by_contra hnot; push Not at hnot
            rcases Finset.mem_insert.mp (heq_η ▸ hsub (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_erase.mpr ⟨hnot.2, hv'⟩⟩))) with
              h | h
            · exact hp2_not (h ▸ hv')
            · exact (Finset.mem_erase.mp h).1 rfl
          exact hv'_cases.elim (fun h ↦ Or.inl (cell_ext_img (heq_η.trans (h ▸ heq_τ.symm))))
            fun h ↦ Or.inr (heq_η.trans (by rw [h]))
      refine ⟨ϕ_push + Pi.single t_cell (1 : ZMod 2), ?_, ?_, fun s hs ↦ ?_⟩
      · ext η
        rw [map_add, Pi.add_apply, hδpush η]
        have hσ_ne_outer : σ.1.1.image Subtype.val ≠
            insert p.2 (p.1.erase (centralVertex (q + 1))) := fun heq ↦ by
          rcases Finset.mem_insert.mp (heq_τ ▸ (heq ▸ Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hv_cent, hv⟩))) with h | h
          · exact hp2_not (h ▸ hv)
          · exact (Finset.mem_erase.mp h).1 rfl
        by_cases hησ : η = σ
        · subst hησ
          have hsub : t_cell.1.1 ⊆ η.1.1 := (ht_star η).mpr (Or.inl rfl)
          rw [coboundary_single_apply_of_subset t_cell hsub,
            ite_eq_right_iff.mpr fun h ↦ (hσ_ne_outer h).elim, Pi.single_eq_same]
          decide
        · by_cases himg : η.1.1.image Subtype.val =
              insert p.2 (p.1.erase (centralVertex (q + 1)))
          · have hsub : t_cell.1.1 ⊆ η.1.1 := (ht_star η).mpr (Or.inr himg)
            rw [coboundary_single_apply_of_subset t_cell hsub,
              ite_eq_left_iff.mpr fun h ↦ (h himg).elim, Pi.single_eq_of_ne hησ]
            decide
          · have hnsub : ¬ t_cell.1.1 ⊆ η.1.1 := fun hsub ↦
              ((ht_star η).mp hsub).elim hησ himg
            rw [coboundary_single_apply_of_not_subset t_cell hnsub,
              ite_eq_right_iff.mpr fun h ↦ (himg h).elim, Pi.single_eq_of_ne hησ]
            decide
      · have _ := (isSimplicialMComplex_familyY (m := q + 1) (k := k + 1) hm1).finite_face
        have hnorm_single : cochainHammingNorm (Pi.single t_cell (1 : ZMod 2) :
            SimplicialCochain (familyY (q + 1) (k + 1)) (ZMod 2) q) = 1 := by
          have hsupp : Function.support (Pi.single t_cell (1 : ZMod 2) :
              SimplicialCochain (familyY (q + 1) (k + 1)) (ZMod 2) q) = {t_cell} := by
            ext s; simp
          rw [cochainHammingNorm_def, hsupp, Set.ncard_singleton]
        refine (cochainHammingNorm_add_le ϕ_push (Pi.single t_cell (1 : ZMod 2))).trans ?_
        rw [hnorm_single]
        exact Nat.add_le_add_right (hϕ_props.1.trans hnorm) 1
      · by_cases hst : s = t_cell
        · subst hst; rw [liftYCell_image_val]; intro hmem
          exact (Finset.mem_insert.mp hmem).elim (fun h ↦ hp2_ne h.symm)
            fun h ↦ (Finset.mem_erase.mp (Finset.erase_subset _ _ h)).1 rfl
        · have hs_push : ϕ_push s ≠ 0 := fun h0 ↦
            Function.mem_support.mp hs (by
              change ϕ_push s + (Pi.single t_cell (1 : ZMod 2) :
                SimplicialCochain (familyY (q + 1) (k + 1)) (ZMod 2) q) s = 0
              rw [h0, zero_add, Pi.single_eq_of_ne hst])
          exact hϕ_props.2 s (Function.mem_support.mpr hs_push)

private theorem exists_coboundary_eq_single_avoiding_one {q : ℕ} (hm1 : 1 ≤ q + 1)
    (σ : (familyY (q + 1) 1).RealizationCell (q + 1)) :
    ∃ ϕ : SimplicialCochain (familyY (q + 1) 1) (ZMod 2) q,
      coboundaryMap (familyY (q + 1) 1) (ZMod 2) q ϕ = Pi.single σ 1 ∧
        cochainHammingNorm ϕ ≤ 1 ∧
        ∀ s ∈ Function.support ϕ, centralVertex (q + 1) ∉ s.1.1.image Subtype.val := by
  classical
  obtain ⟨i, hi, heq⟩ := (facet_familyY_one_iff (m := q + 1) _).mp
    ⟨mem_familyY_iff.mp σ.1.2, cell_img_card σ⟩
  let r_img := (Finset.range (q + 2)).erase i
  have hr_br := (familyYPre_isBoundaryRidge_iff hm1 (le_refl 1) r_img).mpr ⟨i, hi, rfl⟩
  obtain ⟨hrP, hrc⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp
    (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hr_br).1
  let s₀ : (familyY (q + 1) 1).RealizationCell q := liftYCell r_img hrP hrc
  have hs₀_sub : s₀.1.1 ⊆ σ.1.1 :=
    (liftYCell_subset_iff hrP hrc).mpr (heq ▸ Finset.subset_insert _ _)
  obtain ⟨η, hη⟩ := (exists_simplexStar_eq_singleton_iff_isBoundaryFace s₀).mpr
    ((isBoundaryFace_familyY_iff hm1 (le_refl 1) s₀.1.1).mpr
      ⟨i, hi, liftYCell_image_val r_img hrP hrc⟩)
  have hη_eq : η = σ :=
    (Set.mem_singleton_iff.mp (hη ▸ mem_simplexStar_iff.mpr hs₀_sub)).symm
  have hs₀_sub_iff : ∀ τ : (familyY (q + 1) 1).RealizationCell (q + 1),
      s₀.1.1 ⊆ τ.1.1 ↔ τ = σ := fun τ ↦
    ⟨fun h ↦ Set.mem_singleton_iff.mp ((hη_eq ▸ hη) ▸ mem_simplexStar_iff.mpr h),
      fun h ↦ h ▸ hs₀_sub⟩
  refine ⟨Pi.single s₀ 1, ?_, ?_, fun s hs hcent ↦ ?_⟩
  · ext τ
    by_cases hτ : τ = σ
    · subst hτ
      rw [coboundary_single_apply_of_subset s₀ hs₀_sub, Pi.single_eq_same]
    · rw [coboundary_single_apply_of_not_subset s₀ (mt (hs₀_sub_iff τ).mp hτ),
        Pi.single_eq_of_ne hτ]
  · have hsupp : Function.support (Pi.single s₀ (1 : ZMod 2) :
        SimplicialCochain (familyY (q + 1) 1) (ZMod 2) q) = {s₀} := by ext s; simp
    change cochainHammingNorm (Pi.single s₀ (1 : ZMod 2) :
      SimplicialCochain (familyY (q + 1) 1) (ZMod 2) q) ≤ 1
    rw [cochainHammingNorm_def, hsupp, Set.ncard_singleton]
  · have hseq : s = s₀ := by by_contra hne; exact hs (by simp [hne])
    subst hseq; rw [liftYCell_image_val] at hcent
    have := Finset.mem_range.mp (Finset.erase_subset i _ hcent)
    rw [centralVertex_def] at this; omega

private theorem exists_coboundary_eq_single_avoiding_succ {q k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) :
    ∀ σ : (familyY (q + 1) k).RealizationCell (q + 1),
      ∃ ϕ : SimplicialCochain (familyY (q + 1) k) (ZMod 2) q,
        coboundaryMap (familyY (q + 1) k) (ZMod 2) q ϕ = Pi.single σ 1 ∧
          cochainHammingNorm ϕ ≤ k ∧
          ∀ s ∈ Function.support ϕ, centralVertex (q + 1) ∉ s.1.1.image Subtype.val := by
  have hm1 : 1 ≤ q + 1 := by omega
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero => exact exists_coboundary_eq_single_avoiding_one hm1
    | succ k'' =>
      exact exists_coboundary_eq_single_avoiding_step hq (Nat.succ_pos k'')
        (ih (Nat.succ_pos k''))

/-- **Lemma 2.16 inductive invariant** (`arXiv:1209.5091`, lines 546–552): for all $2 \le m$,
$k \ge 1$, and every $m$-cell $\sigma$ of $Y_k$, there exists an $(m - 1)$-cochain
$\phi \in C^{m - 1}(Y_k; \mathbb{Z}_2)$ such that $\delta^{m - 1} \phi = \mathbf{1}_{\{\sigma\}}$,
$\lVert\phi\rVert \le k$, and no $(m - 1)$-cell in the support of $\phi$ contains
`centralVertex m`. -/
theorem exists_coboundary_eq_single_avoiding_centralVertex {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k)
    (σ : (familyY m k).RealizationCell m) :
    ∃ ϕ : SimplicialCochain (familyY m k) (ZMod 2) (m - 1),
      (∀ τ : (familyY m k).RealizationCell ((m - 1) + 1),
        coboundaryMap (familyY m k) (ZMod 2) (m - 1) ϕ τ =
          if τ.1.1 = σ.1.1 then 1 else 0) ∧
        cochainHammingNorm ϕ ≤ k ∧
        ∀ s ∈ Function.support ϕ, centralVertex m ∉ s.1.1.image Subtype.val := by
  cases m with
  | zero => omega
  | succ q =>
    obtain ⟨ϕ, hδ, hnorm, havoid⟩ := exists_coboundary_eq_single_avoiding_succ (by omega) hk σ
    refine ⟨ϕ, fun τ ↦ ?_, hnorm, havoid⟩
    change coboundaryMap (familyY (q + 1) k) (ZMod 2) q ϕ τ = _
    rw [hδ, Pi.single_apply]
    by_cases hτ : τ.1.1 = σ.1.1
    · rw [ite_eq_left (RealizationCell.ext hτ), ite_eq_left hτ]
    · rw [ite_eq_right (fun h ↦ hτ
          (congrArg (fun x : (familyY (q + 1) k).RealizationCell (q + 1) ↦ x.1.1) h)),
        ite_eq_right hτ]

/-- Radius bound (`arXiv:1209.5091`, lines 546–552): for all $2 \le m$ and $k \ge 1$,
$\mathrm{rad}(Y_k) \le k$. -/
theorem simplicialRadius_familyY_le {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    simplicialRadius (familyY m k) m ≤ k := by
  cases m with
  | zero => omega
  | succ q =>
    have hm1 : 1 ≤ q + 1 := by omega
    have hM := isSimplicialMComplex_familyY (m := q + 1) (k := k) hm1
    have hHm : Subsingleton ((familyY (q + 1) k).SimplicialHomology (ZMod 2) (q + 1)) :=
      (isSimplicialBall_familyY (m := q + 1) (k := k) hm1).subsingleton_simplicialHomology
        (ZMod 2) q
    obtain ⟨σ, ϕ, hϕ, hrad_eq⟩ :=
      exists_isDepthAttainingCochain_cochainHammingNorm_eq_simplicialRadius_succ hM hHm
    obtain ⟨ψ, hδψ, hnormψ, -⟩ :=
      exists_coboundary_eq_single_avoiding_succ (by omega : 1 ≤ q) hk σ
    rw [← hrad_eq, (isDepthAttainingCochain_succ_iff.mp hϕ).2]
    exact (simplexDepth_le_of_coboundaryMap_eq (by convert hδψ)).trans hnormψ

/-- **Lemma 2.16** (`arXiv:1209.5091`, lines 543–552): for all $m > 1$ (`2 ≤ m`) and $k \ge 1$,
$$
  h^{m - 1}(Y_k) \ge \frac{1}{k}.
$$
-/
theorem coboundaryCheeger_familyY_ge {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (1 : ℝ) / (k : ℝ) ≤ coboundaryCheeger (familyY m k) (m - 1) := by
  have hm1 : 1 ≤ m := by omega
  have hM := isSimplicialMComplex_familyY (m := m) (k := k) hm1
  have hball := isSimplicialBall_familyY (m := m) (k := k) hm1
  have hHm : Subsingleton ((familyY m k).SimplicialHomology (ZMod 2) m) := by
    cases m with | zero => omega | succ q => exact hball.subsingleton_simplicialHomology (ZMod 2) q
  have hHco : Subsingleton (SimplicialCohomology (familyY m k) (ZMod 2) (m - 1)) := by
    cases m with
    | zero => omega
    | succ q =>
      cases q with | zero => omega | succ r => exact hball.subsingleton_simplicialCohomology _ r
  rw [coboundaryCheeger_pred_eq_one_div_simplicialRadius hM hHco hHm]
  exact div_le_div_of_nonneg_left zero_le_one
    (Nat.cast_pos.mpr (simplicialRadius_pos_of_isSimplicialMComplex hM hHm))
    (Nat.cast_le.mpr (simplicialRadius_familyY_le hm hk))

private theorem ncard_simplexStar_le_two {m k : ℕ} (hm : 1 ≤ m)
    (ρ : (familyY m k).RealizationCell (m - 1)) :
    (simplexStar (familyY m k) ρ).ncard ≤ 2 := by
  have hnb := isNonBranching_familyY (m := m) (k := k) hm
  cases m with
  | zero => omega
  | succ q =>
    have hr : (familyY (q + 1) k).toPreAbstractSimplicialComplex.IsRidge (q + 1) ρ.1.1 :=
      PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨ρ.1.2, ρ.2⟩
    have hinj : Function.Injective (fun τ : (familyY (q + 1) k).RealizationCell (q + 1) ↦
        τ.1.1) := fun _ _ h ↦ RealizationCell.ext h
    have himg : (fun τ : (familyY (q + 1) k).RealizationCell (q + 1) ↦ τ.1.1) ''
        simplexStar (familyY (q + 1) k) ρ =
        (familyY (q + 1) k).toPreAbstractSimplicialComplex.incidentFacets (q + 1) ρ.1.1 := by
      ext η; simp only [Set.mem_image, mem_simplexStar_iff,
        PreAbstractSimplicialComplex.mem_incidentFacets_iff,
        AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex]
      exact ⟨fun ⟨τ, hsub, hval⟩ ↦ hval ▸ ⟨τ.1.2, hsub, τ.2⟩,
        fun ⟨hηK, hsub, hcard⟩ ↦ ⟨⟨⟨η, hηK⟩, hcard⟩, hsub, rfl⟩⟩
    have henc : (simplexStar (familyY (q + 1) k) ρ).encard ≤ 2 := by
      rw [← hinj.encard_image, himg]; exact hnb hr
    have hfin_star : (simplexStar (familyY (q + 1) k) ρ).Finite := by
      have _ := (isSimplicialMComplex_familyY (m := q + 1) (k := k) hm).finite_face
      exact Set.toFinite _
    rw [← hfin_star.cast_ncard_eq] at henc; exact Nat.cast_le.mp henc

/-- Sharp boundary Cheeger upper bound on $Y_k$: for all $1 \le m$ and $k \ge 1$,
$$
  h_m(Y_k) \le \frac{1}{\sum_{j = 0}^{k - 1} m^j}.
$$
-/
theorem boundaryCheeger_familyY_le_sharp {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    boundaryCheeger (familyY m k) m ≤
      (1 : ℝ) / (∑ j ∈ Finset.range k, (m : ℝ) ^ j) := by
  classical
  cases m with
  | zero => omega
  | succ q =>
    have hM := isSimplicialMComplex_familyY (m := q + 1) (k := k) hm
    have _ := hM.finite_face
    let _ := Fintype.ofFinite ((familyY (q + 1) k).RealizationCell (q + 1))
    let _ := Fintype.ofFinite ((familyY (q + 1) k).RealizationCell q)
    let ϕ : TauCeti.OrderedSimplicialChain (familyY (q + 1) k) (ZMod 2) (q + 1) :=
      ∑ σ : (familyY (q + 1) k).RealizationCell (q + 1), Finsupp.single σ 1
    have hϕ_apply : ∀ σ, ϕ σ = 1 := fun σ ↦ by
      dsimp only [ϕ]
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single σ
        (fun _ _ hne ↦ Finsupp.single_eq_of_ne hne.symm)
        (fun h ↦ (h (Finset.mem_univ σ)).elim), Finsupp.single_eq_same]
    have hϕ_ne : ϕ ≠ 0 := by
      obtain ⟨σ₀⟩ := hM.2.1; intro h0
      exact one_ne_zero (hϕ_apply σ₀ ▸ show ϕ σ₀ = 0 from by rw [h0]; rfl)
    have hnorm_ϕ : chainHammingNorm ϕ = (q + 1 + 1) * ∑ j ∈ Finset.range k, (q + 1) ^ j := by
      rw [chainHammingNorm_def]
      have hsupp : ϕ.support = Finset.univ := by ext σ; simp [Finsupp.mem_support_iff, hϕ_apply σ]
      rw [hsupp, Finset.card_univ, ← Nat.card_eq_fintype_card]; exact facetCount_familyY_eq hm hk
    have hbdy_supp : (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q ϕ).support =
        Finset.univ.filter fun ρ : (familyY (q + 1) k).RealizationCell q ↦
          IsBoundaryFace (familyY (q + 1) k) (q + 1) ρ.1.1 := by
      ext ρ; simp only [Finsupp.mem_support_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      have hb_val : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q ϕ ρ =
          ((Finset.univ.filter fun σ : (familyY (q + 1) k).RealizationCell (q + 1) ↦
            ρ.1.1 ⊆ σ.1.1).card : ZMod 2) := by
        dsimp only [ϕ]
        rw [map_sum, Finsupp.finsetSum_apply,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun σ : (familyY (q + 1) k).RealizationCell (q + 1) ↦ ρ.1.1 ⊆ σ.1.1)]
        have h0 : ∑ σ ∈ Finset.univ.filter
              (fun σ : (familyY (q + 1) k).RealizationCell (q + 1) ↦ ¬ ρ.1.1 ⊆ σ.1.1),
            TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q (Finsupp.single σ 1) ρ = 0 :=
          Finset.sum_eq_zero fun σ hσ ↦ by
            rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
              TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset (ZMod 2)
                σ ρ (Finset.mem_filter.mp hσ).2]
        have h1 : ∀ σ ∈ Finset.univ.filter
              (fun σ : (familyY (q + 1) k).RealizationCell (q + 1) ↦ ρ.1.1 ⊆ σ.1.1),
            TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q (Finsupp.single σ 1) ρ = 1 := by
          intro σ hσ
          obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset ρ).mpr (Finset.mem_filter.mp hσ).2
          rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
            TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
          have hneg : (-1 : ZMod 2) = 1 := by decide
          simp [hneg]
        rw [h0, add_zero, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]
      have hcard_eq : (Finset.univ.filter fun σ : (familyY (q + 1) k).RealizationCell (q + 1) ↦
          ρ.1.1 ⊆ σ.1.1).card = (simplexStar (familyY (q + 1) k) ρ).ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext σ; simp [mem_simplexStar_iff]
      rw [hb_val, hcard_eq]
      have hle2 := ncard_simplexStar_le_two hm ρ
      interval_cases hco : (simplexStar (familyY (q + 1) k) ρ).ncard
      · have hemp := (Set.ncard_eq_zero (Set.toFinite _)).mp hco
        refine iff_of_false (by simp) fun hb ↦ ?_
        obtain ⟨η, hη⟩ := (exists_simplexStar_eq_singleton_iff_isBoundaryFace ρ).mpr hb
        rw [hη] at hemp; exact Set.singleton_ne_empty η hemp
      · obtain ⟨η, hη⟩ := (Set.ncard_eq_one (s := simplexStar (familyY (q + 1) k) ρ)).mp hco
        exact iff_of_true (by decide)
          ((exists_simplexStar_eq_singleton_iff_isBoundaryFace ρ).mp ⟨η, hη⟩)
      · have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
        refine iff_of_false (by rw [h2]; simp) fun hb ↦ ?_
        obtain ⟨η, hη⟩ := (exists_simplexStar_eq_singleton_iff_isBoundaryFace ρ).mpr hb
        rw [hη, Set.ncard_singleton] at hco; omega
    have hnorm_bdy :
        prevChainHammingNorm ((familyY (q + 1) k).orderedOutBoundary (ZMod 2) (q + 1) ϕ) =
          q + 1 + 1 := by
      have hprev :
          prevChainHammingNorm ((familyY (q + 1) k).orderedOutBoundary (ZMod 2) (q + 1) ϕ) =
            chainHammingNorm (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q ϕ) := by
        rw [AbstractSimplicialComplex.orderedOutBoundary_succ]
        exact prevChainHammingNorm_succ (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) q ϕ)
      rw [hprev, chainHammingNorm_def, hbdy_supp, ← Set.ncard_coe_finset]
      have hset : ((Finset.univ.filter fun ρ : (familyY (q + 1) k).RealizationCell q ↦
          IsBoundaryFace (familyY (q + 1) k) (q + 1) ρ.1.1 : Finset _) :
          Set ((familyY (q + 1) k).RealizationCell q)) =
          {ρ | IsBoundaryFace (familyY (q + 1) k) (q + 1) ρ.1.1} := by ext ρ; simp
      rw [hset]; simpa using ncard_isBoundaryFace_familyY_eq (m := q + 1) (k := k) hm hk
    have hbound := boundaryCheeger_top_le_div hM hϕ_ne
    rw [hnorm_bdy, hnorm_ϕ] at hbound
    refine hbound.trans_eq ?_
    push_cast
    have hm1_pos : (0 : ℝ) < (q : ℝ) + 1 + 1 := by positivity
    have hsum_pos : (0 : ℝ) < ∑ j ∈ Finset.range k, ((q : ℝ) + 1) ^ j := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact Finset.sum_pos (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (Nat.succ_pos r)⟩
    field_simp [hm1_pos.ne', hsum_pos.ne']

/-- **Lemma 2.17** (`arXiv:1209.5091`, lines 554–566): for all $1 \le m$ and $k \ge 1$ (in
particular for $1 < k$),
$$
  h_m(Y_k) \le \frac{1}{m^{k - 1}}.
$$
-/
theorem boundaryCheeger_familyY_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    boundaryCheeger (familyY m k) m ≤ (1 : ℝ) / ((m : ℝ) ^ (k - 1)) :=
  (boundaryCheeger_familyY_le_sharp hm hk).trans <| div_le_div_of_nonneg_left zero_le_one
    (pow_pos (Nat.cast_pos.mpr hm) _) (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (by omega)))

/-- **Proposition 2.10(2)** (`arXiv:1209.5091`, lines 429 and 567): for all $m \ge 2$ and $k \ge 1$
(in particular for $k > 1$),
$$
  \lambda^{m - 1}(Y_k) \le \frac{1}{m^{k - 1}}.
$$
-/
theorem upSpectralGap_familyY_le {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    let _ := (isSimplicialMComplex_familyY (m := m) (k := k) (by omega)).finite_face
    upSpectralGap (familyY m k) (m - 1) ≤ (1 : ℝ) / ((m : ℝ) ^ (k - 1)) := by
  intro hfin
  have hm1 : 1 ≤ m := by omega
  have hM := isSimplicialMComplex_familyY (m := m) (k := k) hm1
  have _ := hfin
  by_cases hup : upSpectralGap (familyY m k) (m - 1) = 0
  · rw [hup]; positivity
  · have hball := isSimplicialBall_familyY (m := m) (k := k) hm1
    have hdown_ne : downSpectralGap (familyY m k) m ≠ 0 := by
      rw [ne_eq, downSpectralGap_top_eq_zero_iff hM]
      exact not_nontrivial_iff_subsingleton.mpr (by
        cases m with | zero => omega | succ q => exact hball.subsingleton_simplicialHomology ℝ q)
    have heq : upSpectralGap (familyY m k) (m - 1) = downSpectralGap (familyY m k) m := by
      cases m with
      | zero => omega
      | succ q => exact upSpectralGap_eq_downSpectralGap_succ hup hdown_ne
    rw [heq]
    exact (downSpectralGap_top_le_boundaryCheeger_of_isOrientableMComplex hM hm1
      (isOrientableMComplex_familyY hm1)).trans (boundaryCheeger_familyY_le hm1 hk)

/-- For every fixed $m \ge 2$, $\lambda^{m - 1}(Y_k) \to 0$ as $k \to \infty$ while
$h^{m - 1}(Y_k) \ge 1 / k$. -/
theorem tendsto_upSpectralGap_familyY {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto
      (fun k : ℕ ↦
        let _ := (isSimplicialMComplex_familyY (m := m) (k := k) (by omega)).finite_face
        upSpectralGap (familyY m k) (m - 1))
      Filter.atTop (nhds 0) := by
  have hm_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ht0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((m : ℝ) ^ (k - 1)))
      Filter.atTop (nhds 0) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (by positivity))
      (inv_lt_one_of_one_lt₀ hm_gt)).comp (Filter.tendsto_sub_atTop_nat 1)).congr fun k ↦ by
        simp [one_div, inv_pow]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0 ?_ ?_
  · filter_upwards with k
    have _ := (isSimplicialMComplex_familyY (m := m) (k := k) (by omega)).finite_face
    exact upSpectralGap_nonneg (familyY m k) (m - 1)
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact upSpectralGap_familyY_le hm hk

/-- Maximum codimension-one coface degree bound on $Y_k$: every $(m - 1)$-cell of $Y_k$ has
`cofaceCount` at most $2$ (`1 ≤ m`, `1 ≤ k`). -/
theorem cofaceCount_familyY_le_two {m k : ℕ} (hm : 1 ≤ m)
    (s : (familyY m k).RealizationCell (m - 1)) :
    cofaceCount (familyY m k) s ≤ 2 := by
  cases m with
  | zero => omega
  | succ q => rw [← ncard_simplexStar_eq_cofaceCount]; exact ncard_simplexStar_le_two hm s

/-- **Section 1.2 / Proposition 2.10(2) lower-bound impossibility** (`arXiv:1209.5091`,
lines 128–131 and 429): for every $m \ge 2$ and every $C > 0$, $p_2 > 0$, there exists a
simplicial $m$-ball $K$ (`familyY m k` for sufficiently large $k$) with $\max_s d_s \le 2$ such that
$$
  \lambda^{m - 1}(K) < \frac{C (h^{m - 1}(K))^{p_2}}{2}.
$$
-/
theorem not_exists_cheeger_lower_bound_familyY {m : ℕ} (hm : 2 ≤ m) {C p₂ : ℝ}
    (hC : 0 < C) (hp₂ : 0 < p₂) :
    ∃ k : ℕ, 1 ≤ k ∧
      let _ := (isSimplicialMComplex_familyY (m := m) (k := k) (by omega)).finite_face
      IsSimplicialBall (familyY m k) m ∧
        (∀ s : (familyY m k).RealizationCell (m - 1), cofaceCount (familyY m k) s ≤ 2) ∧
        upSpectralGap (familyY m k) (m - 1) <
          C * (coboundaryCheeger (familyY m k) (m - 1)) ^ p₂ / 2 := by
  have hm_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge p₂
  have ht1 : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ N / (m : ℝ) ^ (k - 1))
      Filter.atTop (nhds 0) := by
    have hmul := (tendsto_pow_const_div_const_pow_of_one_lt N hm_gt).const_mul (m : ℝ)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_sub_one, pow_succ']; field_simp [hm_pos.ne']
  obtain ⟨k, hlt, hk⟩ := ((ht1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < C / 2))).and
    (Filter.eventually_ge_atTop 1)).exists
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkN : (0 : ℝ) < (k : ℝ) ^ N := pow_pos hk_pos _
  have hpow_le : (k : ℝ) ^ p₂ ≤ (k : ℝ) ^ N :=
    Real.rpow_natCast (k : ℝ) N ▸ Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk) hN
  have h1_lt : (1 : ℝ) / ((m : ℝ) ^ (k - 1)) < C * ((1 : ℝ) / (k : ℝ)) ^ p₂ / 2 := by
    have h_inv : ((1 : ℝ) / (k : ℝ)) ^ p₂ = ((k : ℝ) ^ p₂)⁻¹ := by
      rw [one_div, Real.inv_rpow hk_pos.le]
    rw [h_inv]
    have h_mul : (1 : ℝ) / ((m : ℝ) ^ (k - 1)) < C * ((k : ℝ) ^ N)⁻¹ / 2 := by
      calc (1 : ℝ) / (m : ℝ) ^ (k - 1) = (k : ℝ) ^ N / (m : ℝ) ^ (k - 1) * ((k : ℝ) ^ N)⁻¹ := by
            field_simp [hkN.ne']
        _ < (C / 2) * ((k : ℝ) ^ N)⁻¹ := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hkN)
        _ = C * ((k : ℝ) ^ N)⁻¹ / 2 := by ring
    have := inv_anti₀ (Real.rpow_pos_of_pos hk_pos p₂) hpow_le
    nlinarith [hC.le]
  refine ⟨k, hk, isSimplicialBall_familyY (by omega),
    fun s ↦ cofaceCount_familyY_le_two (by omega) s,
    (upSpectralGap_familyY_le hm hk).trans_lt (h1_lt.trans_le ?_)⟩
  have hpow := Real.rpow_le_rpow (by positivity) (coboundaryCheeger_familyY_ge hm hk) hp₂.le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (by positivity)

end Lemma216And217

end Papers.arxiv_1209_5091

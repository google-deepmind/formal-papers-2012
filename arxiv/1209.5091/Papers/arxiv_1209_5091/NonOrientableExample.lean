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
public import Papers.arxiv_1209_5091.BuserCheeger
import Mathlib.Algebra.Field.ZMod

/-!
# Non-Orientable Closed Pseudomanifold Example ($\mathbb{RP}^2_6$)

General non-orientable closed $m$-pseudomanifold sharpness theorem and concrete instantiation on
the six-vertex real projective plane `AbstractSimplicialComplex.rp2Six`, showing that the
orientability hypothesis in Theorem 2.7(1) cannot be removed and
establishing the $\mathbb{RP}^2$ cohomology torsion remark for `arXiv:1209.5091` (*A Cheeger-type
inequality on simplicial complexes* by John Steenbergen, Caroline Klivans, and Sayan Mukherjee).

## Main declarations

- **General non-orientable closed $m$-pseudomanifold theorem** (`Papers.arxiv_1209_5091`):
  `fundamentalZMod2Chain`, `nontrivial_simplicialHomology_zmod2_of_isClosedWeakPseudomanifold`,
  `boundaryCheeger_eq_zero_of_isClosedWeakPseudomanifold`,
  `not_canSimilarlyOrient_fundamentalZMod2Chain`,
  `subsingleton_simplicialHomology_real_of_not_isOrientablePseudomanifold`,
  `downSpectralGap_pos_of_not_isOrientablePseudomanifold`,
  `boundaryCheeger_lt_downSpectralGap_of_not_isOrientablePseudomanifold`.
- **Concrete $\mathbb{RP}^2_6$ instantiation and cohomology torsion** (`Papers.arxiv_1209_5091`):
  `isSimplicialMComplex_rp2Six`, `not_isOrientableMComplex_rp2Six`,
  `not_canSimilarlyOrient_rp2Six_fundamentalZMod2Chain`,
  `nontrivial_simplicialHomology_rp2Six_zmod2`,
  `subsingleton_simplicialHomology_rp2Six_real`, `boundaryCheeger_rp2Six_two`,
  `downSpectralGap_rp2Six_two_pos`, `boundaryCheeger_lt_downSpectralGap_rp2Six_two`,
  `nontrivial_simplicialCohomology_rp2Six_zmod2_two`,
  `subsingleton_simplicialCohomology_rp2Six_real_two`,
  `nontrivial_simplicialCohomology_rp2Six_zmod2_one`,
  `subsingleton_simplicialCohomology_rp2Six_real_one`, `coboundaryCheeger_rp2Six_one`,
  `upSpectralGap_rp2Six_one_pos`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.6, Example 2.8 (lines 335–343): fundamental
    $\mathbb{Z}_2$-cycle on a closed non-orientable triangulation of $\mathbb{RP}^2$, failure of
    similar orientability, $h_2 = 0 < \lambda_2$, and irreducibility of the orientability
    hypothesis in Theorem 2.7(1).
  - Section 2.6, Cohomology Torsion Remark (line 433): $H^1(\mathbb{RP}^2; \mathbb{Z}_2) \neq 0$,
    $H^2(\mathbb{RP}^2; \mathbb{Z}_2) \neq 0$, $H^1(\mathbb{RP}^2; \mathbb{R}) = 0$,
    $H^2(\mathbb{RP}^2; \mathbb{R}) = 0$, and $h^1(\mathbb{RP}^2) = 0 < \lambda^1(\mathbb{RP}^2)$.

## Formalization Notes

None.
-/

public section

noncomputable section

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. General finite non-orientable closed pseudomanifolds -/

section NonOrientablePseudomanifolds

variable {ι : Type u}

private theorem isSimplicialMComplex_of_isWeakPseudomanifold_nonempty_cell
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hK : K.IsWeakPseudomanifold m)
    (hfin : K.faces.Finite) [Nonempty (K.RealizationCell m)] :
    IsSimplicialMComplex K m :=
  ⟨hfin, ‹_›, AbstractSimplicialComplex.isEmpty_realizationCell_succ_of_isPure
    ((PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
      (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hK)).1)⟩

private theorem isSimplicialMComplex_of_isPseudomanifold
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hK : K.IsPseudomanifold m)
    (hfin : K.faces.Finite) [Nonempty (K.RealizationCell m)] :
    IsSimplicialMComplex K m :=
  isSimplicialMComplex_of_isWeakPseudomanifold_nonempty_cell hK.isWeakPseudomanifold hfin

private theorem card_incident_two_of_isClosedWeakPseudomanifold
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (hclosed : K.IsClosedWeakPseudomanifold m)
    [Fintype (K.RealizationCell m)] [DecidableEq ι]
    (ρ : K.RealizationCell (m - 1)) :
    ((Finset.univ : Finset (K.RealizationCell m)).filter fun σ ↦ ρ.1.1 ⊆ σ.1.1).card = 2 := by
  obtain ⟨hweak, hbdry⟩ := K.isClosedWeakPseudomanifold_iff.mp hclosed
  rw [← K.pseudomanifoldBoundary_toPreAbstractSimplicialComplex] at hbdry
  have hridge : K.toPreAbstractSimplicialComplex.IsRidge m ρ.1.1 :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨ρ.1.2, by have := ρ.2; omega⟩
  have hnot_bdry : ¬ K.toPreAbstractSimplicialComplex.IsBoundaryRidge m ρ.1.1 :=
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbdry ρ.1.1
  have hweak_pre : K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold m :=
    K.isWeakPseudomanifold_iff.mp hweak
  have hint : K.toPreAbstractSimplicialComplex.IsInteriorRidge m ρ.1.1 :=
    hweak_pre.isInteriorRidge_iff_not_isBoundaryRidge.mpr ⟨hridge, hnot_bdry⟩
  have henc := (PreAbstractSimplicialComplex.isInteriorRidge_iff.mp hint).2
  have hinj : Function.Injective (fun σ : K.RealizationCell m ↦ σ.1.1) :=
    fun _ _ h ↦ RealizationCell.ext h
  let S : Finset (K.RealizationCell m) := Finset.univ.filter fun σ ↦ ρ.1.1 ⊆ σ.1.1
  have himg : (S.image fun σ : K.RealizationCell m ↦ σ.1.1 : Set (Finset ι)) =
      K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1 := by
    ext s
    simp only [S, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
      Set.mem_ofPred_eq, PreAbstractSimplicialComplex.mem_incidentFacets_iff,
      mem_toPreAbstractSimplicialComplex]
    exact ⟨fun ⟨σ, hρσ, hs⟩ ↦ hs ▸ ⟨σ.1.2, hρσ, σ.2⟩,
      fun ⟨hsK, hρs, hcard⟩ ↦ ⟨⟨⟨s, hsK⟩, hcard⟩, hρs, rfl⟩⟩
  have hncard_S : (S : Set (K.RealizationCell m)).ncard =
      (K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1).ncard := by
    rw [← Set.ncard_image_of_injective _ hinj, ← Finset.coe_image, himg]
  have hfin_inc : (K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1).Finite := by
    have hsub : K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1 ⊆
        Set.range fun σ : K.RealizationCell m ↦ σ.1.1 := by
      rintro s hs
      obtain ⟨hsK, _, hcard⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hs
      exact ⟨⟨⟨s, hsK⟩, hcard⟩, rfl⟩
    exact (Set.finite_range _).subset hsub
  have hcast : ((K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1).ncard : ℕ∞) = 2 := by
    rw [hfin_inc.cast_ncard_eq, henc]
  have h2 : (K.toPreAbstractSimplicialComplex.incidentFacets m ρ.1.1).ncard = 2 := by
    exact_mod_cast hcast
  change S.card = 2
  rw [← Set.ncard_coe_finset, hncard_S, h2]

private theorem two_eq_zero_zmod2 : (2 : ZMod 2) = 0 := by decide

/-- The fundamental $\mathbb{Z}_2$ $m$-chain $\sum_{\sigma \in \mathcal{C}_m(K)} \sigma$ of a
finite complex, assigning coefficient $1 \in \mathbb{Z}_2$ to every $m$-cell. -/
def fundamentalZMod2Chain (K : AbstractSimplicialComplex ι) (m : ℕ)
    [Finite (K.RealizationCell m)] : TauCeti.OrderedSimplicialChain K (ZMod 2) m :=
  let _ := Fintype.ofFinite (K.RealizationCell m)
  ∑ σ : K.RealizationCell m, Finsupp.single σ (1 : ZMod 2)

/-- Definitional equation for `fundamentalZMod2Chain`. -/
theorem fundamentalZMod2Chain_def (K : AbstractSimplicialComplex ι) (m : ℕ)
    [Finite (K.RealizationCell m)] :
    fundamentalZMod2Chain K m =
      let _ := Fintype.ofFinite (K.RealizationCell m)
      ∑ σ : K.RealizationCell m, Finsupp.single σ (1 : ZMod 2) := by
  rfl

@[simp, grind =]
theorem fundamentalZMod2Chain_apply (K : AbstractSimplicialComplex ι) (m : ℕ)
    [Finite (K.RealizationCell m)] (σ : K.RealizationCell m) :
    fundamentalZMod2Chain K m σ = 1 := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell m)
  change (∑ τ : K.RealizationCell m, Finsupp.single τ (1 : ZMod 2)) σ = 1
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single σ
    (fun τ _ hne ↦ Finsupp.single_eq_of_ne hne.symm)
    (fun h ↦ (h (Finset.mem_univ σ)).elim), Finsupp.single_eq_same]

@[simp, grind =]
theorem support_fundamentalZMod2Chain (K : AbstractSimplicialComplex ι) (m : ℕ)
    [Finite (K.RealizationCell m)] :
    (fundamentalZMod2Chain K m).support =
      (let _ := Fintype.ofFinite (K.RealizationCell m); Finset.univ) := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell m)
  ext σ
  simp [fundamentalZMod2Chain_apply]

/-- Whenever $K$ has at least one $m$-cell, `fundamentalZMod2Chain K m` is nonzero. -/
theorem fundamentalZMod2Chain_ne_zero (K : AbstractSimplicialComplex ι) (m : ℕ)
    [Finite (K.RealizationCell m)] [Nonempty (K.RealizationCell m)] :
    fundamentalZMod2Chain K m ≠ 0 := by
  obtain ⟨σ⟩ := ‹Nonempty (K.RealizationCell m)›
  intro h0
  have h1 : (1 : ZMod 2) = 0 := by
    rw [← fundamentalZMod2Chain_apply K m σ, h0, Finsupp.zero_apply]
  exact one_ne_zero h1

variable [LinearOrder ι]

/-- On any finite closed weak $m$-pseudomanifold ($1 \le m$), `fundamentalZMod2Chain K m` is a
$\mathbb{Z}_2$-cycle (`orderedOutBoundary (ZMod 2) m (fundamentalZMod2Chain K m) = 0`). -/
theorem orderedOutBoundary_fundamentalZMod2Chain {K : AbstractSimplicialComplex ι} {m : ℕ}
    [Finite (K.RealizationCell m)] (hm : 1 ≤ m)
    (hclosed : K.IsClosedWeakPseudomanifold m) :
    K.orderedOutBoundary (ZMod 2) m (fundamentalZMod2Chain K m) = 0 := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell m)
  cases m with
  | zero => omega
  | succ n =>
    have h0 :
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n (fundamentalZMod2Chain K (n + 1)) =
          0 := by
      rw [fundamentalZMod2Chain_def]
      ext ρ
      rw [map_sum, Finsupp.finsetSum_apply, Finsupp.zero_apply,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ fun σ ↦ ρ.1.1 ⊆ σ.1.1]
      have hzero : ∑ σ ∈ Finset.univ.filter (fun σ : K.RealizationCell (n + 1) ↦ ¬ ρ.1.1 ⊆ σ.1.1),
          TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n (Finsupp.single σ 1) ρ = 0 := by
        refine Finset.sum_eq_zero fun σ hσ ↦ ?_
        rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
          TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset (ZMod 2) σ ρ
            (Finset.mem_filter.mp hσ).2]
      have hone : ∀ σ ∈ Finset.univ.filter (fun σ : K.RealizationCell (n + 1) ↦ ρ.1.1 ⊆ σ.1.1),
          TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n (Finsupp.single σ 1) ρ = 1 := by
        intro σ hσ
        obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset ρ).mpr (Finset.mem_filter.mp hσ).2
        rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
          TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
        have hneg : (-1 : ZMod 2) = 1 := by decide
        simp [hneg]
      rw [hzero, add_zero, Finset.sum_congr rfl hone, Finset.sum_const, nsmul_one,
        card_incident_two_of_isClosedWeakPseudomanifold hm hclosed ρ]
      exact two_eq_zero_zmod2
    rw [K.orderedOutBoundary_succ]
    exact h0

/-- On any finite closed weak $m$-pseudomanifold ($1 \le m$) with at least one $m$-cell,
$H_m(K; \mathbb{Z}_2) \neq 0$. -/
theorem nontrivial_simplicialHomology_zmod2_of_isClosedWeakPseudomanifold
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (hclosed : K.IsClosedWeakPseudomanifold m) (hfin : K.faces.Finite)
    [Nonempty (K.RealizationCell m)] :
    Nontrivial (K.SimplicialHomology (ZMod 2) m) := by
  have _ : Finite (TauCeti.SetLike.Face K) := by
    have _ := hfin.to_subtype
    exact Finite.of_injective (fun σ : TauCeti.SetLike.Face K ↦ (⟨σ.1, σ.2⟩ : K.faces))
      fun _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq)
  have _ : Finite (K.RealizationCell m) := inferInstance
  have hM := isSimplicialMComplex_of_isWeakPseudomanifold_nonempty_cell
    (K.isClosedWeakPseudomanifold_iff.mp hclosed).1 hfin
  rw [nontrivial_simplicialHomology_iff]
  refine ⟨fundamentalZMod2Chain K m, orderedOutBoundary_fundamentalZMod2Chain hm hclosed, ?_⟩
  intro hmem
  have hbot :
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) m) = ⊥ := by
    rw [LinearMap.range_eq_bot]
    ext τ
    exact (hM.2.2.false τ).elim
  rw [hbot, Submodule.mem_bot] at hmem
  exact fundamentalZMod2Chain_ne_zero K m hmem

/-- On any finite closed weak $m$-pseudomanifold ($1 \le m$) with at least one $m$-cell, the
top-dimensional boundary Cheeger number vanishes: $h_m(K) = 0$. -/
theorem boundaryCheeger_eq_zero_of_isClosedWeakPseudomanifold
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (hclosed : K.IsClosedWeakPseudomanifold m) (hfin : K.faces.Finite)
    [Nonempty (K.RealizationCell m)] :
    boundaryCheeger K m = 0 :=
  (boundaryCheeger_top_eq_zero_iff
    (isSimplicialMComplex_of_isWeakPseudomanifold_nonempty_cell
      (K.isClosedWeakPseudomanifold_iff.mp hclosed).1 hfin)).mpr
    (nontrivial_simplicialHomology_zmod2_of_isClosedWeakPseudomanifold hm hclosed hfin)

/-- On any finite non-orientable weak $m$-pseudomanifold ($1 \le m$), the support of the
fundamental $\mathbb{Z}_2$ $m$-chain cannot be similarly oriented. -/
theorem not_canSimilarlyOrient_fundamentalZMod2Chain
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (hweak : K.IsWeakPseudomanifold m) (hfin : K.faces.Finite)
    [Finite (K.RealizationCell m)]
    (hnonorient : ¬ K.IsOrientablePseudomanifold m) :
    ¬ CanSimilarlyOrient K ((fundamentalZMod2Chain K m).support : Set (K.RealizationCell m)) := by
  intro horient
  apply hnonorient
  rw [← isOrientableMComplex_iff_isOrientablePseudomanifold hm hweak hfin, isOrientableMComplex_iff]
  refine horient.mono ?_
  intro σ _
  rw [Finset.mem_coe, Finsupp.mem_support_iff, fundamentalZMod2Chain_apply]
  exact one_ne_zero

private theorem boundary_real_apply_pair_of_only {K : AbstractSimplicialComplex ι} {n : ℕ}
    [Finite (K.RealizationCell (n + 1))]
    (z : TauCeti.OrderedSimplicialChain K ℝ (n + 1)) (ρ : K.RealizationCell n)
    {σ₁ σ₂ : K.RealizationCell (n + 1)} (hne : σ₁ ≠ σ₂)
    (honly : ∀ η : K.RealizationCell (n + 1), ρ.1.1 ⊆ η.1.1 → η = σ₁ ∨ η = σ₂) :
    TauCeti.OrderedSimplicialChain.boundary ℝ n z ρ =
      z σ₁ * TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ₁ 1) ρ +
        z σ₂ * TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ₂ 1) ρ := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell (n + 1))
  have hz_sum : (∑ η : K.RealizationCell (n + 1), z η • Finsupp.single η (1 : ℝ)) = z := by
    ext η; simp
  have hzero : ∀ η ∈ (Finset.univ : Finset (K.RealizationCell (n + 1))), η ≠ σ₁ ∧ η ≠ σ₂ →
      TauCeti.OrderedSimplicialChain.boundary ℝ n (z η • Finsupp.single η (1 : ℝ)) ρ = 0 := by
    intro η _ hnot
    have hnsub : ¬ ρ.1.1 ⊆ η.1.1 := fun hsub ↦ (honly η hsub).elim hnot.1 hnot.2
    rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ η ρ hnsub,
      smul_zero]
  have hmap := congrArg (fun x ↦ TauCeti.OrderedSimplicialChain.boundary ℝ n x ρ) hz_sum.symm
  rw [map_sum, Finsupp.finsetSum_apply,
    Finset.sum_eq_add σ₁ σ₂ hne hzero
      (fun h ↦ (h (Finset.mem_univ _)).elim) (fun h ↦ (h (Finset.mem_univ _)).elim)] at hmap
  simpa only [map_smul, Finsupp.smul_apply, smul_eq_mul] using hmap

private theorem lowerAdjacent_of_ridgeAdjacent {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m)
    {σ₁ σ₂ : {σ : Finset ι // σ ∈ K.toPreAbstractSimplicialComplex ∧ σ.card = m + 1}}
    (hr : PreAbstractSimplicialComplex.RidgeAdjacent m σ₁.1 σ₂.1) :
    LowerAdjacent K ⟨⟨σ₁.1, σ₁.2.1⟩, σ₁.2.2⟩ ⟨⟨σ₂.1, σ₂.2.1⟩, σ₂.2.2⟩ := by
  classical
  obtain ⟨hne, hcard⟩ := PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hr
  have hρ_ne : (σ₁.1 ∩ σ₂.1).Nonempty := Finset.card_pos.mp (by omega)
  have hρK : σ₁.1 ∩ σ₂.1 ∈ K :=
    (K.isRelLowerSet_faces σ₁.2.1).2 Finset.inter_subset_left hρ_ne
  exact ⟨fun h ↦ hne (congrArg (fun x ↦ x.1.1) h), σ₁.1 ∩ σ₂.1, hρK, hcard,
    Finset.inter_subset_left, Finset.inter_subset_right⟩

private theorem boundary_single_real_eq_or {K : AbstractSimplicialComplex ι} {n : ℕ}
    {σ : K.RealizationCell (n + 1)} {ρ : K.RealizationCell n} (hρσ : ρ.1.1 ⊆ σ.1.1) :
    TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ 1) ρ = 1 ∨
      TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ 1) ρ = -1 := by
  obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset ρ).mpr hρσ
  rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
    TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  exact neg_one_pow_eq_or ℝ (j : ℕ)

omit [LinearOrder ι] in
private theorem pair_eq_of_isClosedWeakPseudomanifold {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hclosed : K.IsClosedWeakPseudomanifold m)
    {σ₁ σ₂ : K.RealizationCell m} (hadj : LowerAdjacent K σ₁ σ₂) :
    ∃ ρ : K.RealizationCell (m - 1),
      ρ.1.1 ⊆ σ₁.1.1 ∧ ρ.1.1 ⊆ σ₂.1.1 ∧
        ∀ η : K.RealizationCell m, ρ.1.1 ⊆ η.1.1 → η = σ₁ ∨ η = σ₂ := by
  classical
  obtain ⟨hne, r, hrK, hrcard, hrσ₁, hrσ₂⟩ := lowerAdjacent_iff.mp hadj
  let ρ : K.RealizationCell (m - 1) := ⟨⟨r, hrK⟩, by dsimp; omega⟩
  obtain ⟨hweak, hbdry⟩ := K.isClosedWeakPseudomanifold_iff.mp hclosed
  rw [← K.pseudomanifoldBoundary_toPreAbstractSimplicialComplex] at hbdry
  have hridge : K.toPreAbstractSimplicialComplex.IsRidge m r :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hrK, hrcard⟩
  have hnot_bdry : ¬ K.toPreAbstractSimplicialComplex.IsBoundaryRidge m r :=
    PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp hbdry r
  have hweak_pre : K.toPreAbstractSimplicialComplex.IsWeakPseudomanifold m :=
    K.isWeakPseudomanifold_iff.mp hweak
  have hint : K.toPreAbstractSimplicialComplex.IsInteriorRidge m r :=
    hweak_pre.isInteriorRidge_iff_not_isBoundaryRidge.mpr ⟨hridge, hnot_bdry⟩
  have henc := (PreAbstractSimplicialComplex.isInteriorRidge_iff.mp hint).2
  have hsne : σ₁.1.1 ≠ σ₂.1.1 := fun h ↦ hne (RealizationCell.ext h)
  have hpair_sub : ({σ₁.1.1, σ₂.1.1} : Set (Finset ι)) ⊆
      K.toPreAbstractSimplicialComplex.incidentFacets m r := by
    rintro s (rfl | rfl)
    · exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨σ₁.1.2, hrσ₁, σ₁.2⟩
    · exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨σ₂.1.2, hrσ₂, σ₂.2⟩
  have hinc_eq : ({σ₁.1.1, σ₂.1.1} : Set (Finset ι)) =
      K.toPreAbstractSimplicialComplex.incidentFacets m r := by
    refine (Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) hpair_sub ?_)
    rw [henc, Set.encard_pair hsne]
  refine ⟨ρ, hrσ₁, hrσ₂, fun η hsub ↦ ?_⟩
  have hmem : η.1.1 ∈ K.toPreAbstractSimplicialComplex.incidentFacets m r :=
    PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨η.1.2, hsub, η.2⟩
  rw [← hinc_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  exact hmem.imp (fun h ↦ RealizationCell.ext h) (fun h ↦ RealizationCell.ext h)

/-- On a finite closed strong $m$-pseudomanifold ($1 \le m$), if $K$ is not orientable over
$\mathbb{Z}$, then real top-dimensional simplicial homology vanishes: $H_m(K; \mathbb{R}) = 0$. -/
theorem subsingleton_simplicialHomology_real_of_not_isOrientablePseudomanifold
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (hpm : K.IsPseudomanifold m) (hclosed : K.IsClosedWeakPseudomanifold m) (hfin : K.faces.Finite)
    (hnonorient : ¬ K.IsOrientablePseudomanifold m) :
    Subsingleton (K.SimplicialHomology ℝ m) := by
  have _ : Finite K.faces := hfin.to_subtype
  have _ : Finite (TauCeti.SetLike.Face K) :=
    Finite.of_injective (fun σ : TauCeti.SetLike.Face K ↦ (⟨σ.1, σ.2⟩ : K.faces))
      fun _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq)
  rw [subsingleton_simplicialHomology_iff]
  refine le_antisymm (fun z hz ↦ ?_) (K.boundary_le_ker_orderedOutBoundary ℝ m)
  by_contra hnot
  cases m with
  | zero => omega
  | succ n =>
    have hz_ne : z ≠ 0 := fun h0 ↦ hnot (h0 ▸ Submodule.zero_mem _)
    obtain ⟨σ₀, hσ₀⟩ := Finsupp.support_nonempty_iff.mpr hz_ne
    have hσ₀_ne : z σ₀ ≠ 0 := Finsupp.mem_support_iff.mp hσ₀
    have hbdry : TauCeti.OrderedSimplicialChain.boundary ℝ n z = 0 := hz
    have hstep_abs : ∀ {σ₁ σ₂ : K.RealizationCell (n + 1)},
        LowerAdjacent K σ₁ σ₂ →
        |z σ₁| = |z σ₂| ∧
          ∀ ρ : K.RealizationCell n, ρ.1.1 ⊆ σ₁.1.1 → ρ.1.1 ⊆ σ₂.1.1 →
            z σ₁ * TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ₁ 1) ρ =
              -(z σ₂ * TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ₂ 1) ρ) := by
      intro σ₁ σ₂ hadj
      obtain ⟨ρ₀, hρ₁, hρ₂, honly⟩ := pair_eq_of_isClosedWeakPseudomanifold hm hclosed hadj
      have hpair_eq := boundary_real_apply_pair_of_only z ρ₀ hadj.1 honly
      rw [hbdry, Finsupp.zero_apply] at hpair_eq
      have hsum0 : z σ₁ * TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ₁ 1) ρ₀ =
          -(z σ₂ * TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ₂ 1) ρ₀) :=
        eq_neg_of_add_eq_zero_left hpair_eq.symm
      have habs : |z σ₁| = |z σ₂| := by
        have h1 := congrArg abs hsum0
        rw [abs_mul, abs_neg, abs_mul] at h1
        rcases boundary_single_real_eq_or (n := n) (ρ := ρ₀) hρ₁ with ha | ha <;>
          rcases boundary_single_real_eq_or (n := n) (ρ := ρ₀) hρ₂ with hb | hb <;>
          simp only [ha, hb, abs_one, abs_neg, mul_one] at h1 <;> exact h1
      refine ⟨habs, fun ρ hσ₁ hσ₂ ↦ ?_⟩
      have huniq : ρ = ρ₀ := RealizationCell.ext
        ((hadj.eq_inter ρ.2 hσ₁ hσ₂).trans (hadj.eq_inter ρ₀.2 hρ₁ hρ₂).symm)
      exact huniq ▸ hsum0
    have hgallery : ∀ σ : K.RealizationCell (n + 1), |z σ| = |z σ₀| := by
      intro σ
      let a : {s : Finset ι // s ∈ K.toPreAbstractSimplicialComplex ∧ s.card = n + 2} :=
        ⟨σ₀.1.1, σ₀.1.2, σ₀.2⟩
      let b : {s : Finset ι // s ∈ K.toPreAbstractSimplicialComplex ∧ s.card = n + 2} :=
        ⟨σ.1.1, σ.1.2, σ.2⟩
      have hreach : Relation.ReflTransGen
          (fun τ₁ τ₂ : {s : Finset ι // s ∈ K.toPreAbstractSimplicialComplex ∧ s.card = n + 2} ↦
            PreAbstractSimplicialComplex.RidgeAdjacent (n + 1) τ₁.1 τ₂.1) a b :=
        (PreAbstractSimplicialComplex.isPseudomanifold_iff.mp
          (K.isPseudomanifold_iff.mp hpm)).2 a b
      suffices h : ∀ y, Relation.ReflTransGen
          (fun τ₁ τ₂ : {s : Finset ι // s ∈ K.toPreAbstractSimplicialComplex ∧ s.card = n + 2} ↦
            PreAbstractSimplicialComplex.RidgeAdjacent (n + 1) τ₁.1 τ₂.1) a y →
          |z ⟨⟨y.1, y.2.1⟩, y.2.2⟩| = |z σ₀| from h b hreach
      intro y hy
      induction hy with
      | refl => rfl
      | tail _ hstep ih =>
        have hadj := lowerAdjacent_of_ridgeAdjacent hm hstep
        exact (hstep_abs hadj).1.symm.trans ih
    let ε : K.RealizationCell (n + 1) → ℤ := fun σ ↦ if 0 < z σ then 1 else -1
    have hε_sgn : IsOrientationAssignment (Set.univ : Set (K.RealizationCell (n + 1))) ε := by
      intro σ _
      dsimp only [ε]
      split_ifs <;> simp
    have hε_mul : ∀ σ : K.RealizationCell (n + 1), (ε σ : ℝ) * |z σ₀| = z σ := by
      intro σ
      have hz_abs : |z σ| = |z σ₀| := hgallery σ
      rw [← hz_abs]
      dsimp only [ε]
      split_ifs with hpos
      · simp [abs_of_pos hpos]
      · push Not at hpos
        simp [abs_of_nonpos hpos]
    have hsim_all : ∀ σ ∈ (Set.univ : Set (K.RealizationCell (n + 1))),
        ∀ τ ∈ (Set.univ : Set (K.RealizationCell (n + 1))),
        LowerAdjacent K σ τ → SimilarlyOriented K σ (ε σ) τ (ε τ) := by
      intro σ _ τ _ hadj
      refine ⟨hadj, fun ρ hρσ hρτ ↦ ?_⟩
      have hreal := (hstep_abs hadj).2 ρ hρσ hρτ
      have hpos₀ : 0 < |z σ₀| := abs_pos.mpr hσ₀_ne
      have hscale :
          (ε σ : ℝ) * (K.outBoundary ℤ (n + 1) (Finsupp.single σ 1) ρ : ℝ) =
            -((ε τ : ℝ) * (K.outBoundary ℤ (n + 1) (Finsupp.single τ 1) ρ : ℝ)) := by
        have heq_b : ∀ η : K.RealizationCell (n + 1),
            (K.outBoundary ℤ (n + 1) (Finsupp.single η 1) ρ : ℝ) =
              TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single η 1) ρ := by
          intro η
          rw [K.outBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single_one,
            TauCeti.OrderedSimplicialChain.boundary_single_one]
          by_cases hsub : ρ.1.1 ⊆ η.1.1
          · obtain ⟨j, rfl⟩ := (η.exists_face_eq_iff_subset ρ).mpr hsub
            rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_face,
              TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
            push_cast
            rfl
          · rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ η ρ hsub,
              TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ η ρ hsub,
              Int.cast_zero]
        rw [heq_b σ, heq_b τ]
        refine mul_right_cancel₀ hpos₀.ne' ?_
        calc
          (ε σ : ℝ) * TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ 1) ρ *
              |z σ₀| =
              ((ε σ : ℝ) * |z σ₀|) *
                TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ 1) ρ := by ring
          _ = z σ * TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ 1) ρ := by
              rw [hε_mul σ]
          _ = -(z τ * TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single τ 1) ρ) := hreal
          _ = -(((ε τ : ℝ) * |z σ₀|) *
                TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single τ 1) ρ) := by
              rw [hε_mul τ]
          _ = -((ε τ : ℝ) * TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single τ 1) ρ) *
                |z σ₀| := by ring
      exact Int.cast_injective (α := ℝ) (by push_cast; exact hscale)
    exact hnonorient ((isOrientableMComplex_iff_isOrientablePseudomanifold hm
      hpm.isWeakPseudomanifold hfin).mp ⟨ε, hε_sgn, hsim_all⟩)

/-- On a finite non-orientable closed strong $m$-pseudomanifold ($1 \le m$) with at least one
$m$-cell, the top-dimensional boundary spectral gap is strictly positive: $0 < \lambda_m(K)$. -/
theorem downSpectralGap_pos_of_not_isOrientablePseudomanifold
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (hpm : K.IsPseudomanifold m) (hclosed : K.IsClosedWeakPseudomanifold m) (hfin : K.faces.Finite)
    [Nonempty (K.RealizationCell m)]
    (hnonorient : ¬ K.IsOrientablePseudomanifold m) :
    let _ : Finite (TauCeti.SetLike.Face K) := by
      have _ := hfin.to_subtype
      exact Finite.of_injective (fun σ : TauCeti.SetLike.Face K ↦ (⟨σ.1, σ.2⟩ : K.faces))
        fun _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq)
    0 < downSpectralGap K m := by
  have _ : Finite (TauCeti.SetLike.Face K) := by
    have _ := hfin.to_subtype
    exact Finite.of_injective (fun σ : TauCeti.SetLike.Face K ↦ (⟨σ.1, σ.2⟩ : K.faces))
      fun _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq)
  have hM := isSimplicialMComplex_of_isPseudomanifold hpm hfin
  have hsub := subsingleton_simplicialHomology_real_of_not_isOrientablePseudomanifold
    hm hpm hclosed hfin hnonorient
  have hne0 : downSpectralGap K m ≠ 0 := by
    intro h0
    rw [downSpectralGap_top_eq_zero_iff hM] at h0
    exact false_of_nontrivial_of_subsingleton (K.SimplicialHomology ℝ m)
  exact lt_of_le_of_ne (downSpectralGap_nonneg K m) hne0.symm

/-- **Example 2.8 (General non-orientable closed pseudomanifolds)**: on any finite non-orientable
closed strong $m$-pseudomanifold ($1 \le m$) with at least one $m$-cell,
$h_m(K) = 0 < \lambda_m(K)$, showing that the orientability hypothesis in Theorem 2.7(1) cannot be
removed. -/
theorem boundaryCheeger_lt_downSpectralGap_of_not_isOrientablePseudomanifold
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (hpm : K.IsPseudomanifold m) (hclosed : K.IsClosedWeakPseudomanifold m) (hfin : K.faces.Finite)
    [Nonempty (K.RealizationCell m)]
    (hnonorient : ¬ K.IsOrientablePseudomanifold m) :
    let _ : Finite (TauCeti.SetLike.Face K) := by
      have _ := hfin.to_subtype
      exact Finite.of_injective (fun σ : TauCeti.SetLike.Face K ↦ (⟨σ.1, σ.2⟩ : K.faces))
        fun _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq)
    boundaryCheeger K m = 0 ∧
      0 < downSpectralGap K m ∧
      boundaryCheeger K m < downSpectralGap K m := by
  have h0 := boundaryCheeger_eq_zero_of_isClosedWeakPseudomanifold hm hclosed hfin
  have hpos :=
    downSpectralGap_pos_of_not_isOrientablePseudomanifold hm hpm hclosed hfin hnonorient
  exact ⟨h0, hpos, h0 ▸ hpos⟩

end NonOrientablePseudomanifolds

/-! ### 2. Concrete $\mathbb{RP}^2_6$ instantiation and cohomology torsion -/

section RP2Example

private theorem rp2Six_has_cell_two : Nonempty (rp2Six.RealizationCell 2) := by
  have ht : ({0, 1, 2} : Finset (Fin 6)) ∈ rp2SixTriangles := by
    rw [rp2SixTriangles_def]; decide
  have hcard : ({0, 1, 2} : Finset (Fin 6)).card = 2 + 1 := by decide
  exact ⟨⟨⟨{0, 1, 2}, mem_rp2Six_iff.mpr ⟨Finset.insert_nonempty _ _, {0, 1, 2}, ht,
    Finset.Subset.rfl⟩⟩, hcard⟩⟩

/-- `AbstractSimplicialComplex.rp2Six` is a simplicial $2$-complex. -/
theorem isSimplicialMComplex_rp2Six : IsSimplicialMComplex rp2Six 2 := by
  have _ : Nonempty (rp2Six.RealizationCell 2) := rp2Six_has_cell_two
  exact isSimplicialMComplex_of_isPseudomanifold isPseudomanifold_rp2Six finite_faces_rp2Six

/-- `rp2Six` is not orientable in dimension $2$ (`¬ IsOrientableMComplex rp2Six 2`). -/
theorem not_isOrientableMComplex_rp2Six : ¬ IsOrientableMComplex rp2Six 2 := by
  rw [isOrientableMComplex_iff_isOrientablePseudomanifold (by omega)
    isPseudomanifold_rp2Six.isWeakPseudomanifold finite_faces_rp2Six]
  exact not_isOrientablePseudomanifold_rp2Six

/-- On `rp2Six`, the fundamental $\mathbb{Z}_2$ $2$-chain cannot be similarly oriented. -/
theorem not_canSimilarlyOrient_rp2Six_fundamentalZMod2Chain :
    ¬ CanSimilarlyOrient rp2Six
      ((fundamentalZMod2Chain rp2Six 2).support : Set (rp2Six.RealizationCell 2)) :=
  not_canSimilarlyOrient_fundamentalZMod2Chain (by omega)
    isPseudomanifold_rp2Six.isWeakPseudomanifold finite_faces_rp2Six
    not_isOrientablePseudomanifold_rp2Six

/-- **Example 2.8**: $H_2(\mathbb{RP}^2_6; \mathbb{Z}_2) \neq 0$. -/
theorem nontrivial_simplicialHomology_rp2Six_zmod2 :
    Nontrivial (rp2Six.SimplicialHomology (ZMod 2) 2) := by
  have _ : Nonempty (rp2Six.RealizationCell 2) := rp2Six_has_cell_two
  exact nontrivial_simplicialHomology_zmod2_of_isClosedWeakPseudomanifold (by omega)
    isClosedWeakPseudomanifold_rp2Six finite_faces_rp2Six

/-- **Example 2.8**: $H_2(\mathbb{RP}^2_6; \mathbb{R}) = 0$. -/
theorem subsingleton_simplicialHomology_rp2Six_real :
    Subsingleton (rp2Six.SimplicialHomology ℝ 2) :=
  subsingleton_simplicialHomology_real_of_not_isOrientablePseudomanifold (by omega)
    isPseudomanifold_rp2Six isClosedWeakPseudomanifold_rp2Six finite_faces_rp2Six
    not_isOrientablePseudomanifold_rp2Six

/-- **Example 2.8**: $h_2(\mathbb{RP}^2_6) = 0$. -/
theorem boundaryCheeger_rp2Six_two : boundaryCheeger rp2Six 2 = 0 := by
  have _ : Nonempty (rp2Six.RealizationCell 2) := rp2Six_has_cell_two
  exact boundaryCheeger_eq_zero_of_isClosedWeakPseudomanifold (by omega)
    isClosedWeakPseudomanifold_rp2Six finite_faces_rp2Six

/-- **Example 2.8**: $0 < \lambda_2(\mathbb{RP}^2_6)$. -/
theorem downSpectralGap_rp2Six_two_pos : 0 < downSpectralGap rp2Six 2 := by
  have _ : Nonempty (rp2Six.RealizationCell 2) := rp2Six_has_cell_two
  exact downSpectralGap_pos_of_not_isOrientablePseudomanifold (by omega)
    isPseudomanifold_rp2Six isClosedWeakPseudomanifold_rp2Six finite_faces_rp2Six
    not_isOrientablePseudomanifold_rp2Six

/-- **Example 2.8** (label: `RP2Example`, `Comb_Boundary_Cheeger_Inequality.tex`, lines 335–343):
$h_2(\mathbb{RP}^2_6) < \lambda_2(\mathbb{RP}^2_6)$. -/
theorem boundaryCheeger_lt_downSpectralGap_rp2Six_two :
    boundaryCheeger rp2Six 2 < downSpectralGap rp2Six 2 := by
  rw [boundaryCheeger_rp2Six_two]
  exact downSpectralGap_rp2Six_two_pos

private theorem bettiNumber_zero_eq_one_of_edges {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (𝔽 : Type*) [DivisionRing 𝔽] (v₀ : ι)
    (hreach : ∀ w : ι, ({v₀, w} : Finset ι) ∈ K) :
    K.bettiNumber 𝔽 0 = 1 := by
  let ε : TauCeti.OrderedSimplicialChain K 𝔽 0 →ₗ[𝔽] 𝔽 :=
    Finsupp.linearCombination 𝔽 fun _ ↦ (1 : 𝔽)
  have hker_out : LinearMap.ker (K.orderedOutBoundary 𝔽 0) = ⊤ := by
    ext x; simp
  have hrange : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) 𝔽 0) =
      LinearMap.ker ε := by
    apply le_antisymm
    · rw [LinearMap.range_le_ker_iff]
      exact TauCeti.OrderedSimplicialChain.augmentation_comp_boundary 𝔽
    · intro z hz
      rw [LinearMap.mem_ker] at hz
      have hdecomp : z = ε z • Finsupp.single (RealizationCell.vertex K v₀) 1 +
          ∑ c ∈ z.support, z c •
            (Finsupp.single c 1 - Finsupp.single (RealizationCell.vertex K v₀) 1) := by
        classical
        have hε : ε z = ∑ c ∈ z.support, z c := by
          simp [ε, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [hε, Finset.sum_smul]
        conv_lhs => rw [← z.sum_single]
        simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
          smul_eq_mul, mul_one]
        abel
      rw [hz, zero_smul, zero_add] at hdecomp
      rw [hdecomp]
      refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
      let w := c.vertexEmbedding 0
      rw [c.eq_vertex]
      change Finsupp.single (RealizationCell.vertex K w) 1 -
          Finsupp.single (RealizationCell.vertex K v₀) 1 ∈ _
      rcases lt_trichotomy w v₀ with hw | rfl | hw
      · have hmem : insert v₀ (RealizationCell.vertex K w).1.1 ∈ K := by
          simpa [Finset.pair_comm] using hreach w
        have hlt : ∀ u ∈ (RealizationCell.vertex K w).1.1, u < v₀ := fun u hu ↦ by
          rw [RealizationCell.vertex_val, Finset.mem_singleton] at hu
          exact hu ▸ hw
        let e : K.RealizationCell 1 := (RealizationCell.vertex K w).cone v₀ hlt hmem
        refine ⟨-Finsupp.single e 1, ?_⟩
        rw [map_neg, TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
          RealizationCell.face_cone_zero _ v₀ hlt hmem,
          show (1 : Fin 2) = Fin.last (0 + 1) from rfl,
          RealizationCell.face_cone_last _ v₀ hlt hmem]
        simp [sub_eq_add_neg, add_comm]
      · simp
      · have hmem : insert w (RealizationCell.vertex K v₀).1.1 ∈ K := by
          simpa [Finset.pair_comm] using hreach w
        have hlt : ∀ u ∈ (RealizationCell.vertex K v₀).1.1, u < w := fun u hu ↦ by
          rw [RealizationCell.vertex_val, Finset.mem_singleton] at hu
          exact hu ▸ hw
        let e : K.RealizationCell 1 := (RealizationCell.vertex K v₀).cone w hlt hmem
        refine ⟨Finsupp.single e 1, ?_⟩
        rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two,
          RealizationCell.face_cone_zero _ w hlt hmem,
          show (1 : Fin 2) = Fin.last (0 + 1) from rfl,
          RealizationCell.face_cone_last _ w hlt hmem]
        simp [sub_eq_add_neg]
  have hsurj : Function.Surjective ε := fun a ↦
    ⟨Finsupp.single (RealizationCell.vertex K v₀) a, by simp [ε]⟩
  let eTop : (LinearMap.ker (K.orderedOutBoundary 𝔽 0) : Type (max u _)) ≃ₗ[𝔽]
      TauCeti.OrderedSimplicialChain K 𝔽 0 :=
    { toFun := Subtype.val
      invFun := fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eHom : K.SimplicialHomology 𝔽 0 ≃ₗ[𝔽] 𝔽 :=
    (Submodule.Quotient.equiv _ (LinearMap.ker ε) eTop (by
      ext x
      rw [Submodule.mem_map, LinearMap.mem_ker]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ ?_, fun hx ↦ ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, ?_, rfl⟩⟩
      · rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker] at hy
        exact hyx ▸ hy
      · rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker]
        exact hx)).trans
      (ε.quotKerEquivOfSurjective hsurj)
  rw [bettiNumber_def, eHom.finrank_eq, Module.finrank_self]

private theorem bettiNumber_rp2Six_zero (𝔽 : Type*) [DivisionRing 𝔽] :
    rp2Six.bettiNumber 𝔽 0 = 1 := by
  refine bettiNumber_zero_eq_one_of_edges 𝔽 (0 : Fin 6) fun w ↦ ?_
  rw [mem_rp2Six_iff]
  refine ⟨Finset.insert_nonempty _ _, ?_⟩
  rw [rp2SixTriangles_def]
  revert w
  decide

private theorem rp2Six_card_le_three : ∀ σ ∈ rp2Six, σ.card ≤ 3 := fun σ hσ ↦ by
  obtain ⟨_, t, ht, hσt⟩ := mem_rp2Six_iff.mp hσ
  have ht3 : ∀ t ∈ rp2SixTriangles, t.card = 3 := by
    rw [rp2SixTriangles_def]; decide
  exact (Finset.card_le_card hσt).trans (ht3 t ht).le

/-- Line 433 Cohomology Torsion Remark: $H^2(\mathbb{RP}^2_6; \mathbb{Z}_2) \neq 0$. -/
theorem nontrivial_simplicialCohomology_rp2Six_zmod2_two :
    Nontrivial (SimplicialCohomology rp2Six (ZMod 2) 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (nontrivial_simplicialCohomology_iff_simplicialHomology rp2Six (ZMod 2) 2).mpr
    nontrivial_simplicialHomology_rp2Six_zmod2

/-- Line 433 Cohomology Torsion Remark: $H^2(\mathbb{RP}^2_6; \mathbb{R}) = 0$. -/
theorem subsingleton_simplicialCohomology_rp2Six_real_two :
    Subsingleton (SimplicialCohomology rp2Six ℝ 2) :=
  (subsingleton_simplicialCohomology_iff_simplicialHomology rp2Six ℝ 2).mpr
    subsingleton_simplicialHomology_rp2Six_real

/-- Line 433 Cohomology Torsion Remark: $H^1(\mathbb{RP}^2_6; \mathbb{Z}_2) \neq 0$. -/
theorem nontrivial_simplicialCohomology_rp2Six_zmod2_one :
    Nontrivial (SimplicialCohomology rp2Six (ZMod 2) 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2_pos : 0 < rp2Six.bettiNumber (ZMod 2) 2 := by
    rw [bettiNumber_def]
    have _ := nontrivial_simplicialHomology_rp2Six_zmod2
    exact Module.finrank_pos
  have hep := rp2Six.eulerChar_eq_sum_bettiNumber (ZMod 2) rp2Six_card_le_three
  rw [eulerChar_rp2Six, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    bettiNumber_rp2Six_zero (ZMod 2)] at hep
  have h1_pos : 0 < rp2Six.bettiNumber (ZMod 2) 1 := by omega
  have hnt_hom : Nontrivial (rp2Six.SimplicialHomology (ZMod 2) 1) := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    have h0 : rp2Six.bettiNumber (ZMod 2) 1 = 0 := by
      rw [bettiNumber_def]
      exact Module.finrank_zero_of_subsingleton
    omega
  exact (nontrivial_simplicialCohomology_iff_simplicialHomology rp2Six (ZMod 2) 1).mpr hnt_hom

/-- Line 433 Cohomology Torsion Remark: $H^1(\mathbb{RP}^2_6; \mathbb{R}) = 0$. -/
theorem subsingleton_simplicialCohomology_rp2Six_real_one :
    Subsingleton (SimplicialCohomology rp2Six ℝ 1) := by
  have h2_zero : rp2Six.bettiNumber ℝ 2 = 0 := by
    rw [bettiNumber_def]
    have _ := subsingleton_simplicialHomology_rp2Six_real
    exact Module.finrank_zero_of_subsingleton
  have hep := rp2Six.eulerChar_eq_sum_bettiNumber ℝ rp2Six_card_le_three
  rw [eulerChar_rp2Six, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    bettiNumber_rp2Six_zero ℝ, h2_zero] at hep
  have h1_zero : rp2Six.bettiNumber ℝ 1 = 0 := by omega
  have hsub_hom : Subsingleton (rp2Six.SimplicialHomology ℝ 1) := by
    rw [bettiNumber_def] at h1_zero
    exact Module.finrank_zero_iff.mp h1_zero
  exact (subsingleton_simplicialCohomology_iff_simplicialHomology rp2Six ℝ 1).mpr hsub_hom

/-- Line 433 Cohomology Torsion Remark: $h^1(\mathbb{RP}^2_6) = 0$. -/
theorem coboundaryCheeger_rp2Six_one : coboundaryCheeger rp2Six 1 = 0 :=
  (coboundaryCheeger_pred_eq_zero_iff (m := 2) (by omega) isSimplicialMComplex_rp2Six).mpr
    nontrivial_simplicialCohomology_rp2Six_zmod2_one

/-- Line 433 Cohomology Torsion Remark: $0 < \lambda^1(\mathbb{RP}^2_6)$. -/
theorem upSpectralGap_rp2Six_one_pos : 0 < upSpectralGap rp2Six 1 := by
  have hne0 : upSpectralGap rp2Six 1 ≠ 0 := by
    intro h0
    rw [upSpectralGap_pred_eq_zero_iff (m := 2) (by omega) isSimplicialMComplex_rp2Six] at h0
    have _ := subsingleton_simplicialCohomology_rp2Six_real_one
    exact false_of_nontrivial_of_subsingleton (SimplicialCohomology rp2Six ℝ 1)
  exact lt_of_le_of_ne (upSpectralGap_nonneg rp2Six 1) hne0.symm

end RP2Example

end Papers.arxiv_1209_5091


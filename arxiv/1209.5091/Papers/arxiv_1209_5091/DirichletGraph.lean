module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.CheegerHomology
public import Papers.arxiv_1209_5091.NonOrientableExample
public import Papers.arxiv_1209_5091.SimpleGraphDirichlet
public import Papers.arxiv_1209_5091.SpectralHomology

/-!
# Dual Dirichlet Graphs of Simplicial Complexes and the Real Projective Plane

Formalization of Appendix A of `arXiv:1209.5091` (*A Cheeger-type inequality on simplicial
complexes* by John Steenbergen, Caroline Klivans, and Sayan Mukherjee):
1. the border-facet extension $X'$ (`dualDirichletExtension`), dual Dirichlet graph $G$
   (`dualDirichletGraph`), boundary set $S$ (`dualBorderSet`), lower-adjacency correspondence,
   and degree bound $\deg_G(v) \le m + 1$ on non-branching $m$-complexes;
2. Cheeger equality $h_m(X) = h_S(G)$ (`boundaryCheeger_top_eq_dirichletGraphCheeger`) regardless
   of orientability;
3. signed isometries $C_m(X; \mathbb{R}) \simeq C_S^0(G; \mathbb{R})$ (`dualCoordEquiv`),
   $L_m = L_0^S \iff$ orientability, and reduction of Theorem 2.7 to
   Fan Chung's Dirichlet graph inequality;
4. real projective plane $\mathbb{RP}^2_6$ (`rp2Six`): $S = \emptyset$,
   $h_2(\mathbb{RP}^2_6) = h_S(G) = \lambda_S(G) = 0$, while $\lambda_2(\mathbb{RP}^2_6) > 0$.

## Main declarations

- **Extension and dual graph** (`Papers.arxiv_1209_5091`): `DualBorderFacet`,
  `DualDirichletVertex`, `dualBorderSet`, `dualInteriorEquiv`, `dualDirichletGraph`,
  `dualBorderSimplex`, `dualDirichletExtension`, `dualDirichletExtensionCellEquiv`,
  `isSimplicialMComplex_dualDirichletExtension`, `isNonBranching_dualDirichletExtension`,
  `dualDirichletGraph_adj_iff_lowerAdjacent_dualDirichletExtension`,
  `ncard_neighborSet_dualDirichletGraph_inl_eq`, `ncard_neighborSet_dualDirichletGraph_inr_eq`,
  `ncard_neighborSet_dualDirichletGraph_le`, `degree_dualDirichletGraph_le`.
- **Cheeger and Laplacian bridge** (`Papers.arxiv_1209_5091`): `dualEdgeSharedCell`,
  `dualEdgeSharedCell_injective`, `mem_range_dualEdgeSharedCell_iff`,
  `boundaryCheeger_top_eq_dirichletGraphCheeger`, `upLaplacian_top_eq_zero`,
  `laplacian_top_eq_downLaplacian`, `dualCoordEquiv`,
  `dualCoordEquiv_intertwines_downLaplacian_iff`,
  `exists_dualCoordEquiv_intertwines_downLaplacian_iff_isOrientableMComplex`,
  `exists_dualCoordEquiv_intertwines_laplacian_iff_isOrientableMComplex`,
  `downSpectralGap_top_eq_dirichletGraphSpectralGap_of_isOrientableMComplex`,
  `buser_cheeger_of_orientable_via_dirichletGraph`.
- **$\mathbb{RP}^2_6$ comparison** (`Papers.arxiv_1209_5091`):
  `ker_orderedOutBoundary_real_eq_bot_of_isPseudomanifold_not_orientable`,
  `subsingleton_top_simplicialHomology_real_of_not_orientable`,
  `downSpectralGap_pos_of_isPseudomanifold_not_orientable`, `isNonBranching_rp2Six`,
  `isEmpty_dualBorderFacet_rp2Six`, `dualBorderSet_rp2Six`, `dirichletGraphCheeger_rp2Six_two`,
  `dirichletGraphSpectralGap_empty_eq_zero`, `dirichletGraphSpectralGap_rp2Six_two`,
  `not_exists_dualCoordEquiv_intertwines_rp2Six`, `rp2Six_dirichlet_comparison`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  Appendix A (lines 658–670, Figure 8).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Border-facet extension $X'$ and dual Dirichlet graph $G$ -/

section DualDirichletGraph

variable {ι : Type u}

private theorem exists_unique_cell_of_isBoundaryFace {K : AbstractSimplicialComplex ι} {m : ℕ}
    {s : Finset ι} (hb : IsBoundaryFace K m s) :
    ∃ σ₀ : K.RealizationCell m, s ⊆ σ₀.1.1 ∧ ∀ η : K.RealizationCell m, s ⊆ η.1.1 → η = σ₀ := by
  obtain ⟨_, s₀, hs₀_mem, hs₀_uniq⟩ :=
    PreAbstractSimplicialComplex.isBoundaryRidge_iff_existsUnique.mp (K.isBoundaryRidge_iff.mp hb)
  obtain ⟨hs₀K, hss₀, hs₀c⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hs₀_mem
  exact ⟨⟨⟨s₀, hs₀K⟩, hs₀c⟩, hss₀, fun η hsub ↦ RealizationCell.ext (hs₀_uniq η.1.1
    (PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨η.1.2, hsub, η.2⟩))⟩

private theorem eq_of_isBoundaryFace {K : AbstractSimplicialComplex ι} {m : ℕ} {s : Finset ι}
    (hb : IsBoundaryFace K m s) {σ₁ σ₂ : K.RealizationCell m}
    (h₁ : s ⊆ σ₁.1.1) (h₂ : s ⊆ σ₂.1.1) : σ₁ = σ₂ :=
  have ⟨_, _, hu⟩ := exists_unique_cell_of_isBoundaryFace hb; (hu σ₁ h₁).trans (hu σ₂ h₂).symm

private theorem eq_or_eq_of_isNonBranching {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hnb : IsNonBranching K m) {ρ : Finset ι} (hρK : ρ ∈ K) (hρc : ρ.card = m)
    {σ₁ σ₂ : K.RealizationCell m} (hne : σ₁ ≠ σ₂)
    (h₁ : ρ ⊆ σ₁.1.1) (h₂ : ρ ⊆ σ₂.1.1) (η : K.RealizationCell m) (hη : ρ ⊆ η.1.1) :
    η = σ₁ ∨ η = σ₂ := by
  classical
  by_contra! hnot
  have hridge := PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hρK, hρc⟩
  have hsub3 : ({σ₁.1.1, σ₂.1.1, η.1.1} : Set (Finset ι)) ⊆
      K.toPreAbstractSimplicialComplex.incidentFacets m ρ := by
    rintro t (rfl | rfl | rfl) <;> exact PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
      (by first | exact ⟨σ₁.1.2, h₁, σ₁.2⟩ | exact ⟨σ₂.1.2, h₂, σ₂.2⟩ | exact ⟨η.1.2, hη, η.2⟩)
  have hs₁₂ : σ₁.1.1 ≠ σ₂.1.1 := fun h ↦ hne (RealizationCell.ext h)
  have hs₁η : σ₁.1.1 ≠ η.1.1 := fun h ↦ hnot.1 (RealizationCell.ext h.symm)
  have hs₂η : σ₂.1.1 ≠ η.1.1 := fun h ↦ hnot.2 (RealizationCell.ext h.symm)
  have henc3 : ({σ₁.1.1, σ₂.1.1, η.1.1} : Set (Finset ι)).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [hs₁₂, hs₁η]), Set.encard_pair hs₂η]; rfl
  have hle := (Set.encard_mono hsub3).trans (hnb hridge); rw [henc3] at hle
  exact absurd hle (by decide)

private theorem isBoundaryFace_or_exists_lowerAdjacent [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m) (hnb : IsNonBranching K m)
    {σ : K.RealizationCell m} {s : Finset ι} (hsσ : s ⊆ σ.1.1) (hsc : s.card = m) :
    (s ∈ K ∧ IsBoundaryFace K m s) ∨
      ∃ τ : K.RealizationCell m, LowerAdjacent K σ τ ∧ σ.1.1 ∩ τ.1.1 = s := by
  have hsK : s ∈ K := (K.isRelLowerSet_faces σ.1.2).2 hsσ (Finset.card_pos.mp (by omega))
  have hridge := PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hsK, hsc⟩
  have hσ_inc := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr ⟨σ.1.2, hsσ, σ.2⟩
  have hle1 := Set.one_le_encard_iff_nonempty.mpr ⟨σ.1.1, hσ_inc⟩
  obtain ⟨_, k, hk_eq, _⟩ := (Set.encard_le_coe_iff (k := 2)).mp (hnb hridge)
  have hk1 : 1 ≤ k := by rw [hk_eq] at hle1; exact_mod_cast hle1
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · exact Or.inl ⟨hsK, K.isBoundaryRidge_iff.mpr
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mpr ⟨hridge, hk_eq⟩)⟩
  · obtain ⟨t₁, t₂, htne, hinc_pair⟩ := Set.encard_eq_two.mp hk_eq
    rcases (hinc_pair ▸ hσ_inc : σ.1.1 ∈ ({t₁, t₂} : Set (Finset ι))) with h1 | h2
    · obtain ⟨ht₂K, hst₂, ht₂c⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
        (hinc_pair ▸ Set.mem_insert_of_mem t₁ (Set.mem_singleton t₂))
      have hadj : LowerAdjacent K σ ⟨⟨t₂, ht₂K⟩, ht₂c⟩ :=
        ⟨fun h ↦ htne (h1.symm.trans (congrArg (·.1.1) h)), s, hsK, hsc, hsσ, hst₂⟩
      exact Or.inr ⟨_, hadj, (hadj.eq_inter hsc hsσ hst₂).symm⟩
    · rw [Set.mem_singleton_iff] at h2
      obtain ⟨ht₁K, hst₁, ht₁c⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
        (hinc_pair ▸ Set.mem_insert t₁ {t₂})
      have hadj : LowerAdjacent K σ ⟨⟨t₁, ht₁K⟩, ht₁c⟩ :=
        ⟨fun h ↦ htne ((congrArg (·.1.1) h).symm.trans h2), s, hsK, hsc, hsσ, hst₁⟩
      exact Or.inr ⟨_, hadj, (hadj.eq_inter hsc hsσ hst₁).symm⟩

/-- Boundary $(m - 1)$-cells of $K$, indexing the border facets of the extended $m$-complex $X'$ and
the prescribed Dirichlet boundary vertices of the dual graph $G$. -/
abbrev DualBorderFacet (K : AbstractSimplicialComplex ι) (m : ℕ) : Type u :=
  {s : K.RealizationCell (m - 1) // IsBoundaryFace K m s.1.1}

/-- Vertex type of the dual Dirichlet graph $G$ of $K$ in dimension $m$: interior vertices
`Sum.inl σ` for $m$-cells $\sigma$ of $K$, together with border vertices `Sum.inr b` for boundary
$(m - 1)$-cells $b$ of $K$. -/
abbrev DualDirichletVertex (K : AbstractSimplicialComplex ι) (m : ℕ) : Type u :=
  K.RealizationCell m ⊕ DualBorderFacet K m

/-- Prescribed Dirichlet boundary vertex set $S \subseteq V(G)$ consisting of all border-facet
vertices `Sum.inr b`. -/
def dualBorderSet (K : AbstractSimplicialComplex ι) (m : ℕ) : Set (DualDirichletVertex K m) :=
  Set.range Sum.inr

/-- Definitional equation for `dualBorderSet`. -/
theorem dualBorderSet_def (K : AbstractSimplicialComplex ι) (m : ℕ) :
    dualBorderSet K m = Set.range Sum.inr := by rfl

theorem inl_notMem_dualBorderSet {K : AbstractSimplicialComplex ι} {m : ℕ}
    (σ : K.RealizationCell m) : Sum.inl σ ∉ dualBorderSet K m := by rintro ⟨_, ⟨⟩⟩

theorem inr_mem_dualBorderSet {K : AbstractSimplicialComplex ι} {m : ℕ}
    (b : DualBorderFacet K m) : Sum.inr b ∈ dualBorderSet K m := ⟨b, rfl⟩

@[simp, grind =] theorem mem_dualBorderSet_iff {K : AbstractSimplicialComplex ι} {m : ℕ}
    {v : DualDirichletVertex K m} :
    v ∈ dualBorderSet K m ↔ ∃ b : DualBorderFacet K m, v = Sum.inr b := by
  rw [dualBorderSet_def, Set.mem_range]; exact exists_congr fun _ ↦ eq_comm

/-- Canonical equivalence between $m$-cells of $K$ and non-boundary vertices of the dual graph. -/
def dualInteriorEquiv (K : AbstractSimplicialComplex ι) (m : ℕ) :
    K.RealizationCell m ≃ {v : DualDirichletVertex K m // v ∉ dualBorderSet K m} where
  toFun σ := ⟨Sum.inl σ, inl_notMem_dualBorderSet σ⟩
  invFun | ⟨Sum.inl σ, _⟩ => σ | ⟨Sum.inr b, hu⟩ => (hu (inr_mem_dualBorderSet b)).elim
  left_inv _ := rfl
  right_inv := by rintro ⟨σ | b, hu⟩; exacts [rfl, (hu (inr_mem_dualBorderSet b)).elim]

@[simp, grind =] theorem dualInteriorEquiv_apply (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ : K.RealizationCell m) :
    dualInteriorEquiv K m σ = ⟨Sum.inl σ, inl_notMem_dualBorderSet σ⟩ := by rfl

@[simp, grind =] theorem dualInteriorEquiv_symm_inl (K : AbstractSimplicialComplex ι) (m : ℕ)
    (σ : K.RealizationCell m) (h : Sum.inl σ ∉ dualBorderSet K m) :
    (dualInteriorEquiv K m).symm ⟨Sum.inl σ, h⟩ = σ := by rfl

/-- Dual Dirichlet simple graph $G$ of a simplicial complex $K$ in dimension $m$: two interior
$m$-cells are adjacent iff `LowerAdjacent`, an interior $m$-cell `σ` and border facet `b` iff
`b.1.1.1 ⊆ σ.1.1`, and no two border facets are adjacent. -/
def dualDirichletGraph (K : AbstractSimplicialComplex ι) (m : ℕ) :
    SimpleGraph (DualDirichletVertex K m) where
  Adj
    | Sum.inl σ, Sum.inl τ => LowerAdjacent K σ τ
    | Sum.inl σ, Sum.inr b => b.1.1.1 ⊆ σ.1.1
    | Sum.inr b, Sum.inl σ => b.1.1.1 ⊆ σ.1.1
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (σ | b) (τ | c) h; exacts [h.symm, h, h, h.elim]⟩
  loopless := ⟨by rintro (σ | b) h; exacts [h.1 rfl, h]⟩

@[simp, grind =] theorem dualDirichletGraph_adj_inl_inl {K : AbstractSimplicialComplex ι} {m : ℕ}
    {σ τ : K.RealizationCell m} :
    (dualDirichletGraph K m).Adj (Sum.inl σ) (Sum.inl τ) ↔ LowerAdjacent K σ τ := by rfl

@[simp, grind =] theorem dualDirichletGraph_adj_inl_inr {K : AbstractSimplicialComplex ι} {m : ℕ}
    {σ : K.RealizationCell m} {b : DualBorderFacet K m} :
    (dualDirichletGraph K m).Adj (Sum.inl σ) (Sum.inr b) ↔ b.1.1.1 ⊆ σ.1.1 := by rfl

@[simp, grind =] theorem dualDirichletGraph_adj_inr_inl {K : AbstractSimplicialComplex ι} {m : ℕ}
    {b : DualBorderFacet K m} {σ : K.RealizationCell m} :
    (dualDirichletGraph K m).Adj (Sum.inr b) (Sum.inl σ) ↔ b.1.1.1 ⊆ σ.1.1 := by rfl

@[simp] theorem dualDirichletGraph_adj_inr_inr {K : AbstractSimplicialComplex ι} {m : ℕ}
    {b₁ b₂ : DualBorderFacet K m} :
    ¬ (dualDirichletGraph K m).Adj (Sum.inr b₁) (Sum.inr b₂) := id

/-- Border $m$-simplex $b \cup \{\mathrm{inr}(b)\}$ in `ι ⊕ DualBorderFacet K m` attached to `b`. -/
def dualBorderSimplex {K : AbstractSimplicialComplex ι} {m : ℕ} (b : DualBorderFacet K m) :
    Finset (ι ⊕ DualBorderFacet K m) :=
  Finset.cons (Sum.inr b) (b.1.1.1.map Function.Embedding.inl) (by simp)

/-- Definitional equation for `dualBorderSimplex`. -/
theorem dualBorderSimplex_def {K : AbstractSimplicialComplex ι} {m : ℕ}
    (b : DualBorderFacet K m) :
    dualBorderSimplex b =
      Finset.cons (Sum.inr b) (b.1.1.1.map Function.Embedding.inl) (by simp) := by rfl

@[simp, grind =] theorem mem_dualBorderSimplex_iff {K : AbstractSimplicialComplex ι} {m : ℕ}
    {b : DualBorderFacet K m} {x : ι ⊕ DualBorderFacet K m} :
    x ∈ dualBorderSimplex b ↔ x = Sum.inr b ∨ ∃ v ∈ b.1.1.1, Sum.inl v = x := by
  simp [dualBorderSimplex_def]

@[simp, grind =] theorem card_dualBorderSimplex {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (b : DualBorderFacet K m) : (dualBorderSimplex b).card = m + 1 := by
  rw [dualBorderSimplex_def, Finset.card_cons, Finset.card_map, b.1.2]; omega

/-- Simplicial complex $X'$ obtained from $K$ by adjoining a fresh vertex `Sum.inr b` and a border
$m$-simplex `dualBorderSimplex b` for each boundary $(m - 1)$-cell $b$ of $K$. -/
def dualDirichletExtension (K : AbstractSimplicialComplex ι) (m : ℕ) :
    AbstractSimplicialComplex (ι ⊕ DualBorderFacet K m) where
  faces := {τ | τ.Nonempty ∧
    ((∃ σ ∈ K, τ ⊆ σ.map Function.Embedding.inl) ∨
      ∃ b : DualBorderFacet K m, τ ⊆ dualBorderSimplex b)}
  isRelLowerSet_faces := fun {_} ⟨hτ, hor⟩ ↦
    ⟨hτ, fun _ hωτ hω ↦ ⟨hω, hor.imp
      (fun ⟨σ, hσ, hsub⟩ ↦ ⟨σ, hσ, hωτ.trans hsub⟩) (fun ⟨b, hsub⟩ ↦ ⟨b, hωτ.trans hsub⟩)⟩⟩
  singleton_mem := fun x ↦ ⟨Finset.singleton_nonempty x, by
    cases x with
    | inl v => exact Or.inl ⟨{v}, K.singleton_mem v, by simp⟩
    | inr b => exact Or.inr ⟨b, Finset.singleton_subset_iff.mpr
        (mem_dualBorderSimplex_iff.mpr (Or.inl rfl))⟩⟩

@[simp, grind =] theorem mem_dualDirichletExtension_iff {K : AbstractSimplicialComplex ι} {m : ℕ}
    {τ : Finset (ι ⊕ DualBorderFacet K m)} :
    τ ∈ dualDirichletExtension K m ↔
      τ.Nonempty ∧ ((∃ σ ∈ K, τ ⊆ σ.map Function.Embedding.inl) ∨
        ∃ b : DualBorderFacet K m, τ ⊆ dualBorderSimplex b) := by rfl

private theorem subset_inl_extract {α β : Type*} {τ : Finset (α ⊕ β)} {σ : Finset α}
    (hsub : τ ⊆ σ.map Function.Embedding.inl) :
    ∃ η : Finset α, η ⊆ σ ∧ η.map Function.Embedding.inl = τ := by
  classical
  refine ⟨σ.filter (Sum.inl · ∈ τ), Finset.filter_subset _ _, Finset.ext fun x ↦ ?_⟩
  simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.inl_apply]
  refine ⟨fun ⟨v, ⟨_, hv⟩, heq⟩ ↦ heq ▸ hv, fun hx ↦ ?_⟩
  rcases Finset.mem_map.mp (hsub hx) with ⟨v, hv, rfl⟩
  exact ⟨v, ⟨hv, hx⟩, rfl⟩

private theorem eq_borderFacet_of_map_subset_dualBorderSimplex
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m) {s : Finset ι} (hsc : s.card = m)
    {b : DualBorderFacet K m} (hsub : s.map Function.Embedding.inl ⊆ dualBorderSimplex b) :
    s = b.1.1.1 := by
  refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) (by have := b.1.2; omega)
  rcases mem_dualBorderSimplex_iff.mp (hsub (Finset.mem_map_of_mem _ hu)) with hc | ⟨w, hw, heq⟩
  · cases hc
  · rwa [← Sum.inl.inj heq]

private def dualExtensionCellMap (K : AbstractSimplicialComplex ι) {m : ℕ} (hm : 1 ≤ m) :
    DualDirichletVertex K m → (dualDirichletExtension K m).RealizationCell m
  | Sum.inl σ =>
    ⟨⟨σ.1.1.map Function.Embedding.inl, mem_dualDirichletExtension_iff.mpr
      ⟨Finset.card_pos.mp (by rw [Finset.card_map, σ.2]; omega),
        Or.inl ⟨σ.1.1, σ.1.2, Finset.Subset.rfl⟩⟩⟩, by rw [Finset.card_map, σ.2]⟩
  | Sum.inr b =>
    ⟨⟨dualBorderSimplex b, mem_dualDirichletExtension_iff.mpr
      ⟨Finset.card_pos.mp (by rw [card_dualBorderSimplex hm]; omega),
        Or.inr ⟨b, Finset.Subset.rfl⟩⟩⟩, card_dualBorderSimplex hm b⟩

private theorem bijective_dualExtensionCellMap (K : AbstractSimplicialComplex ι) {m : ℕ}
    (hm : 1 ≤ m) : Function.Bijective (dualExtensionCellMap K hm) := by
  classical
  refine ⟨?_, fun c ↦ ?_⟩
  · rintro (σ₁ | b₁) (σ₂ | b₂) heq
    · exact congrArg Sum.inl (RealizationCell.ext
        (Finset.map_injective Function.Embedding.inl (congrArg (·.1.1) heq)))
    · have h := congrArg (Sum.inr b₂ ∈ ·.1.1) heq; simp [dualExtensionCellMap] at h
    · have h := congrArg (Sum.inr b₁ ∈ ·.1.1) heq; simp [dualExtensionCellMap] at h
    · have h := congrArg (Sum.inr b₁ ∈ ·.1.1) heq; simpa [dualExtensionCellMap] using h
  · obtain ⟨_, ⟨σ, hσK, hsub⟩ | ⟨b, hsub⟩⟩ := mem_dualDirichletExtension_iff.mp c.1.2
    · obtain ⟨η, hησ, hmap⟩ := subset_inl_extract hsub
      have hcard : η.card = m + 1 := by have hc := c.2; rwa [← hmap, Finset.card_map] at hc
      have hηK : η ∈ K := (K.isRelLowerSet_faces hσK).2 hησ (Finset.card_pos.mp (by omega))
      exact ⟨Sum.inl ⟨⟨η, hηK⟩, hcard⟩, RealizationCell.ext (by simpa [dualExtensionCellMap])⟩
    · have heq := Finset.eq_of_subset_of_card_le hsub (by rw [card_dualBorderSimplex hm, c.2])
      exact ⟨Sum.inr b, RealizationCell.ext (by simpa [dualExtensionCellMap] using heq.symm)⟩

/-- Bijection between `DualDirichletVertex K m` and $m$-cells of `dualDirichletExtension K m`. -/
def dualDirichletExtensionCellEquiv (K : AbstractSimplicialComplex ι) {m : ℕ} (hm : 1 ≤ m) :
    DualDirichletVertex K m ≃ (dualDirichletExtension K m).RealizationCell m :=
  Equiv.ofBijective (dualExtensionCellMap K hm) (bijective_dualExtensionCellMap K hm)

@[simp] theorem dualDirichletExtensionCellEquiv_inl_val (K : AbstractSimplicialComplex ι) {m : ℕ}
    (hm : 1 ≤ m) (σ : K.RealizationCell m) :
    (dualDirichletExtensionCellEquiv K hm (Sum.inl σ)).1.1 =
      σ.1.1.map Function.Embedding.inl := by
  rw [dualDirichletExtensionCellEquiv, Equiv.ofBijective_apply]; rfl

@[simp] theorem dualDirichletExtensionCellEquiv_inr_val (K : AbstractSimplicialComplex ι) {m : ℕ}
    (hm : 1 ≤ m) (b : DualBorderFacet K m) :
    (dualDirichletExtensionCellEquiv K hm (Sum.inr b)).1.1 = dualBorderSimplex b := by
  rw [dualDirichletExtensionCellEquiv, Equiv.ofBijective_apply]; rfl

/-- For $1 \le m$, `dualDirichletExtension K m` of a simplicial $m$-complex is an $m$-complex. -/
theorem isSimplicialMComplex_dualDirichletExtension {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m) :
    IsSimplicialMComplex (dualDirichletExtension K m) m := by
  classical
  have _ : Finite ι := hK.finite_vertices
  obtain ⟨σ₀⟩ := hK.2.1
  refine ⟨Set.toFinite _, ⟨dualDirichletExtensionCellEquiv K hm (Sum.inl σ₀)⟩, ⟨fun c ↦ ?_⟩⟩
  have hc := c.2
  obtain ⟨_, ⟨σ, hσK, hsub⟩ | ⟨b, hsub⟩⟩ := mem_dualDirichletExtension_iff.mp c.1.2
  · have h1 := (Finset.card_le_card hsub).trans_eq (Finset.card_map _)
    have h2 := (isSimplicialMComplex_iff_precomplex.mp hK).2.2 σ hσK; omega
  · have h1 := (Finset.card_le_card hsub).trans_eq (card_dualBorderSimplex hm b); omega

private theorem dualExtension_incident_cases {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) {s τ : Finset (ι ⊕ DualBorderFacet K m)}
    (hτ : τ ∈ (dualDirichletExtension K m).toPreAbstractSimplicialComplex.incidentFacets m s) :
    (∃ σ : K.RealizationCell m, τ = σ.1.1.map Function.Embedding.inl ∧ s ⊆ τ) ∨
      (∃ b' : DualBorderFacet K m, τ = dualBorderSimplex b' ∧ s ⊆ τ) := by
  obtain ⟨hτ_mem, hρτ, hτ_card⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hτ
  obtain ⟨σ | b', hv⟩ := (dualDirichletExtensionCellEquiv K hm).surjective ⟨⟨τ, hτ_mem⟩, hτ_card⟩
  · exact Or.inl ⟨σ, (congrArg (·.1.1) hv).symm.trans rfl, hρτ⟩
  · exact Or.inr ⟨b', (congrArg (·.1.1) hv).symm.trans rfl, hρτ⟩

/-- For $1 \le m$, `dualDirichletExtension K m` of a non-branching complex is non-branching. -/
theorem isNonBranching_dualDirichletExtension {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hnb : IsNonBranching K m) :
    IsNonBranching (dualDirichletExtension K m) m := by
  classical
  intro ρ hρ
  obtain ⟨hρ_mem, hρ_card⟩ := PreAbstractSimplicialComplex.isRidge_iff.mp hρ
  change ρ ∈ dualDirichletExtension K m at hρ_mem
  by_cases hinr : ∃ b : DualBorderFacet K m, Sum.inr b ∈ ρ
  · obtain ⟨b, hbρ⟩ := hinr
    have hsub : (dualDirichletExtension K m).toPreAbstractSimplicialComplex.incidentFacets m ρ ⊆
        {dualBorderSimplex b} := fun τ hτ ↦ by
      rcases dualExtension_incident_cases hm hτ with ⟨σ, hτ_eq, hρτ⟩ | ⟨b', hτ_eq, hρτ⟩
      · have hmem : Sum.inr b ∈ σ.1.1.map Function.Embedding.inl := hτ_eq ▸ hρτ hbρ
        simp at hmem
      · rcases mem_dualBorderSimplex_iff.mp (hτ_eq ▸ hρτ hbρ) with heq | ⟨_, _, ⟨⟩⟩
        rw [Set.mem_singleton_iff, hτ_eq, Sum.inr.inj heq]
    exact (Set.encard_mono hsub).trans (by simp)
  · push Not at hinr
    have hsub_inl : ∃ s ∈ K, s.card = m ∧ s.map Function.Embedding.inl = ρ := by
      obtain ⟨_, ⟨σ, hσK, hsub⟩ | ⟨b, hsub⟩⟩ := mem_dualDirichletExtension_iff.mp hρ_mem
      · obtain ⟨s, hsσ, hmap⟩ := subset_inl_extract hsub
        have hsc : s.card = m := by rwa [← hmap, Finset.card_map] at hρ_card
        exact ⟨s, (K.isRelLowerSet_faces hσK).2 hsσ (Finset.card_pos.mp (by omega)), hsc, hmap⟩
      · have hsub' : ρ ⊆ b.1.1.1.map Function.Embedding.inl := fun x hx ↦ by
          rcases mem_dualBorderSimplex_iff.mp (hsub hx) with rfl | ⟨v, hv, rfl⟩
          · exact (hinr b hx).elim
          · exact Finset.mem_map_of_mem _ hv
        obtain ⟨s, hsb, hmap⟩ := subset_inl_extract hsub'
        have hsc : s.card = m := by rwa [← hmap, Finset.card_map] at hρ_card
        exact ⟨s, (K.isRelLowerSet_faces b.1.1.2).2 hsb (Finset.card_pos.mp (by omega)), hsc, hmap⟩
    obtain ⟨s, hsK, hscard, rfl⟩ := hsub_inl
    have hs_ridge := PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hsK, hscard⟩
    by_cases hbdry : IsBoundaryFace K m s
    · obtain ⟨σ₀, _, huniq⟩ := exists_unique_cell_of_isBoundaryFace hbdry
      let b₀ : DualBorderFacet K m := ⟨⟨⟨s, hsK⟩, by dsimp; omega⟩, hbdry⟩
      have hsub : (dualDirichletExtension K m).toPreAbstractSimplicialComplex.incidentFacets m
          (s.map Function.Embedding.inl) ⊆
          {σ₀.1.1.map Function.Embedding.inl, dualBorderSimplex b₀} := fun τ hτ ↦ by
        rcases dualExtension_incident_cases hm hτ with ⟨σ, hτ_eq, hρτ⟩ | ⟨b', hτ_eq, hρτ⟩
        · rw [hτ_eq, huniq σ (Finset.map_subset_map.mp (hτ_eq ▸ hρτ))]; exact Set.mem_insert _ _
        · have hs_eq := eq_borderFacet_of_map_subset_dualBorderSimplex hm hscard (hτ_eq ▸ hρτ)
          rw [hτ_eq, (Subtype.ext (RealizationCell.ext hs_eq.symm) : b' = b₀)]
          exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
      exact (Set.encard_mono hsub).trans ((Set.encard_insert_le _ _).trans
        (by rw [Set.encard_singleton]; decide))
    · have hsub : (dualDirichletExtension K m).toPreAbstractSimplicialComplex.incidentFacets m
          (s.map Function.Embedding.inl) ⊆ (·.map Function.Embedding.inl) ''
            K.toPreAbstractSimplicialComplex.incidentFacets m s := fun τ hτ ↦ by
        rcases dualExtension_incident_cases hm hτ with ⟨σ, hτ_eq, hρτ⟩ | ⟨b', hτ_eq, hρτ⟩
        · exact ⟨σ.1.1, PreAbstractSimplicialComplex.mem_incidentFacets_iff.mpr
            ⟨σ.1.2, Finset.map_subset_map.mp (hτ_eq ▸ hρτ), σ.2⟩, hτ_eq.symm⟩
        · exact (hbdry (eq_borderFacet_of_map_subset_dualBorderSimplex hm hscard (hτ_eq ▸ hρτ) ▸
            b'.2)).elim
      exact (Set.encard_mono hsub).trans ((Set.encard_image_le _ _).trans (hnb hs_ridge))

private theorem dualDirichletGraph_adj_inl_inr_iff_lowerAdjacent
    (K : AbstractSimplicialComplex ι) {m : ℕ} (hm : 1 ≤ m) (σ : K.RealizationCell m)
    (b : DualBorderFacet K m) :
    (dualDirichletGraph K m).Adj (Sum.inl σ) (Sum.inr b) ↔
      LowerAdjacent (dualDirichletExtension K m)
        (dualDirichletExtensionCellEquiv K hm (Sum.inl σ))
        (dualDirichletExtensionCellEquiv K hm (Sum.inr b)) := by
  classical
  rw [dualDirichletGraph_adj_inl_inr, lowerAdjacent_iff]
  refine ⟨fun hsub ↦ ?_, fun ⟨_, ρ', _, hρ'c, hσ, hb⟩ ↦ ?_⟩
  · have hne : dualDirichletExtensionCellEquiv K hm (Sum.inl σ) ≠
        dualDirichletExtensionCellEquiv K hm (Sum.inr b) := fun h ↦ by
      cases (dualDirichletExtensionCellEquiv K hm).injective h
    refine ⟨hne, b.1.1.1.map Function.Embedding.inl, mem_dualDirichletExtension_iff.mpr
      ⟨Finset.card_pos.mp (by rw [Finset.card_map, b.1.2]; omega),
        Or.inl ⟨b.1.1.1, b.1.1.2, Finset.Subset.rfl⟩⟩, by rw [Finset.card_map, b.1.2]; omega,
      Finset.map_subset_map.mpr hsub, ?_⟩
    rw [dualDirichletExtensionCellEquiv_inr_val, dualBorderSimplex_def]
    exact fun _ hx ↦ Finset.mem_cons_of_mem hx
  · obtain ⟨ρ, hρσ, rfl⟩ := subset_inl_extract hσ
    have hρc : ρ.card = m := by rwa [Finset.card_map] at hρ'c
    exact eq_borderFacet_of_map_subset_dualBorderSimplex hm hρc hb ▸ hρσ

/-- Vertices of `dualDirichletGraph K m` ($1 \le m$) are adjacent iff their $m$-simplices in
`dualDirichletExtension K m` are `LowerAdjacent`. -/
theorem dualDirichletGraph_adj_iff_lowerAdjacent_dualDirichletExtension
    (K : AbstractSimplicialComplex ι) {m : ℕ} (hm : 1 ≤ m) (u v : DualDirichletVertex K m) :
    (dualDirichletGraph K m).Adj u v ↔
      LowerAdjacent (dualDirichletExtension K m)
        (dualDirichletExtensionCellEquiv K hm u)
        (dualDirichletExtensionCellEquiv K hm v) := by
  classical
  rcases u with σ | b₁ <;> rcases v with τ | b₂
  · rw [dualDirichletGraph_adj_inl_inl, lowerAdjacent_iff, lowerAdjacent_iff]
    refine and_congr (not_congr ⟨fun h ↦ by simp [h],
      fun h ↦ Sum.inl.inj ((dualDirichletExtensionCellEquiv K hm).injective h)⟩) ⟨?_, ?_⟩
    · rintro ⟨ρ, hρK, hρc, hσ, hτ⟩
      refine ⟨ρ.map Function.Embedding.inl, mem_dualDirichletExtension_iff.mpr
        ⟨Finset.card_pos.mp (by rw [Finset.card_map, hρc]; omega),
          Or.inl ⟨ρ, hρK, Finset.Subset.rfl⟩⟩, by rw [Finset.card_map, hρc],
        Finset.map_subset_map.mpr hσ, Finset.map_subset_map.mpr hτ⟩
    · rintro ⟨ρ', _, hρ'c, hσ, hτ⟩
      obtain ⟨ρ, hρσ, rfl⟩ := subset_inl_extract hσ
      have hρc : ρ.card = m := by rwa [Finset.card_map] at hρ'c
      exact ⟨ρ, (K.isRelLowerSet_faces σ.1.2).2 hρσ (Finset.card_pos.mp (by omega)), hρc, hρσ,
        Finset.map_subset_map.mp hτ⟩
  · exact dualDirichletGraph_adj_inl_inr_iff_lowerAdjacent K hm σ b₂
  · rw [SimpleGraph.adj_comm, dualDirichletGraph_adj_inl_inr_iff_lowerAdjacent K hm τ b₁]
    exact ⟨LowerAdjacent.symm, LowerAdjacent.symm⟩
  · simp only [dualDirichletGraph_adj_inr_inr, false_iff, lowerAdjacent_iff, not_and, not_exists]
    intro hne ρ' _ hρ'c hb₁ hb₂
    have hsub₁ : ρ' ⊆ b₁.1.1.1.map Function.Embedding.inl := fun x hx ↦ by
      rcases mem_dualBorderSimplex_iff.mp (hb₁ hx) with rfl | ⟨v, hv, rfl⟩
      · rcases mem_dualBorderSimplex_iff.mp (hb₂ hx) with heq | ⟨_, _, ⟨⟩⟩
        exact (hne (congrArg (dualDirichletExtensionCellEquiv K hm)
          (congrArg Sum.inr (Sum.inr.inj heq)))).elim
      · exact Finset.mem_map_of_mem _ hv
    obtain ⟨ρ, _, rfl⟩ := subset_inl_extract hsub₁
    have hρc : ρ.card = m := by rwa [Finset.card_map] at hρ'c
    exact hne (congrArg (dualDirichletExtensionCellEquiv K hm) (congrArg Sum.inr (Subtype.ext
      (RealizationCell.ext ((eq_borderFacet_of_map_subset_dualBorderSimplex hm hρc hb₁).symm.trans
        (eq_borderFacet_of_map_subset_dualBorderSimplex hm hρc hb₂))))))

/-- Every border vertex `Sum.inr b` in `dualDirichletGraph K m` has neighbor-set cardinality `1`. -/
theorem ncard_neighborSet_dualDirichletGraph_inr_eq (K : AbstractSimplicialComplex ι) {m : ℕ}
    (b : DualBorderFacet K m) :
    ((dualDirichletGraph K m).neighborSet (Sum.inr b)).ncard = 1 := by
  obtain ⟨σ₀, hbs₀, huniq⟩ := exists_unique_cell_of_isBoundaryFace b.2
  have hset : (dualDirichletGraph K m).neighborSet (Sum.inr b) = {Sum.inl σ₀} := by
    ext (σ | b') <;> simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    · exact ⟨fun h ↦ congrArg Sum.inl (huniq σ h), fun h ↦ Sum.inl.inj h ▸ hbs₀⟩
    · simp
  rw [hset, Set.ncard_singleton]

/-- On a non-branching complex ($1 \le m$), every `Sum.inl σ` has `m + 1` neighbors. -/
theorem ncard_neighborSet_dualDirichletGraph_inl_eq {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hnb : IsNonBranching K m) (σ : K.RealizationCell m) :
    ((dualDirichletGraph K m).neighborSet (Sum.inl σ)).ncard = m + 1 := by
  classical
  let N : Set (DualDirichletVertex K m) := (dualDirichletGraph K m).neighborSet (Sum.inl σ)
  let F : Set (Finset ι) := (σ.1.1.powersetCard m : Set (Finset ι))
  have hF_ncard : F.ncard = m + 1 := by
    rw [Set.ncard_coe_finset, Finset.card_powersetCard, σ.2, Nat.choose_succ_self_right]
  let φ : DualDirichletVertex K m → Finset ι
    | Sum.inl τ => σ.1.1 ∩ τ.1.1
    | Sum.inr b => b.1.1.1
  have hinj_φ : Set.InjOn φ N := by
    rintro (τ₁ | b₁) hw₁ (τ₂ | b₂) hw₂ heq
    · obtain ⟨_, ρ₁, hρ₁K, hρ₁c, hσ₁, hτ₁⟩ := lowerAdjacent_iff.mp hw₁
      have hτ₂ : ρ₁ ⊆ τ₂.1.1 := by
        rw [LowerAdjacent.eq_inter hw₁ hρ₁c hσ₁ hτ₁]
        exact (heq.trans_subset Finset.inter_subset_right : φ (Sum.inl τ₁) ⊆ τ₂.1.1)
      rcases eq_or_eq_of_isNonBranching hnb hρ₁K hρ₁c hw₁.1 hσ₁ hτ₁ τ₂ hτ₂ with h0 | h1
      · exact (hw₂.1 h0.symm).elim
      · exact congrArg Sum.inl h1.symm
    · exact (hw₁.1 (eq_of_isBoundaryFace b₂.2 hw₂
        (heq.symm.trans_subset Finset.inter_subset_right : φ (Sum.inr b₂) ⊆ τ₁.1.1))).elim
    · exact (hw₂.1 (eq_of_isBoundaryFace b₁.2 hw₁
        (heq.trans_subset Finset.inter_subset_right : φ (Sum.inr b₁) ⊆ τ₂.1.1))).elim
    · exact congrArg Sum.inr (Subtype.ext (RealizationCell.ext heq))
  have himg_φ : φ '' N = F := by
    ext s; simp only [Set.mem_image, F, Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨?_, fun ⟨hsσ, hsc⟩ ↦ ?_⟩
    · rintro ⟨τ | b, hw, rfl⟩
      · obtain ⟨_, ρ, _, hρc, hσ, hτ⟩ := lowerAdjacent_iff.mp hw
        change σ.1.1 ∩ τ.1.1 ⊆ σ.1.1 ∧ (σ.1.1 ∩ τ.1.1).card = m
        exact ⟨Finset.inter_subset_left, by rw [← LowerAdjacent.eq_inter hw hρc hσ hτ, hρc]⟩
      · change b.1.1.1 ⊆ σ.1.1 ∧ b.1.1.1.card = m; exact ⟨hw, by have := b.1.2; omega⟩
    · rcases isBoundaryFace_or_exists_lowerAdjacent hm hnb hsσ hsc with ⟨hsK, hbdry⟩ | ⟨τ, hadj, h⟩
      · exact ⟨Sum.inr ⟨⟨⟨s, hsK⟩, by dsimp; omega⟩, hbdry⟩, hsσ, rfl⟩
      · exact ⟨Sum.inl τ, hadj, h⟩
  rw [← hF_ncard, ← himg_φ, hinj_φ.ncard_image]

/-- Neighbor-set cardinality bound on `dualDirichletGraph K m` for non-branching complexes. -/
theorem ncard_neighborSet_dualDirichletGraph_le {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hnb : IsNonBranching K m) (v : DualDirichletVertex K m) :
    ((dualDirichletGraph K m).neighborSet v).ncard ≤ m + 1 := by
  rcases v with σ | b
  · exact (ncard_neighborSet_dualDirichletGraph_inl_eq hm hnb σ).le
  · rw [ncard_neighborSet_dualDirichletGraph_inr_eq K b]; omega

/-- Degree bound on `dualDirichletGraph K m` (`SimpleGraph.degree` form) for $1 \le m$. -/
theorem degree_dualDirichletGraph_le {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hnb : IsNonBranching K m)
    [Fintype (DualDirichletVertex K m)] [DecidableRel (dualDirichletGraph K m).Adj]
    (v : DualDirichletVertex K m) :
    (dualDirichletGraph K m).degree v ≤ m + 1 := by
  rw [← SimpleGraph.ncard_neighborSet]; exact ncard_neighborSet_dualDirichletGraph_le hm hnb v

end DualDirichletGraph

/-! ### 2. Equality of Cheeger numbers $h_m(X) = h_S(G)$ regardless of orientability -/

section CheegerEquality

variable {ι : Type u}

private def dualPairSharedFinset (K : AbstractSimplicialComplex ι) (m : ℕ) :
    DualDirichletVertex K m → DualDirichletVertex K m → Finset ι := by
  classical
  exact fun u v ↦ match u, v with
    | Sum.inl σ, Sum.inl τ => σ.1.1 ∩ τ.1.1
    | Sum.inl _, Sum.inr b => b.1.1.1
    | Sum.inr b, Sum.inl _ => b.1.1.1
    | Sum.inr b₁, Sum.inr b₂ => b₁.1.1.1 ∩ b₂.1.1.1

private theorem dualPairSharedFinset_symm (K : AbstractSimplicialComplex ι) (m : ℕ)
    (u v : DualDirichletVertex K m) :
    dualPairSharedFinset K m u v = dualPairSharedFinset K m v u := by
  classical
  rcases u with σ | b₁ <;> rcases v with τ | b₂ <;> simp [dualPairSharedFinset, Finset.inter_comm]

private theorem dualPairSharedFinset_mem_and_card {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) {u v : DualDirichletVertex K m} (hadj : (dualDirichletGraph K m).Adj u v) :
    dualPairSharedFinset K m u v ∈ K ∧ (dualPairSharedFinset K m u v).card = (m - 1) + 1 := by
  classical
  rcases u with σ | b <;> rcases v with τ | c
  · obtain ⟨_, ρ, hρK, hρc, hσ, hτ⟩ := lowerAdjacent_iff.mp hadj
    have heq := LowerAdjacent.eq_inter hadj hρc hσ hτ
    change σ.1.1 ∩ τ.1.1 ∈ K ∧ (σ.1.1 ∩ τ.1.1).card = (m - 1) + 1
    exact ⟨heq ▸ hρK, by rw [← heq, hρc]; omega⟩
  · exact ⟨c.1.1.2, c.1.2⟩
  · exact ⟨b.1.1.2, b.1.2⟩
  · exact hadj.elim

/-- Shared $(m - 1)$-cell of $K$ associated to an edge of `dualDirichletGraph K m` ($1 \le m$). -/
def dualEdgeSharedCell (K : AbstractSimplicialComplex ι) {m : ℕ} (hm : 1 ≤ m)
    (e : (dualDirichletGraph K m).edgeSet) : K.RealizationCell (m - 1) := by
  refine ⟨⟨Sym2.lift ⟨dualPairSharedFinset K m, dualPairSharedFinset_symm K m⟩ e.1, ?_⟩, ?_⟩
  · obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with | _ u v =>
      exact (dualPairSharedFinset_mem_and_card hm ((dualDirichletGraph K m).mem_edgeSet.mp he)).1
  · obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with | _ u v =>
      exact (dualPairSharedFinset_mem_and_card hm ((dualDirichletGraph K m).mem_edgeSet.mp he)).2

theorem dualEdgeSharedCell_inl_inl_subset_left {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) {σ τ : K.RealizationCell m}
    (he : s(Sum.inl σ, Sum.inl τ) ∈ (dualDirichletGraph K m).edgeSet) :
    (dualEdgeSharedCell K hm ⟨s(Sum.inl σ, Sum.inl τ), he⟩).1.1 ⊆ σ.1.1 := by
  classical
  change σ.1.1 ∩ τ.1.1 ⊆ σ.1.1
  exact Finset.inter_subset_left

theorem dualEdgeSharedCell_inl_inl_subset_right {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) {σ τ : K.RealizationCell m}
    (he : s(Sum.inl σ, Sum.inl τ) ∈ (dualDirichletGraph K m).edgeSet) :
    (dualEdgeSharedCell K hm ⟨s(Sum.inl σ, Sum.inl τ), he⟩).1.1 ⊆ τ.1.1 := by
  classical
  change σ.1.1 ∩ τ.1.1 ⊆ τ.1.1
  exact Finset.inter_subset_right

@[simp]
theorem dualEdgeSharedCell_inl_inr {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    {σ : K.RealizationCell m} {b : DualBorderFacet K m}
    (he : s(Sum.inl σ, Sum.inr b) ∈ (dualDirichletGraph K m).edgeSet) :
    dualEdgeSharedCell K hm ⟨s(Sum.inl σ, Sum.inr b), he⟩ = b.1 := RealizationCell.ext rfl

private theorem dualEdgeSharedCell_inr_inl {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    {b : DualBorderFacet K m} {σ : K.RealizationCell m}
    (he : s(Sum.inr b, Sum.inl σ) ∈ (dualDirichletGraph K m).edgeSet) :
    dualEdgeSharedCell K hm ⟨s(Sum.inr b, Sum.inl σ), he⟩ = b.1 := RealizationCell.ext rfl

private theorem dualEdgeSharedCell_cases {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    {ρ : K.RealizationCell (m - 1)} (x y : DualDirichletVertex K m)
    (hxy : s(x, y) ∈ (dualDirichletGraph K m).edgeSet)
    (hρ : dualEdgeSharedCell K hm ⟨s(x, y), hxy⟩ = ρ) :
    (∃ σ τ : K.RealizationCell m, s(x, y) = s(Sum.inl σ, Sum.inl τ) ∧
      LowerAdjacent K σ τ ∧ ρ.1.1 ⊆ σ.1.1 ∧ ρ.1.1 ⊆ τ.1.1) ∨
    (∃ (σ : K.RealizationCell m) (b : DualBorderFacet K m),
      s(x, y) = s(Sum.inl σ, Sum.inr b) ∧ b.1 = ρ ∧ ρ.1.1 ⊆ σ.1.1) := by
  have hadj := (dualDirichletGraph K m).mem_edgeSet.mp hxy
  rcases x with σ | b <;> rcases y with τ | c
  · exact Or.inl ⟨σ, τ, rfl, hadj, hρ ▸ dualEdgeSharedCell_inl_inl_subset_left hm hxy,
      hρ ▸ dualEdgeSharedCell_inl_inl_subset_right hm hxy⟩
  · have hc : c.1 = ρ := (dualEdgeSharedCell_inl_inr hm hxy).symm.trans hρ
    exact Or.inr ⟨σ, c, rfl, hc, hc ▸ hadj⟩
  · have hb : b.1 = ρ := (dualEdgeSharedCell_inr_inl hm hxy).symm.trans hρ
    exact Or.inr ⟨τ, b, Sym2.eq_swap, hb, hb ▸ hadj⟩
  · exact hadj.elim

/-- On a non-branching complex ($1 \le m$), `dualEdgeSharedCell K hm` is injective. -/
theorem dualEdgeSharedCell_injective {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hnb : IsNonBranching K m) : Function.Injective (dualEdgeSharedCell K hm) := by
  rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcell
  apply Subtype.ext; change e₁ = e₂
  induction e₁ using Sym2.ind with | _ u₁ v₁ => induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  let ρ := dualEdgeSharedCell K hm ⟨s(u₁, v₁), he₁⟩
  have hρ_card : ρ.1.1.card = m := by have := ρ.2; omega
  rcases dualEdgeSharedCell_cases hm u₁ v₁ he₁ rfl with
      ⟨σ₁, τ₁, heq₁, hl₁, hσ₁, hτ₁⟩ | ⟨σ₁, b₁, heq₁, hb₁, hσ₁⟩ <;>
    rcases dualEdgeSharedCell_cases hm u₂ v₂ he₂ hcell.symm with
      ⟨σ₂, τ₂, heq₂, hl₂, hσ₂, hτ₂⟩ | ⟨σ₂, b₂, heq₂, hb₂, hσ₂⟩
  · rw [heq₁, heq₂]
    rcases eq_or_eq_of_isNonBranching hnb ρ.1.2 hρ_card hl₁.1 hσ₁ hτ₁ σ₂ hσ₂ with rfl | rfl <;>
      rcases eq_or_eq_of_isNonBranching hnb ρ.1.2 hρ_card hl₁.1 hσ₁ hτ₁ τ₂ hτ₂ with rfl | rfl
    · exact (hl₂.1 rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hl₂.1 rfl).elim
  · exact (hl₁.1 (eq_of_isBoundaryFace b₂.2 (hb₂.symm ▸ hσ₁) (hb₂.symm ▸ hτ₁))).elim
  · exact (hl₂.1 (eq_of_isBoundaryFace b₁.2 (hb₁.symm ▸ hσ₂) (hb₁.symm ▸ hτ₂))).elim
  · rw [heq₁, heq₂]
    obtain rfl : b₁ = b₂ := Subtype.ext (hb₁.trans hb₂.symm)
    have hσ_eq : σ₁ = σ₂ := eq_of_isBoundaryFace b₁.2 (hb₁ ▸ hσ₁) (hb₁ ▸ hσ₂); rw [hσ_eq]

/-- Range of `dualEdgeSharedCell K hm` on a non-branching complex ($1 \le m$). -/
theorem mem_range_dualEdgeSharedCell_iff {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hnb : IsNonBranching K m) {ρ : K.RealizationCell (m - 1)} :
    ρ ∈ Set.range (dualEdgeSharedCell K hm) ↔ ∃ σ : K.RealizationCell m, ρ.1.1 ⊆ σ.1.1 := by
  classical
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩; induction e using Sym2.ind with | _ u v =>
    rcases dualEdgeSharedCell_cases hm u v he rfl with
        ⟨σ, _, _, _, hρσ, _⟩ | ⟨σ, _, _, _, hρσ⟩ <;> exact ⟨σ, hρσ⟩
  · rintro ⟨σ, hρσ⟩; have hρc : ρ.1.1.card = m := by have := ρ.2; omega
    rcases isBoundaryFace_or_exists_lowerAdjacent hm hnb hρσ hρc with ⟨_, hbdry⟩ | ⟨τ, hadj, hint⟩
    · have he : s(Sum.inl σ, Sum.inr ⟨ρ, hbdry⟩) ∈ (dualDirichletGraph K m).edgeSet :=
        (dualDirichletGraph K m).mem_edgeSet.mpr hρσ
      exact ⟨⟨_, he⟩, dualEdgeSharedCell_inl_inr hm he⟩
    · have he : s(Sum.inl σ, Sum.inl τ) ∈ (dualDirichletGraph K m).edgeSet :=
        (dualDirichletGraph K m).mem_edgeSet.mpr hadj
      exact ⟨⟨_, he⟩, RealizationCell.ext hint⟩

private theorem zmod2_add_ne_zero_iff_ne : ∀ a b : ZMod 2, a + b ≠ 0 ↔ (a ≠ 0 ↔ b = 0) := by
  decide

private theorem boundary_apply_of_subset {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    (R : Type*) [CommRing R] {n : ℕ} [Finite (K.RealizationCell (n + 1))]
    (ϕ : TauCeti.OrderedSimplicialChain K R (n + 1)) (ρ : K.RealizationCell n)
    (S : Finset (K.RealizationCell (n + 1)))
    (hS : ∀ η : K.RealizationCell (n + 1), ρ.1.1 ⊆ η.1.1 → η ∈ S) :
    TauCeti.OrderedSimplicialChain.boundary R n ϕ ρ =
      ∑ σ ∈ S, ϕ σ * (K.outBoundary ℤ (n + 1) (Finsupp.single σ 1) ρ : R) := by
  classical
  let _ := Fintype.ofFinite (K.RealizationCell (n + 1))
  have hmap := congrArg (TauCeti.OrderedSimplicialChain.boundary R n · ρ)
    (show (∑ η : K.RealizationCell (n + 1), ϕ η • Finsupp.single η (1 : R)) = ϕ by ext η; simp).symm
  rw [map_sum, Finsupp.finsetSum_apply] at hmap
  rw [hmap, ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [(TauCeti.OrderedSimplicialChain.boundary R n).map_smul, Finsupp.smul_apply, smul_eq_mul,
      K.outBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single_one,
      TauCeti.OrderedSimplicialChain.boundary_single_one]
    by_cases hsub : ρ.1.1 ⊆ σ.1.1
    · obtain ⟨j, hj⟩ := (σ.exists_face_eq_iff_subset ρ).mpr hsub
      rw [← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; push_cast; rfl
    · rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R σ ρ hsub,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ σ ρ hsub,
        Int.cast_zero]
  · intro η _ hηS
    rw [(TauCeti.OrderedSimplicialChain.boundary R n).map_smul,
      TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R η ρ
        fun hsub ↦ hηS (hS η hsub), smul_zero]

private theorem zmod2_outBoundary_single_one {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    {n : ℕ} (σ : K.RealizationCell (n + 1)) {ρ : K.RealizationCell n} (hsub : ρ.1.1 ⊆ σ.1.1) :
    (K.outBoundary ℤ (n + 1) (Finsupp.single σ 1) ρ : ZMod 2) = 1 := by
  obtain ⟨j, hj⟩ := (σ.exists_face_eq_iff_subset ρ).mpr hsub
  rw [K.outBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single_one, ← hj,
    TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, Int.cast_pow, Int.cast_neg,
    Int.cast_one, show (-1 : ZMod 2) = 1 from by decide, one_pow]

private theorem boundary_zmod2_apply_of_only {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    {n : ℕ} [Finite (K.RealizationCell (n + 1))]
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) (n + 1)) (ρ : K.RealizationCell n)
    {σ₁ σ₂ : K.RealizationCell (n + 1)} (hne : σ₁ ≠ σ₂) (hρ₁ : ρ.1.1 ⊆ σ₁.1.1)
    (hρ₂ : ρ.1.1 ⊆ σ₂.1.1)
    (honly : ∀ η : K.RealizationCell (n + 1), ρ.1.1 ⊆ η.1.1 → η = σ₁ ∨ η = σ₂) :
    TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ ρ = ϕ σ₁ + ϕ σ₂ := by
  classical
  rw [boundary_apply_of_subset (ZMod 2) ϕ ρ {σ₁, σ₂} fun η h ↦ by simpa using honly η h,
    Finset.sum_pair hne, zmod2_outBoundary_single_one σ₁ hρ₁, zmod2_outBoundary_single_one σ₂ hρ₂,
    mul_one, mul_one]

private theorem boundary_zmod2_apply_of_unique {K : AbstractSimplicialComplex ι} [LinearOrder ι]
    {n : ℕ} [Finite (K.RealizationCell (n + 1))]
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) (n + 1)) (ρ : K.RealizationCell n)
    {σ₀ : K.RealizationCell (n + 1)} (hρ₀ : ρ.1.1 ⊆ σ₀.1.1)
    (honly : ∀ η : K.RealizationCell (n + 1), ρ.1.1 ⊆ η.1.1 → η = σ₀) :
    TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ ρ = ϕ σ₀ := by
  classical
  rw [boundary_apply_of_subset (ZMod 2) ϕ ρ {σ₀} fun η h ↦ by simpa using honly η h,
    Finset.sum_singleton, zmod2_outBoundary_single_one σ₀ hρ₀, mul_one]

/-- Equality of top-dimensional Cheeger numbers regardless of orientability (Appendix A, line 658):
for every non-branching simplicial $m$-complex $K$ with $1 \le m$, $h_m(K) = h_S(G)$, where $G$ is
`dualDirichletGraph K m` and $S$ is `dualBorderSet K m`. -/
theorem boundaryCheeger_top_eq_dirichletGraphCheeger [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hm : 1 ≤ m)
    (hK : IsSimplicialMComplex K m) (hnb : IsNonBranching K m) :
    boundaryCheeger K m = dirichletGraphCheeger (dualDirichletGraph K m) (dualBorderSet K m) := by
  classical
  cases m with
  | zero => omega
  | succ n =>
    have _ : Finite (TauCeti.SetLike.Face K) := hK.finite_face
    let _ := Fintype.ofFinite (K.RealizationCell (n + 1))
    let G := dualDirichletGraph K (n + 1); let S := dualBorderSet K (n + 1)
    have hcorr : ∀ (A : Set (DualDirichletVertex K (n + 1)))
        (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) (n + 1)),
        Disjoint A S → (∀ σ, ϕ σ ≠ 0 ↔ Sum.inl σ ∈ A) → A.ncard = chainHammingNorm ϕ ∧
          (dirichletEdgeBoundary G A).ncard =
            prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) (n + 1) ϕ) := by
      intro A ϕ hdisj hiff
      have hA_eq : Sum.inl '' (ϕ.support : Set (K.RealizationCell (n + 1))) = A := by
        ext (σ | b); · simp [hiff σ]
        · simpa using Set.disjoint_right.mp hdisj (inr_mem_dualBorderSet b)
      refine ⟨by rw [← hA_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
        Set.ncard_coe_finset, chainHammingNorm_def], ?_⟩
      let EA : Set G.edgeSet := {e : G.edgeSet | e.1 ∈ dirichletEdgeBoundary G A}
      have himg : Subtype.val '' EA = dirichletEdgeBoundary G A := Set.ext fun e ↦
        ⟨fun ⟨_, h, heq⟩ ↦ heq ▸ h, fun h ↦ ⟨⟨e, (dirichletEdgeBoundary_def G A ▸ h).1⟩, h, rfl⟩⟩
      have hEA_ncard : (dirichletEdgeBoundary G A).ncard = EA.ncard :=
        himg ▸ Set.ncard_image_of_injective EA Subtype.val_injective
      have hiff_edge : ∀ e : G.edgeSet, e ∈ EA ↔ dualEdgeSharedCell K hm e ∈
            (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support := by
        rintro ⟨e_val, he⟩; induction e_val using Sym2.ind with | _ u v =>
        have hadj := G.mem_edgeSet.mp he
        change s(u, v) ∈ dirichletEdgeBoundary G A ↔ _
        rw [mk_mem_dirichletEdgeBoundary_iff, and_iff_right hadj, Finsupp.mem_support_iff]
        let ρ := dualEdgeSharedCell K hm ⟨s(u, v), he⟩
        have hbd : ∀ (σ : K.RealizationCell (n + 1)) (b : DualBorderFacet K (n + 1)),
            b.1.1.1 ⊆ σ.1.1 → ρ = b.1 → ((Sum.inl σ ∈ A ↔ Sum.inr b ∉ A) ↔
              TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ ρ ≠ 0) := by
          intro σ b hsub hρb
          have hb_not : Sum.inr b ∉ A := Set.disjoint_right.mp hdisj (inr_mem_dualBorderSet b)
          rw [hρb, boundary_zmod2_apply_of_unique ϕ b.1 hsub
            (fun _ hs ↦ eq_of_isBoundaryFace b.2 hs hsub), hiff σ]
          exact ⟨fun h ↦ h.mpr hb_not, fun h ↦ ⟨fun _ ↦ hb_not, fun _ ↦ h⟩⟩
        rcases u with σ | b <;> rcases v with τ | c
        · have hρσ := dualEdgeSharedCell_inl_inl_subset_left hm he
          have hρτ := dualEdgeSharedCell_inl_inl_subset_right hm he
          rw [boundary_zmod2_apply_of_only ϕ ρ hadj.1 hρσ hρτ
            (eq_or_eq_of_isNonBranching hnb ρ.1.2 ρ.2 hadj.1 hρσ hρτ),
            zmod2_add_ne_zero_iff_ne, hiff σ, ← not_iff_not.mpr (hiff τ), not_not]
        · exact hbd σ c hadj (dualEdgeSharedCell_inl_inr hm he)
        · rw [iff_comm]; have h' := hbd τ b hadj (dualEdgeSharedCell_inr_inl hm he); tauto
        · exact hadj.elim
      have himg_EA : dualEdgeSharedCell K hm '' EA =
          ((TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support :
            Set (K.RealizationCell n)) := by
        ext ρ; simp only [Set.mem_image, Finset.mem_coe]
        refine ⟨fun ⟨e, heEA, heq⟩ ↦ heq ▸ (hiff_edge e).mp heEA, fun hρ_supp ↦ ?_⟩
        have hex : ∃ σ : K.RealizationCell (n + 1), ρ.1.1 ⊆ σ.1.1 := by
          by_contra! hno
          exact Finsupp.mem_support_iff.mp hρ_supp (by
            rw [boundary_apply_of_subset (ZMod 2) ϕ ρ ∅ fun η h ↦ (hno η h).elim,
              Finset.sum_empty])
        obtain ⟨e, rfl⟩ := (mem_range_dualEdgeSharedCell_iff hm hnb).mpr hex
        exact ⟨e, (hiff_edge e).mpr hρ_supp, rfl⟩
      rw [hEA_ncard, ← Set.ncard_image_of_injective EA (dualEdgeSharedCell_injective hm hnb),
        himg_EA, Set.ncard_coe_finset, prevChainHammingNorm_def]; rfl
    rw [boundaryCheeger_top_eq hK, dirichletGraphCheeger_def]
    congr 1; ext r; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨ϕ, hϕ0, rfl⟩
      let A : Set (DualDirichletVertex K (n + 1)) :=
        Sum.inl '' (ϕ.support : Set (K.RealizationCell (n + 1)))
      have hdisj : Disjoint A S :=
        Set.disjoint_left.mpr fun _ ⟨σ, _, heq⟩ hvS ↦ inl_notMem_dualBorderSet σ (heq ▸ hvS)
      obtain ⟨σ, hσ⟩ := Finsupp.support_nonempty_iff.mpr hϕ0
      obtain ⟨hc1, hc2⟩ := hcorr A ϕ hdisj fun σ ↦ by simp [A]
      exact ⟨A, ⟨⟨Sum.inl σ, σ, hσ, rfl⟩, hdisj⟩, by rw [hc1, hc2]⟩
    · rintro ⟨A, ⟨hA_ne, hdisj⟩, rfl⟩
      let ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) (n + 1) :=
        Finsupp.equivFunOnFinite.symm fun σ ↦ if Sum.inl σ ∈ A then 1 else 0
      have hiff : ∀ σ, ϕ σ ≠ 0 ↔ Sum.inl σ ∈ A := fun σ ↦ by
        change (if Sum.inl σ ∈ A then (1 : ZMod 2) else 0) ≠ 0 ↔ Sum.inl σ ∈ A
        by_cases h : Sum.inl σ ∈ A <;> simp [h]
      have hϕ0 : ϕ ≠ 0 := by
        obtain ⟨σ | b, hvA⟩ := hA_ne
        · exact fun h0 ↦ (hiff σ).mpr hvA (by rw [h0]; rfl)
        · exact (Set.disjoint_right.mp hdisj (inr_mem_dualBorderSet b) hvA).elim
      obtain ⟨hc1, hc2⟩ := hcorr A ϕ hdisj hiff
      exact ⟨ϕ, hϕ0, by rw [hc1, hc2]⟩

end CheegerEquality

/-! ### 3. Signed Laplacian intertwining, orientability, and reduction to Fan Chung -/

section DualCoordIsometry

variable {ι : Type u}

private theorem int_abs_eq_one_iff {z : ℤ} : |z| = 1 ↔ z = 1 ∨ z = -1 := by
  rw [← Int.natCast_natAbs, Nat.cast_eq_one, Int.natAbs_eq_iff, Nat.cast_one]

private theorem int_cast_sq_of_abs_eq_one {z : ℤ} (hz : |z| = 1) : ((z : ℝ) ^ 2) = 1 := by
  rcases int_abs_eq_one_iff.mp hz with rfl | rfl <;> norm_num

/-- Signed coordinate isometric linear equivalence
$C_m(K; \mathbb{R}) \simeq_{\mathbb{R}} C_S^0(G; \mathbb{R})$ induced by $\pm 1$ orientations. -/
def dualCoordEquiv (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (m : ℕ)
    (ε : K.RealizationCell m → ℤ) (hε : ∀ σ, |ε σ| = 1) :
    K.HilbertChain m ≃ₗᵢ[ℝ]
      DirichletCochain0 (DualDirichletVertex K m) (dualBorderSet K m) where
  toFun f :=
    let _ := Fintype.ofFinite {v : DualDirichletVertex K m // v ∉ dualBorderSet K m}
    ⟨fun u ↦ (ε ((dualInteriorEquiv K m).symm u) : ℝ) * f ((dualInteriorEquiv K m).symm u),
      Memℓp.all _⟩
  invFun g :=
    let _ := Fintype.ofFinite (K.RealizationCell m)
    ⟨fun σ ↦ (ε σ : ℝ) * g (dualInteriorEquiv K m σ), Memℓp.all _⟩
  left_inv f := by
    ext σ; change (ε σ : ℝ) * ((ε σ : ℝ) * f σ) = f σ
    rw [← mul_assoc, ← sq, int_cast_sq_of_abs_eq_one (hε σ), one_mul]
  right_inv g := by
    ext ⟨σ | b, hu⟩
    · change (ε σ : ℝ) * ((ε σ : ℝ) * g ⟨Sum.inl σ, hu⟩) = g ⟨Sum.inl σ, hu⟩
      rw [← mul_assoc, ← sq, int_cast_sq_of_abs_eq_one (hε σ), one_mul]
    · exact (hu (inr_mem_dualBorderSet b)).elim
  map_add' f₁ f₂ := by
    ext u; change (ε ((dualInteriorEquiv K m).symm u) : ℝ) *
        (f₁ + f₂) ((dualInteriorEquiv K m).symm u) =
      (ε ((dualInteriorEquiv K m).symm u) : ℝ) * f₁ ((dualInteriorEquiv K m).symm u) +
        (ε ((dualInteriorEquiv K m).symm u) : ℝ) * f₂ ((dualInteriorEquiv K m).symm u)
    simp only [lp.coeFn_add, Pi.add_apply]; ring
  map_smul' r f := by
    ext u; change (ε ((dualInteriorEquiv K m).symm u) : ℝ) *
        (r • f) ((dualInteriorEquiv K m).symm u) =
      r * ((ε ((dualInteriorEquiv K m).symm u) : ℝ) * f ((dualInteriorEquiv K m).symm u))
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
  norm_map' f := by
    let _ := Fintype.ofFinite (K.RealizationCell m)
    let _ := Fintype.ofFinite {v : DualDirichletVertex K m // v ∉ dualBorderSet K m}
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg f), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_fintype,
      tsum_fintype]
    refine Fintype.sum_equiv (dualInteriorEquiv K m).symm _ _ fun u ↦ ?_
    set σ := (dualInteriorEquiv K m).symm u
    change ((ε σ : ℝ) * f σ) * ((ε σ : ℝ) * f σ) = f σ * f σ
    rw [show ((ε σ : ℝ) * f σ) * ((ε σ : ℝ) * f σ) = ((ε σ : ℝ) ^ 2) * (f σ * f σ) by ring,
      int_cast_sq_of_abs_eq_one (hε σ), one_mul]

@[simp, grind =] theorem dualCoordEquiv_apply_inl (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (m : ℕ) (ε : K.RealizationCell m → ℤ)
    (hε : ∀ σ, |ε σ| = 1) (f : K.HilbertChain m) (σ : K.RealizationCell m)
    (h : Sum.inl σ ∉ dualBorderSet K m) :
    dualCoordEquiv K m ε hε f ⟨Sum.inl σ, h⟩ = (ε σ : ℝ) * f σ := by rfl

@[simp, grind =] theorem dualCoordEquiv_symm_apply (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (m : ℕ) (ε : K.RealizationCell m → ℤ)
    (hε : ∀ σ, |ε σ| = 1)
    (g : DirichletCochain0 (DualDirichletVertex K m) (dualBorderSet K m))
    (σ : K.RealizationCell m) :
    (dualCoordEquiv K m ε hε).symm g σ = (ε σ : ℝ) * g (dualInteriorEquiv K m σ) := by rfl

end DualCoordIsometry

section LaplacianOrientability

variable {ι : Type u} [LinearOrder ι]

/-- On a simplicial $m$-complex $K$, `upLaplacian K m` is zero. -/
theorem upLaplacian_top_eq_zero {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hK : IsSimplicialMComplex K m) :
    upLaplacian K m = 0 := by
  have _ : IsEmpty (K.RealizationCell (m + 1)) := hK.2.2
  have hcob0 : hilbertCoboundary K m = 0 := by ext f τ; exact IsEmpty.elim ‹_› τ
  rw [upLaplacian_def, hcob0, ContinuousLinearMap.comp_zero]

/-- On a simplicial $m$-complex $K$, `laplacian K m = downLaplacian K m`. -/
theorem laplacian_top_eq_downLaplacian {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hK : IsSimplicialMComplex K m) :
    laplacian K m = downLaplacian K m := by
  rw [laplacian_eq_upLaplacian_add_downLaplacian, upLaplacian_top_eq_zero hK, zero_add]

private theorem dualCoordEquiv_hilbertBasis (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (m : ℕ)
    [DecidableEq {v : DualDirichletVertex K m // v ∉ dualBorderSet K m}]
    (ε : K.RealizationCell m → ℤ) (hε : ∀ σ, |ε σ| = 1) (σ : K.RealizationCell m) :
    dualCoordEquiv K m ε hε (K.hilbertBasis m σ) =
      (ε σ : ℝ) • lp.single 2 (dualInteriorEquiv K m σ) 1 := by
  ext ⟨τ | b, hu⟩
  · by_cases hτσ : τ = σ
    · subst hτσ
      have hu_eq : (⟨Sum.inl τ, hu⟩ : {v : DualDirichletVertex K m // v ∉ dualBorderSet K m}) =
          dualInteriorEquiv K m τ := rfl
      change (ε τ : ℝ) * K.hilbertBasis m τ τ = (ε τ : ℝ) *
        (lp.single 2 (dualInteriorEquiv K m τ) (1 : ℝ) :
          DirichletCochain0 (DualDirichletVertex K m) (dualBorderSet K m)) ⟨Sum.inl τ, hu⟩
      rw [K.hilbertBasis_apply_self, hu_eq]; simp
    · have hu_ne : (⟨Sum.inl τ, hu⟩ : {v : DualDirichletVertex K m // v ∉ dualBorderSet K m}) ≠
          dualInteriorEquiv K m σ := fun h ↦ hτσ (Sum.inl.inj (congrArg Subtype.val h))
      change (ε τ : ℝ) * K.hilbertBasis m σ τ = (ε σ : ℝ) *
        (lp.single 2 (dualInteriorEquiv K m σ) (1 : ℝ) :
          DirichletCochain0 (DualDirichletVertex K m) (dualBorderSet K m)) ⟨Sum.inl τ, hu⟩
      rw [K.hilbertBasis_apply_of_ne m hτσ, mul_zero, lp.single_apply, Pi.single_eq_of_ne hu_ne,
        mul_zero]
  · exact (hu (inr_mem_dualBorderSet b)).elim

private theorem inner_hilbertBasis_eq (K : AbstractSimplicialComplex ι) (n : ℕ)
    (a b : K.RealizationCell n) :
    ⟪K.hilbertBasis n a, K.hilbertBasis n b⟫_ℝ = if a = b then 1 else 0 := by
  rw [K.inner_hilbertBasis_left]; by_cases h : a = b <;> simp [h]

private theorem unitWeightedBoundary_hilbertBasis (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) (σ : K.RealizationCell (n + 1)) :
    K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n
        (K.hilbertBasis (n + 1) σ) =
      ∑ j : Fin (n + 2), ((-1 : ℝ) ^ (j : ℕ)) • K.hilbertBasis n (σ.face j) := by
  rw [K.weightedBoundary_hilbertBasis]; simp

private theorem face_subset_cell {K : AbstractSimplicialComplex ι} {n : ℕ}
    (σ : K.RealizationCell (n + 1)) (i : Fin (n + 2)) : (σ.face i).1.1 ⊆ σ.1.1 :=
  (σ.exists_face_eq_iff_subset (σ.face i)).mp ⟨i, rfl⟩

private theorem inner_hilbertBasis_downLaplacian_self (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hm : 1 ≤ m) (σ : K.RealizationCell m) :
    ⟪K.hilbertBasis m σ, downLaplacian K m (K.hilbertBasis m σ)⟫_ℝ = (m : ℝ) + 1 := by
  cases m with | zero => omega | succ n =>
  rw [downLaplacian_succ, ContinuousLinearMap.comp_apply, hilbertCoboundary_def,
    ContinuousLinearMap.adjoint_inner_right, unitWeightedBoundary_hilbertBasis, sum_inner]
  have hterm : ∀ i : Fin (n + 2), ⟪((-1 : ℝ) ^ (i : ℕ)) • K.hilbertBasis n (σ.face i),
      ∑ j : Fin (n + 2), ((-1 : ℝ) ^ (j : ℕ)) • K.hilbertBasis n (σ.face j)⟫_ℝ = 1 := fun i ↦ by
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, inner_hilbertBasis_eq]
      rcases neg_one_pow_eq_or ℝ (i : ℕ) with hi | hi <;> simp [hi]
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, inner_hilbertBasis_eq]
      simp [show σ.face i ≠ σ.face j from fun h ↦ hji (σ.face_injective h.symm)]
    · simp
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast; ring

private theorem inner_hilbertBasis_downLaplacian_of_not_adj (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hm : 1 ≤ m) {σ τ : K.RealizationCell m}
    (hne : σ ≠ τ) (hnadj : ¬ LowerAdjacent K σ τ) :
    ⟪K.hilbertBasis m σ, downLaplacian K m (K.hilbertBasis m τ)⟫_ℝ = 0 := by
  cases m with | zero => omega | succ n =>
  rw [downLaplacian_succ, ContinuousLinearMap.comp_apply, hilbertCoboundary_def,
    ContinuousLinearMap.adjoint_inner_right, unitWeightedBoundary_hilbertBasis,
    unitWeightedBoundary_hilbertBasis, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ by
    rw [inner_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne_f : σ.face i ≠ τ.face j := fun heq ↦ hnadj ⟨hne, (σ.face i).1.1, (σ.face i).1.2,
      (σ.face i).2, face_subset_cell σ i, heq ▸ face_subset_cell τ j⟩
    rw [real_inner_smul_left, real_inner_smul_right, inner_hilbertBasis_eq]; simp [hne_f]

private theorem inner_hilbertBasis_downLaplacian_of_lowerAdjacent
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    {σ τ : K.RealizationCell m} (hadj : LowerAdjacent K σ τ)
    {ρ : K.RealizationCell (m - 1)} (hρσ : ρ.1.1 ⊆ σ.1.1) (hρτ : ρ.1.1 ⊆ τ.1.1) :
    ⟪K.hilbertBasis m σ, downLaplacian K m (K.hilbertBasis m τ)⟫_ℝ =
      (K.outBoundary ℤ m (Finsupp.single σ 1) ρ : ℝ) *
        (K.outBoundary ℤ m (Finsupp.single τ 1) ρ : ℝ) := by
  have hm : 1 ≤ m := hadj.one_le
  cases m with | zero => omega | succ n =>
  obtain ⟨i₀, hi₀⟩ := (σ.exists_face_eq_iff_subset ρ).mpr hρσ
  obtain ⟨j₀, hj₀⟩ := (τ.exists_face_eq_iff_subset ρ).mpr hρτ
  rw [downLaplacian_succ, ContinuousLinearMap.comp_apply, hilbertCoboundary_def,
    ContinuousLinearMap.adjoint_inner_right, unitWeightedBoundary_hilbertBasis,
    unitWeightedBoundary_hilbertBasis, sum_inner, Finset.sum_eq_single i₀]
  · rw [inner_sum, Finset.sum_eq_single j₀]
    · rw [real_inner_smul_left, real_inner_smul_right, hi₀, hj₀, inner_hilbertBasis_eq]
      simp only [↓reduceIte, mul_one]
      rw [K.outBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single_one,
        TauCeti.OrderedSimplicialChain.boundary_single_one, ← hi₀,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, hi₀, ← hj₀,
        TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]; push_cast; rfl
    · intro j _ hjj₀
      have hne_f : σ.face i₀ ≠ τ.face j := fun heq ↦
        hjj₀ (τ.face_injective (heq.symm.trans (hi₀.trans hj₀.symm)))
      rw [real_inner_smul_left, real_inner_smul_right, inner_hilbertBasis_eq]; simp [hne_f]
    · simp
  · intro i _ hii₀
    rw [inner_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne_f : σ.face i ≠ τ.face j := fun heq ↦ hii₀ (σ.face_injective ((RealizationCell.ext
      ((hadj.eq_inter (σ.face i).2 (face_subset_cell σ i) (heq ▸ face_subset_cell τ j)).trans
        (hadj.eq_inter ρ.2 hρσ hρτ).symm)).trans hi₀.symm))
    rw [real_inner_smul_left, real_inner_smul_right, inner_hilbertBasis_eq]; simp [hne_f]
  · simp

private theorem clm_eq_iff_inner_hilbertBasis {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (A B : K.HilbertChain m →L[ℝ] K.HilbertChain m) :
    A = B ↔ ∀ σ τ : K.RealizationCell m,
      ⟪K.hilbertBasis m σ, A (K.hilbertBasis m τ)⟫_ℝ =
        ⟪K.hilbertBasis m σ, B (K.hilbertBasis m τ)⟫_ℝ := by
  let _ := Fintype.ofFinite (K.RealizationCell m)
  refine ⟨fun h _ _ ↦ by rw [h], fun h ↦ ?_⟩
  ext f σ
  have hf_sum : (∑ τ : K.RealizationCell m, f τ • K.hilbertBasis m τ) = f := by
    ext τ; rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single τ]
    exacts [by simp, fun η _ hητ ↦ by simp [K.hilbertBasis_apply_of_ne m hητ.symm], by simp]
  rw [← K.inner_hilbertBasis_left m σ (A f), ← K.inner_hilbertBasis_left m σ (B f), ← hf_sum,
    map_sum, map_sum, inner_sum, inner_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ by
    rw [map_smul, map_smul, real_inner_smul_right, real_inner_smul_right, h σ τ]

private theorem outBoundary_int_single_abs_eq_one {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (τ : K.RealizationCell m) {ρ : K.RealizationCell (m - 1)}
    (hρτ : ρ.1.1 ⊆ τ.1.1) :
    K.outBoundary ℤ m (Finsupp.single τ 1) ρ = 1 ∨
      K.outBoundary ℤ m (Finsupp.single τ 1) ρ = -1 := by
  cases m with | zero => omega | succ n =>
  obtain ⟨j, hj⟩ := (τ.exists_face_eq_iff_subset ρ).mpr hρτ
  rw [K.outBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single_one, ← hj,
    TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  exact neg_one_pow_eq_or ℤ (j : ℕ)

private theorem int_neg_mul_eq_iff_opp_sign {a b c d : ℤ}
    (ha : |a| = 1) (hb : |b| = 1) (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    -(a * b) = c * d ↔ a * c = -(b * d) := by
  rcases int_abs_eq_one_iff.mp ha with rfl | rfl <;>
    rcases int_abs_eq_one_iff.mp hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> decide

/-- Signed Laplacian intertwining characterization (Appendix A, line 658): the conjugate of
`dirichletGraphLaplacian` by `dualCoordEquiv K m ε hε` equals `downLaplacian K m` iff $\varepsilon$
similarly orients all lower-adjacent $m$-cells of $K$. -/
theorem dualCoordEquiv_intertwines_downLaplacian_iff {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hm : 1 ≤ m) (hnb : IsNonBranching K m)
    (ε : K.RealizationCell m → ℤ) (hε : ∀ σ, |ε σ| = 1) :
    (((dualCoordEquiv K m ε hε).toContinuousLinearEquiv.symm :
        DirichletCochain0 (DualDirichletVertex K m) (dualBorderSet K m) →L[ℝ] K.HilbertChain m) ∘L
      dirichletGraphLaplacian (dualDirichletGraph K m) (dualBorderSet K m) ∘L
      ((dualCoordEquiv K m ε hε).toContinuousLinearEquiv :
        K.HilbertChain m →L[ℝ]
          DirichletCochain0 (DualDirichletVertex K m) (dualBorderSet K m)) =
      downLaplacian K m) ↔
      ∀ σ τ : K.RealizationCell m, LowerAdjacent K σ τ → SimilarlyOriented K σ (ε σ) τ (ε τ) := by
  classical
  let G := dualDirichletGraph K m; let S := dualBorderSet K m; let Φ := dualCoordEquiv K m ε hε
  let _ := Fintype.ofFinite (DualDirichletVertex K m)
  rw [clm_eq_iff_inner_hilbertBasis]
  have hlhs : ∀ σ τ : K.RealizationCell m,
      ⟪K.hilbertBasis m σ,
        ((Φ.toContinuousLinearEquiv.symm : DirichletCochain0 _ S →L[ℝ] K.HilbertChain m) ∘L
          dirichletGraphLaplacian G S ∘L
          (Φ.toContinuousLinearEquiv : K.HilbertChain m →L[ℝ] DirichletCochain0 _ S))
          (K.hilbertBasis m τ)⟫_ℝ =
        if σ = τ then (m : ℝ) + 1 else if LowerAdjacent K σ τ then -((ε σ : ℝ) * (ε τ : ℝ))
          else 0 := fun σ τ ↦ by
    have hiso : ⟪K.hilbertBasis m σ,
        Φ.symm (dirichletGraphLaplacian G S (Φ (K.hilbertBasis m τ)))⟫_ℝ =
        ⟪Φ (K.hilbertBasis m σ), dirichletGraphLaplacian G S (Φ (K.hilbertBasis m τ))⟫_ℝ := by
      simpa using (Φ.inner_map_map (K.hilbertBasis m σ)
        (Φ.symm (dirichletGraphLaplacian G S (Φ (K.hilbertBasis m τ))))).symm
    change ⟪K.hilbertBasis m σ,
      Φ.symm (dirichletGraphLaplacian G S (Φ (K.hilbertBasis m τ)))⟫_ℝ = _
    rw [hiso, dualCoordEquiv_hilbertBasis, dualCoordEquiv_hilbertBasis, map_smul,
      real_inner_smul_left, real_inner_smul_right, inner_single_dirichletGraphLaplacian_single]
    by_cases hστ : σ = τ
    · subst hστ
      have hdeg : (G.degree (Sum.inl σ) : ℝ) = (m : ℝ) + 1 := by
        have hnc := ncard_neighborSet_dualDirichletGraph_inl_eq hm hnb σ
        rw [SimpleGraph.ncard_neighborSet] at hnc; exact_mod_cast hnc
      simp only [↓reduceIte]
      calc (ε σ : ℝ) * ((ε σ : ℝ) * (G.degree (Sum.inl σ) : ℝ))
          = ((ε σ : ℝ) ^ 2) * (G.degree (Sum.inl σ) : ℝ) := by ring
        _ = (m : ℝ) + 1 := by rw [int_cast_sq_of_abs_eq_one (hε σ), one_mul, hdeg]
    · have hne_u : dualInteriorEquiv K m σ ≠ dualInteriorEquiv K m τ :=
        (dualInteriorEquiv K m).apply_eq_iff_eq.not.mpr hστ
      have hadj_iff : G.Adj (dualInteriorEquiv K m σ).1 (dualInteriorEquiv K m τ).1 ↔
          LowerAdjacent K σ τ := Iff.rfl
      rw [hadj_iff]; simp only [hne_u, hστ, ↓reduceIte]
      by_cases hadj : LowerAdjacent K σ τ <;> simp only [hadj, ↓reduceIte, mul_zero]; ring
  refine ⟨fun hall σ τ hadj ↦ ⟨hadj, fun ρ hρσ hρτ ↦ ?_⟩, fun hsim σ τ ↦ ?_⟩
  · have heq := hall σ τ
    rw [hlhs σ τ, inner_hilbertBasis_downLaplacian_of_lowerAdjacent K hadj hρσ hρτ] at heq
    simp only [hadj.1, ↓reduceIte, hadj] at heq
    exact (int_neg_mul_eq_iff_opp_sign (hε σ) (hε τ)
      (outBoundary_int_single_abs_eq_one hm σ hρσ)
      (outBoundary_int_single_abs_eq_one hm τ hρτ)).mp (by exact_mod_cast heq)
  · rw [hlhs σ τ]
    by_cases hστ : σ = τ
    · subst hστ; simp only [↓reduceIte]; exact (inner_hilbertBasis_downLaplacian_self K hm σ).symm
    · simp only [hστ, ↓reduceIte]
      by_cases hadj : LowerAdjacent K σ τ
      · simp only [hadj, ↓reduceIte]
        obtain ⟨_, r, hrK, _, hrσ, hrτ⟩ := lowerAdjacent_iff.mp hadj
        let ρ : K.RealizationCell (m - 1) := ⟨⟨r, hrK⟩, by dsimp; omega⟩
        rw [inner_hilbertBasis_downLaplacian_of_lowerAdjacent K hadj (ρ := ρ) hrσ hrτ]
        exact_mod_cast (int_neg_mul_eq_iff_opp_sign (hε σ) (hε τ)
          (outBoundary_int_single_abs_eq_one hm σ hrσ)
          (outBoundary_int_single_abs_eq_one hm τ hrτ)).mpr ((hsim σ τ hadj).2 ρ hrσ hrτ)
      · simp only [hadj, ↓reduceIte]
        exact (inner_hilbertBasis_downLaplacian_of_not_adj K hm hστ hadj).symm

/-- Existence of a signed coordinate identification intertwining `dirichletGraphLaplacian` and
`downLaplacian K m` is equivalent to `IsOrientableMComplex K m` (Appendix A, line 658). -/
theorem exists_dualCoordEquiv_intertwines_downLaplacian_iff_isOrientableMComplex
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hm : 1 ≤ m) (hnb : IsNonBranching K m) :
    (∃ (ε : K.RealizationCell m → ℤ) (hε : ∀ σ, |ε σ| = 1),
      ((dualCoordEquiv K m ε hε).toContinuousLinearEquiv.symm :
          DirichletCochain0 (DualDirichletVertex K m) (dualBorderSet K m) →L[ℝ]
            K.HilbertChain m) ∘L
        dirichletGraphLaplacian (dualDirichletGraph K m) (dualBorderSet K m) ∘L
        ((dualCoordEquiv K m ε hε).toContinuousLinearEquiv :
          K.HilbertChain m →L[ℝ]
            DirichletCochain0 (DualDirichletVertex K m) (dualBorderSet K m)) =
        downLaplacian K m) ↔
      IsOrientableMComplex K m := by
  rw [isOrientableMComplex_iff, canSimilarlyOrient_iff]
  refine ⟨fun ⟨ε, hε, hinter⟩ ↦ ?_, fun ⟨ε, hε, hsim⟩ ↦ ?_⟩
  · have hsim := (dualCoordEquiv_intertwines_downLaplacian_iff hm hnb ε hε).mp hinter
    exact ⟨ε, fun σ _ ↦ int_abs_eq_one_iff.mp (hε σ), fun σ _ τ _ hadj ↦ hsim σ τ hadj⟩
  · have habs : ∀ σ, |ε σ| = 1 := fun σ ↦ int_abs_eq_one_iff.mpr (hε σ (Set.mem_univ σ))
    exact ⟨ε, habs, (dualCoordEquiv_intertwines_downLaplacian_iff hm hnb ε habs).mpr
      fun σ τ hadj ↦ hsim σ (Set.mem_univ σ) τ (Set.mem_univ τ) hadj⟩

/-- Total Hodge Laplacian form of the orientability characterization on a non-branching $m$-complex:
$L_0^S$ and $L_m$ agree under some $\pm 1$ orientation iff $K$ is orientable (Appendix A, line 658).
-/
theorem exists_dualCoordEquiv_intertwines_laplacian_iff_isOrientableMComplex
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m) (hnb : IsNonBranching K m) :
    (∃ (ε : K.RealizationCell m → ℤ) (hε : ∀ σ, |ε σ| = 1),
      ((dualCoordEquiv K m ε hε).toContinuousLinearEquiv.symm :
          DirichletCochain0 (DualDirichletVertex K m) (dualBorderSet K m) →L[ℝ]
            K.HilbertChain m) ∘L
        dirichletGraphLaplacian (dualDirichletGraph K m) (dualBorderSet K m) ∘L
        ((dualCoordEquiv K m ε hε).toContinuousLinearEquiv :
          K.HilbertChain m →L[ℝ]
            DirichletCochain0 (DualDirichletVertex K m) (dualBorderSet K m)) =
        laplacian K m) ↔
      IsOrientableMComplex K m := by
  rw [laplacian_top_eq_downLaplacian hK]
  exact exists_dualCoordEquiv_intertwines_downLaplacian_iff_isOrientableMComplex hm hnb

/-- On an orientable non-branching simplicial $m$-complex ($1 \le m$),
$\lambda_m(K) = \lambda_S(G)$. -/
theorem downSpectralGap_top_eq_dirichletGraphSpectralGap_of_isOrientableMComplex
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m) (hnb : IsNonBranching K m)
    (hor : IsOrientableMComplex K m) :
    downSpectralGap K m =
      dirichletGraphSpectralGap (dualDirichletGraph K m) (dualBorderSet K m) := by
  obtain ⟨ε, hε, hinter⟩ :=
    (exists_dualCoordEquiv_intertwines_downLaplacian_iff_isOrientableMComplex hm hnb).mpr hor
  let Φ := dualCoordEquiv K m ε hε
  let L := dirichletGraphLaplacian (dualDirichletGraph K m) (dualBorderSet K m)
  have _ : IsEmpty (K.RealizationCell (m + 1)) := hK.2.2
  have hwb0 : K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m = 0 := by
    ext g σ; rw [show g = 0 from by ext τ; exact IsEmpty.elim ‹_› τ, map_zero, zero_apply]
  have hrange_bot : LinearMap.range
      (K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m).toLinearMap = ⊥ := by
    rw [hwb0]; exact LinearMap.range_zero
  have hquad : ∀ f : K.HilbertChain m,
      ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m f‖ ^ 2 =
        ⟪Φ f, L (Φ f)⟫_ℝ := fun f ↦ by
    rw [← inner_downLaplacian_self, real_inner_comm, ← hinter]
    simpa using (Φ.inner_map_map f (Φ.symm (L (Φ f)))).symm
  rw [downSpectralGap_def, hrange_bot, Submodule.bot_orthogonal_eq_top,
    dirichletGraphSpectralGap_def]
  congr 1; ext r; simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_top, true_and]
  refine ⟨fun ⟨f, hf0, heq⟩ ↦ ⟨Φ f, (Φ.map_eq_zero_iff).not.mpr hf0, ?_⟩,
    fun ⟨g, hg0, heq⟩ ↦ ⟨Φ.symm g, (Φ.symm.map_eq_zero_iff).not.mpr hg0, ?_⟩⟩
  · rw [Φ.norm_map, ← hquad f]; exact heq
  · rw [hquad (Φ.symm g), Φ.apply_symm_apply, Φ.symm.norm_map]; exact heq

/-- Reduction of the two-sided orientable non-branching Buser–Cheeger inequality to Fan Chung's
unnormalized Dirichlet graph Cheeger inequality via `dualDirichletGraph` (Appendix A, line 658). -/
theorem buser_cheeger_of_orientable_via_dirichletGraph {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m)
    (hnb : IsNonBranching K m) (hor : IsOrientableMComplex K m) :
    downSpectralGap K m ≤ boundaryCheeger K m ∧
      boundaryCheeger K m ^ 2 / (2 * ((m : ℝ) + 1)) ≤ downSpectralGap K m := by
  obtain ⟨σ₀⟩ := hK.2.1
  rw [boundaryCheeger_top_eq_dirichletGraphCheeger hm hK hnb,
    downSpectralGap_top_eq_dirichletGraphSpectralGap_of_isOrientableMComplex hm hK hnb hor]
  exact fan_chung_unnormalized_dirichlet_cheeger_of_ncard (dualDirichletGraph K m)
    ⟨Sum.inl σ₀, inl_notMem_dualBorderSet σ₀⟩ (ncard_neighborSet_dualDirichletGraph_le hm hnb)

end LaplacianOrientability

/-! ### 4. Real projective plane (`rp2Six`) comparison -/

section RealProjectivePlaneComparison

variable {ι : Type u} [LinearOrder ι]

omit [LinearOrder ι] in
private theorem finite_face_of_finite_faces {K : AbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) : Finite (TauCeti.SetLike.Face K) :=
  have _ : Finite K.faces := hfin.to_subtype
  Finite.of_injective (fun σ : TauCeti.SetLike.Face K ↦ (⟨σ.1, σ.2⟩ : K.faces))
    fun _ _ heq ↦ Subtype.ext (congrArg Subtype.val heq)

/-- On any finite non-orientable (strong) $m$-pseudomanifold ($1 \le m$),
`LinearMap.ker (K.orderedOutBoundary ℝ m) = ⊥`. -/
theorem ker_orderedOutBoundary_real_eq_bot_of_isPseudomanifold_not_orientable
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m) (hfin : K.faces.Finite)
    (hpm : K.IsPseudomanifold m) (hnor : ¬ IsOrientableMComplex K m) :
    LinearMap.ker (K.orderedOutBoundary ℝ m) = ⊥ := by
  classical
  cases m with
  | zero => omega
  | succ n =>
    have _ : Finite (TauCeti.SetLike.Face K) := finite_face_of_finite_faces hfin
    have hnb : IsNonBranching K (n + 1) :=
      isNonBranching_of_isWeakPseudomanifold hpm.isWeakPseudomanifold
    obtain ⟨_, hconn⟩ := PreAbstractSimplicialComplex.isPseudomanifold_iff.mp
      (K.isPseudomanifold_iff.mp hpm)
    rw [Submodule.eq_bot_iff]; intro c hc_ker; by_contra hc_ne
    have hbdry0 : TauCeti.OrderedSimplicialChain.boundary ℝ n c = 0 := LinearMap.mem_ker.mp hc_ker
    obtain ⟨σ₀, hσ₀⟩ := Finsupp.support_nonempty_iff.mpr hc_ne
    have hcσ₀ : c σ₀ ≠ 0 := Finsupp.mem_support_iff.mp hσ₀
    have hpair_eq : ∀ {σ τ : K.RealizationCell (n + 1)} {ρ : K.RealizationCell n},
        σ ≠ τ → ρ.1.1 ⊆ σ.1.1 → ρ.1.1 ⊆ τ.1.1 →
        c σ * (K.outBoundary ℤ (n + 1) (Finsupp.single σ 1) ρ : ℝ) +
          c τ * (K.outBoundary ℤ (n + 1) (Finsupp.single τ 1) ρ : ℝ) = 0 := by
      intro σ τ ρ hne hρσ hρτ
      have happ := boundary_apply_of_subset ℝ c ρ {σ, τ} fun η hη ↦ by
        simpa using eq_or_eq_of_isNonBranching hnb ρ.1.2 ρ.2 hne hρσ hρτ η hη
      rw [hbdry0, Finsupp.zero_apply, Finset.sum_pair hne] at happ; exact happ.symm
    have habs_step : ∀ {u v : {s : Finset ι // s ∈ K.toPreAbstractSimplicialComplex ∧
        s.card = n + 2}}, PreAbstractSimplicialComplex.RidgeAdjacent (n + 1) u.1 v.1 →
        |c ⟨⟨u.1, u.2.1⟩, u.2.2⟩| = |c ⟨⟨v.1, v.2.1⟩, v.2.2⟩| := by
      intro u v hradj
      obtain ⟨hne_s, hcard_inter⟩ :=
        PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hradj
      have hρK : u.1 ∩ v.1 ∈ K :=
        (K.isRelLowerSet_faces u.2.1).2 Finset.inter_subset_left (Finset.card_pos.mp (by omega))
      let ρ : K.RealizationCell n := ⟨⟨u.1 ∩ v.1, hρK⟩, hcard_inter⟩
      have heq0 := hpair_eq (σ := ⟨⟨u.1, u.2.1⟩, u.2.2⟩) (τ := ⟨⟨v.1, v.2.1⟩, v.2.2⟩) (ρ := ρ)
        (fun h ↦ hne_s (congrArg (·.1.1) h)) Finset.inter_subset_left Finset.inter_subset_right
      have h1 : ∀ {η : K.RealizationCell (n + 1)}, ρ.1.1 ⊆ η.1.1 →
          |(K.outBoundary ℤ (n + 1) (Finsupp.single η 1) ρ : ℝ)| = 1 := fun {η} hsub ↦ by
        rcases outBoundary_int_single_abs_eq_one (by omega) η hsub with h | h <;>
          rw [h] <;> norm_num
      have habs := congrArg abs (eq_neg_of_add_eq_zero_left heq0)
      rwa [abs_neg, abs_mul, abs_mul, h1 Finset.inter_subset_left, h1 Finset.inter_subset_right,
        mul_one, mul_one] at habs
    let u₀ : {s : Finset ι // s ∈ K.toPreAbstractSimplicialComplex ∧ s.card = n + 2} :=
      ⟨σ₀.1.1, σ₀.1.2, σ₀.2⟩
    have habs_gen : ∀ u : {s : Finset ι // s ∈ K.toPreAbstractSimplicialComplex ∧ s.card = n + 2},
        Relation.ReflTransGen
          (fun τ₁ τ₂ ↦ PreAbstractSimplicialComplex.RidgeAdjacent (n + 1) τ₁.1 τ₂.1) u₀ u →
        |c σ₀| = |c ⟨⟨u.1, u.2.1⟩, u.2.2⟩| := fun u hgen ↦ by
      induction hgen with | refl => rfl | tail _ hstep ih => exact ih.trans (habs_step hstep)
    set r := |c σ₀|
    have hr_pos : 0 < r := abs_pos.mpr hcσ₀
    let ε : K.RealizationCell (n + 1) → ℤ := fun σ ↦ if 0 ≤ c σ then 1 else -1
    have hc_eq : ∀ σ : K.RealizationCell (n + 1), c σ = (ε σ : ℝ) * r := fun σ ↦ by
      have habs_σ : |c σ| = r := (habs_gen ⟨σ.1.1, σ.1.2, σ.2⟩ (hconn u₀ _)).symm
      by_cases h : 0 ≤ c σ <;> simp [ε, h, ← habs_σ, abs_of_nonneg, abs_of_neg, not_le.mp]
    refine hnor ⟨ε, fun σ _ ↦ by by_cases h : 0 ≤ c σ <;> simp [ε, h],
      fun σ _ τ _ hadj ↦ ⟨hadj, fun ρ hρσ hρτ ↦ ?_⟩⟩
    have heq0 := hpair_eq hadj.1 hρσ hρτ; rw [hc_eq σ, hc_eq τ] at heq0
    have hmul0 : r * (((ε σ * K.outBoundary ℤ (n + 1) (Finsupp.single σ 1) ρ +
        ε τ * K.outBoundary ℤ (n + 1) (Finsupp.single τ 1) ρ : ℤ) : ℝ)) = 0 := by
      push_cast; linarith
    exact eq_neg_of_add_eq_zero_left
      (by exact_mod_cast (mul_eq_zero.mp hmul0).resolve_left hr_pos.ne')

/-- On any finite non-orientable (strong) $m$-pseudomanifold ($1 \le m$), $H_m(K; \mathbb{R})$ is
`Subsingleton`. -/
theorem subsingleton_top_simplicialHomology_real_of_not_orientable
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m) (hfin : K.faces.Finite)
    (hpm : K.IsPseudomanifold m) (hnor : ¬ IsOrientableMComplex K m) :
    Subsingleton (K.SimplicialHomology ℝ m) := by
  have hker := ker_orderedOutBoundary_real_eq_bot_of_isPseudomanifold_not_orientable hm hfin hpm
    hnor
  rw [subsingleton_simplicialHomology_iff, hker]
  exact (eq_bot_iff.mpr (hker ▸ K.boundary_le_ker_orderedOutBoundary ℝ m)).symm

/-- On any non-orientable simplicial $m$-complex ($1 \le m$) that is a strong $m$-pseudomanifold,
$0 < \lambda_m(K)$. -/
theorem downSpectralGap_pos_of_isPseudomanifold_not_orientable {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m)
    (hpm : K.IsPseudomanifold m) (hnor : ¬ IsOrientableMComplex K m) :
    0 < downSpectralGap K m := by
  refine lt_of_le_of_ne (downSpectralGap_nonneg K m) fun h0 ↦ ?_
  have hnt := (downSpectralGap_top_eq_zero_iff hK).mp h0.symm
  have := subsingleton_top_simplicialHomology_real_of_not_orientable hm hK.1 hpm hnor
  exact false_of_nontrivial_of_subsingleton (K.SimplicialHomology ℝ m)

private local instance instFiniteFaceRp2Six : Finite (TauCeti.SetLike.Face rp2Six) :=
  finite_face_of_finite_faces finite_faces_rp2Six

/-- `rp2Six` is non-branching in dimension $2$. -/
theorem isNonBranching_rp2Six : IsNonBranching rp2Six 2 :=
  isNonBranching_of_isWeakPseudomanifold isPseudomanifold_rp2Six.isWeakPseudomanifold

/-- `rp2Six` has no boundary $1$-faces (`DualBorderFacet rp2Six 2` is empty). -/
theorem isEmpty_dualBorderFacet_rp2Six : IsEmpty (DualBorderFacet rp2Six 2) :=
  ⟨fun b ↦ PreAbstractSimplicialComplex.pseudomanifoldBoundary_eq_bot_iff.mp
    ((rp2Six.pseudomanifoldBoundary_toPreAbstractSimplicialComplex 2).trans
      pseudomanifoldBoundary_rp2Six) b.1.1.1 (rp2Six.isBoundaryRidge_iff.mp b.2)⟩

/-- The prescribed Dirichlet boundary vertex set $S$ of the dual graph of `rp2Six` is empty. -/
@[simp] theorem dualBorderSet_rp2Six : dualBorderSet rp2Six 2 = ∅ := by
  have := isEmpty_dualBorderFacet_rp2Six; ext v; simp [dualBorderSet_def]

/-- The Dirichlet graph Cheeger number $h_S(G)$ of the dual graph of `rp2Six` vanishes. -/
theorem dirichletGraphCheeger_rp2Six_two :
    dirichletGraphCheeger (dualDirichletGraph rp2Six 2) (dualBorderSet rp2Six 2) = 0 := by
  rw [← boundaryCheeger_top_eq_dirichletGraphCheeger (by omega) isSimplicialMComplex_rp2Six
    isNonBranching_rp2Six, boundaryCheeger_rp2Six_two]

/-- On any nonempty finite graph $G$ with $S = \emptyset$, $\lambda_\emptyset(G) = 0$. -/
theorem dirichletGraphSpectralGap_empty_eq_zero {V : Type*} (G : SimpleGraph V) [Finite V]
    [Nonempty V] :
    dirichletGraphSpectralGap G ∅ = 0 := by
  let _ := Fintype.ofFinite {v : V // v ∉ (∅ : Set V)}
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let f : DirichletCochain0 V ∅ := ⟨fun _ ↦ 1, Memℓp.all _⟩
  have hf0 : f ≠ 0 := fun h0 ↦ one_ne_zero (show f ⟨v₀, Set.notMem_empty v₀⟩ = 0 by rw [h0]; rfl)
  have hquad : ⟪f, dirichletGraphLaplacian G ∅ f⟫_ℝ = 0 := by
    rw [inner_dirichletGraphLaplacian_self]; refine Finset.sum_eq_zero fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    change (dirichletExtend ∅ f u - dirichletExtend ∅ f v) ^ 2 = 0
    rw [dirichletExtend_of_notMem f (Set.notMem_empty u),
      dirichletExtend_of_notMem f (Set.notMem_empty v)]
    change ((1 : ℝ) - 1) ^ 2 = 0; ring
  refine le_antisymm ?_ (dirichletGraphSpectralGap_nonneg G ∅)
  have hle := dirichletGraphSpectralGap_le_rayleigh (G := G) (S := ∅) hf0
  rwa [hquad, zero_div] at hle

/-- The Dirichlet graph spectral gap $\lambda_S(G)$ of the dual graph of `rp2Six` vanishes
(Appendix A, line 660). -/
theorem dirichletGraphSpectralGap_rp2Six_two :
    dirichletGraphSpectralGap (dualDirichletGraph rp2Six 2) (dualBorderSet rp2Six 2) = 0 := by
  obtain ⟨σ₀⟩ := isSimplicialMComplex_rp2Six.2.1
  have : Nonempty (DualDirichletVertex rp2Six 2) := ⟨Sum.inl σ₀⟩
  rw [dualBorderSet_rp2Six]
  exact dirichletGraphSpectralGap_empty_eq_zero (dualDirichletGraph rp2Six 2)

/-- No $\pm 1$ orientation intertwines the dual graph Laplacian and `laplacian rp2Six 2`. -/
theorem not_exists_dualCoordEquiv_intertwines_rp2Six :
    ¬ ∃ (ε : rp2Six.RealizationCell 2 → ℤ) (hε : ∀ σ, |ε σ| = 1),
      ((dualCoordEquiv rp2Six 2 ε hε).toContinuousLinearEquiv.symm :
          DirichletCochain0 (DualDirichletVertex rp2Six 2) (dualBorderSet rp2Six 2) →L[ℝ]
            rp2Six.HilbertChain 2) ∘L
        dirichletGraphLaplacian (dualDirichletGraph rp2Six 2) (dualBorderSet rp2Six 2) ∘L
        ((dualCoordEquiv rp2Six 2 ε hε).toContinuousLinearEquiv :
          rp2Six.HilbertChain 2 →L[ℝ]
            DirichletCochain0 (DualDirichletVertex rp2Six 2) (dualBorderSet rp2Six 2)) =
        laplacian rp2Six 2 := by
  rw [exists_dualCoordEquiv_intertwines_laplacian_iff_isOrientableMComplex (by omega)
    isSimplicialMComplex_rp2Six isNonBranching_rp2Six]
  exact not_isOrientableMComplex_rp2Six

/-- Complete Appendix A comparison on $\mathbb{RP}^2_6$ (`rp2Six`, lines 660–670). -/
theorem rp2Six_dirichlet_comparison :
    dualBorderSet rp2Six 2 = ∅ ∧
      boundaryCheeger rp2Six 2 = 0 ∧
      dirichletGraphCheeger (dualDirichletGraph rp2Six 2) (dualBorderSet rp2Six 2) = 0 ∧
      dirichletGraphSpectralGap (dualDirichletGraph rp2Six 2) (dualBorderSet rp2Six 2) = 0 ∧
      0 < downSpectralGap rp2Six 2 ∧
      ¬ (downSpectralGap rp2Six 2 ≤ boundaryCheeger rp2Six 2) ∧
      (dirichletGraphSpectralGap (dualDirichletGraph rp2Six 2) (dualBorderSet rp2Six 2) ≤
          dirichletGraphCheeger (dualDirichletGraph rp2Six 2) (dualBorderSet rp2Six 2) ∧
        dirichletGraphCheeger (dualDirichletGraph rp2Six 2) (dualBorderSet rp2Six 2) ^ 2 /
            (2 * ((2 : ℝ) + 1)) ≤
          dirichletGraphSpectralGap (dualDirichletGraph rp2Six 2) (dualBorderSet rp2Six 2)) := by
  obtain ⟨σ₀⟩ := isSimplicialMComplex_rp2Six.2.1
  refine ⟨dualBorderSet_rp2Six, boundaryCheeger_rp2Six_two, dirichletGraphCheeger_rp2Six_two,
    dirichletGraphSpectralGap_rp2Six_two, downSpectralGap_rp2Six_two_pos, ?_,
    fan_chung_unnormalized_dirichlet_cheeger_of_ncard (dualDirichletGraph rp2Six 2)
      ⟨Sum.inl σ₀, inl_notMem_dualBorderSet σ₀⟩
      (ncard_neighborSet_dualDirichletGraph_le (by omega) isNonBranching_rp2Six)⟩
  rw [boundaryCheeger_rp2Six_two]; exact not_le.mpr downSpectralGap_rp2Six_two_pos

end RealProjectivePlaneComparison

end Papers.arxiv_1209_5091

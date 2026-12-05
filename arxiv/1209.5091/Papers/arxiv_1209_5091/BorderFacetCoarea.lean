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
public import Papers.arxiv_1209_5091.SpectralHomology
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Border-Facet Extension, Sweep Cuts, and Discrete Coarea Identity

Intermediate simplicial constructions and discrete coarea analysis for the proof of Theorem
2.7(2) in `arXiv:1209.5091` (*A Cheeger-type inequality on simplicial complexes*
by John Steenbergen, Caroline Klivans, and Sayan Mukherjee):
1. the explicit border-facet extension $X'$ adjoining a fresh vertex and border $m$-simplex
   $\sigma_b = b \cup \{v_b\}$ to every boundary $(m - 1)$-face $b$ of $K$, together with its
   $m$-cell decomposition, exact codimension-one degree-$2$ property on non-branching complexes,
   lower-adjacency characterizations, and canonical active-ridge-to-edge equivalence; and
2. the nondecreasing cell sweep of $\lvert f \rvert$, level-set cuts $C_i$, sweep quotient
   $h[f] \ge h_m(K)$, norm-squared telescoping formula, and exact discrete coarea identity on $X'$.

## Main declarations

- **Border-facet simplicial extension $X'$** (`Papers.arxiv_1209_5091`):
  `BorderVertex`, `borderFacetSimplex`, `borderFacetPrecomplex`, `borderFacetExtension`,
  `borderFacetCellEquiv`, `isSimplicialMComplex_borderFacetExtension`, `inlPrevCell`,
  `cofaceCount_inlPrevCell_borderFacetExtension_eq_two`,
  `cofaceCount_inlPrevCell_borderFacetExtension_eq_two_of_isPure`,
  `lowerAdjacent_borderFacetExtension_inl_inl_iff`,
  `lowerAdjacent_borderFacetExtension_inl_inr_iff`,
  `not_lowerAdjacent_borderFacetExtension_inr_inr`.
- **Ridge-edge bijection, level cuts, sweep quotient, and discrete coarea**
  (`Papers.arxiv_1209_5091`):
  `IsLowerAdjPair`, `LowerAdjEdge`, `ActivePrevCell`, `activeRidgeEdgeEquiv`, `edgeSqDiff`,
  `borderExtendAbs`, `sortedCellEquiv`, `monotone_abs_sortedCellEquiv`, `sortedExtVal`,
  `monotone_sortedExtVal`, `upperLevelCells`, `levelCut`, `sweepCheeger`,
  `boundaryCheeger_le_sweepCheeger`, `coarea_borderFacetExtension`,
  `sum_sortedExtVal_diff_mul_sub`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.6, proof of Theorem 2.7(2) (lines 362–419): border-facet complex $X'$, sorted
    nonnegative cell values, level cuts $C_i$, sweep quotient $h[f] \ge h_m$, summation-by-parts
    norm identity, and discrete coarea identity.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Explicit border-facet extension $X'$ -/

section BorderFacetExtension

variable {ι : Type u}

private theorem mem_iSup_pre {α β : Type*} (f : α → PreAbstractSimplicialComplex β)
    {τ : Finset β} : τ ∈ ⨆ b, f b ↔ ∃ b, τ ∈ f b := by
  change τ ∈ ⋃ P ∈ Set.range f, P.faces ↔ _
  exact ⟨fun h ↦ by
      rcases Set.mem_iUnion₂.mp h with ⟨_, ⟨b, rfl⟩, hb⟩
      exact ⟨b, hb⟩,
    fun ⟨b, hb⟩ ↦ Set.mem_iUnion₂.mpr ⟨f b, ⟨b, rfl⟩, hb⟩⟩

/-- Boundary $(m - 1)$-cells of $K$, indexing the fresh border vertices adjoined to construct the
border-facet extension $X'$. -/
abbrev BorderVertex (K : AbstractSimplicialComplex ι) (m : ℕ) : Type u :=
  {s : K.RealizationCell (m - 1) // IsBoundaryFace K m s.1.1}

/-- Border $m$-simplex $\sigma_b = s \cup \{v_b\}$ in `ι ⊕ BorderVertex K m` attached to a boundary
$(m - 1)$-cell $b = (s, \mathrm{hb})$ of $K$. -/
def borderFacetSimplex {K : AbstractSimplicialComplex ι} {m : ℕ} (b : BorderVertex K m) :
    Finset (ι ⊕ BorderVertex K m) :=
  Finset.cons (Sum.inr b) (b.1.1.1.map Function.Embedding.inl) (by simp)

/-- Definitional equation for `borderFacetSimplex`. -/
theorem borderFacetSimplex_def {K : AbstractSimplicialComplex ι} {m : ℕ} (b : BorderVertex K m) :
    borderFacetSimplex b =
      Finset.cons (Sum.inr b) (b.1.1.1.map Function.Embedding.inl) (by simp) := by
  rfl

@[simp, grind =]
theorem mem_borderFacetSimplex_iff {K : AbstractSimplicialComplex ι} {m : ℕ}
    {b : BorderVertex K m} {x : ι ⊕ BorderVertex K m} :
    x ∈ borderFacetSimplex b ↔ x = Sum.inr b ∨ ∃ v ∈ b.1.1.1, Sum.inl v = x := by
  simp [borderFacetSimplex_def]

@[simp, grind =]
theorem card_borderFacetSimplex {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (b : BorderVertex K m) :
    (borderFacetSimplex b).card = m + 1 := by
  rw [borderFacetSimplex_def, Finset.card_cons, Finset.card_map, b.1.2]
  omega

/-- Underlying simplicial precomplex of the border-facet extension $X'$ of $K$ in dimension $m$,
obtained by adjoining the simplex `borderFacetSimplex b` for every `b : BorderVertex K m`. -/
def borderFacetPrecomplex (K : AbstractSimplicialComplex ι) (m : ℕ) :
    PreAbstractSimplicialComplex (ι ⊕ BorderVertex K m) :=
  let _ := Classical.typeDecidableEq (ι ⊕ BorderVertex K m)
  K.toPreAbstractSimplicialComplex.map Sum.inl ⊔
    ⨆ b : BorderVertex K m, PreAbstractSimplicialComplex.simplex (borderFacetSimplex b)

/-- Definitional equation for `borderFacetPrecomplex`. -/
theorem borderFacetPrecomplex_def (K : AbstractSimplicialComplex ι) (m : ℕ) :
    borderFacetPrecomplex K m =
      let _ := Classical.typeDecidableEq (ι ⊕ BorderVertex K m)
      (K.toPreAbstractSimplicialComplex.map Sum.inl ⊔
        ⨆ b : BorderVertex K m, PreAbstractSimplicialComplex.simplex (borderFacetSimplex b)) := by
  rfl

@[simp, grind =]
theorem mem_borderFacetPrecomplex_iff {K : AbstractSimplicialComplex ι} {m : ℕ}
    {τ : Finset (ι ⊕ BorderVertex K m)} :
    τ ∈ borderFacetPrecomplex K m ↔
      (∃ σ ∈ K, σ.map Function.Embedding.inl = τ) ∨
        ∃ b : BorderVertex K m, τ.Nonempty ∧ τ ⊆ borderFacetSimplex b := by
  let _ := Classical.typeDecidableEq (ι ⊕ BorderVertex K m)
  rw [borderFacetPrecomplex_def, PreAbstractSimplicialComplex.mem_sup,
    PreAbstractSimplicialComplex.mem_map_iff, mem_iSup_pre]
  apply or_congr
  · refine ⟨fun ⟨σ, hσ, himg⟩ ↦ ⟨σ, hσ, ?_⟩, fun ⟨σ, hσ, hmap⟩ ↦ ⟨σ, hσ, ?_⟩⟩
    · rw [← himg]; ext x; simp
    · rw [← hmap]; ext x; simp
  · exact exists_congr fun _ ↦ PreAbstractSimplicialComplex.mem_simplex

/-- Explicit border-facet simplicial complex $X'$ extending $K$ on vertex set
`ι ⊕ BorderVertex K m`. -/
def borderFacetExtension (K : AbstractSimplicialComplex ι) (m : ℕ) :
    AbstractSimplicialComplex (ι ⊕ BorderVertex K m) where
  toPreAbstractSimplicialComplex := borderFacetPrecomplex K m
  singleton_mem x := by
    change {x} ∈ borderFacetPrecomplex K m
    rw [mem_borderFacetPrecomplex_iff]
    cases x with
    | inl v => exact Or.inl ⟨{v}, K.singleton_mem v, by simp⟩
    | inr b =>
      refine Or.inr ⟨b, Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr ?_⟩
      simp

/-- Definitional equation for `borderFacetExtension`. -/
theorem borderFacetExtension_def (K : AbstractSimplicialComplex ι) (m : ℕ) :
    (borderFacetExtension K m).toPreAbstractSimplicialComplex = borderFacetPrecomplex K m := by
  rfl

@[simp, grind =]
theorem mem_borderFacetExtension_iff {K : AbstractSimplicialComplex ι} {m : ℕ}
    {τ : Finset (ι ⊕ BorderVertex K m)} :
    τ ∈ borderFacetExtension K m ↔
      (∃ σ ∈ K, σ.map Function.Embedding.inl = τ) ∨
        ∃ b : BorderVertex K m, τ.Nonempty ∧ τ ⊆ borderFacetSimplex b :=
  mem_borderFacetPrecomplex_iff

/-- `borderFacetExtension K m` contains $K$ as an induced subcomplex along `Sum.inl`. -/
theorem inl_mem_borderFacetExtension_iff {K : AbstractSimplicialComplex ι} {m : ℕ}
    {σ : Finset ι} :
    σ.map Function.Embedding.inl ∈ borderFacetExtension K m ↔ σ ∈ K := by
  rw [mem_borderFacetExtension_iff]
  refine ⟨?_, fun hσ ↦ Or.inl ⟨σ, hσ, rfl⟩⟩
  rintro (⟨σ', hσ', heq⟩ | ⟨b, hne, hsub⟩)
  · rwa [← Finset.map_injective Function.Embedding.inl heq]
  · have hσ_ne : σ.Nonempty := Finset.map_nonempty.mp hne
    have hσb : σ ⊆ b.1.1.1 := by
      intro v hv
      have hmem := hsub (Finset.mem_map_of_mem Function.Embedding.inl hv)
      rcases mem_borderFacetSimplex_iff.mp hmem with hinr | ⟨w, hw, hw_eq⟩
      · cases hinr
      · rwa [← Sum.inl.inj hw_eq]
    exact (K.isRelLowerSet_faces b.1.1.2).2 hσb hσ_ne

private def borderFacetCellMap (K : AbstractSimplicialComplex ι) {m : ℕ} (hm : 1 ≤ m) :
    K.RealizationCell m ⊕ BorderVertex K m → (borderFacetExtension K m).RealizationCell m
  | Sum.inl σ =>
    ⟨⟨σ.1.1.map Function.Embedding.inl, inl_mem_borderFacetExtension_iff.mpr σ.1.2⟩,
      by rw [Finset.card_map, σ.2]⟩
  | Sum.inr b =>
    ⟨⟨borderFacetSimplex b, mem_borderFacetExtension_iff.mpr
      (Or.inr ⟨b, Finset.card_pos.mp (by rw [card_borderFacetSimplex hm]; omega),
        Finset.Subset.refl _⟩)⟩,
      card_borderFacetSimplex hm b⟩

private theorem bijective_borderFacetCellMap (K : AbstractSimplicialComplex ι) {m : ℕ}
    (hm : 1 ≤ m) : Function.Bijective (borderFacetCellMap K hm) := by
  constructor
  · rintro (σ₁ | b₁) (σ₂ | b₂) heq
    · have hval : σ₁.1.1.map Function.Embedding.inl = σ₂.1.1.map Function.Embedding.inl :=
        congrArg (fun c ↦ c.1.1) heq
      exact congrArg Sum.inl
        (RealizationCell.ext (Finset.map_injective Function.Embedding.inl hval))
    · exfalso
      have hmem : Sum.inr b₂ ∈ σ₁.1.1.map Function.Embedding.inl := by
        have hval : σ₁.1.1.map Function.Embedding.inl = borderFacetSimplex b₂ :=
          congrArg (fun c ↦ c.1.1) heq
        rw [hval]; simp
      simp at hmem
    · exfalso
      have hmem : Sum.inr b₁ ∈ σ₂.1.1.map Function.Embedding.inl := by
        have hval : borderFacetSimplex b₁ = σ₂.1.1.map Function.Embedding.inl :=
          congrArg (fun c ↦ c.1.1) heq
        rw [← hval]; simp
      simp at hmem
    · have hmem : Sum.inr b₁ ∈ borderFacetSimplex b₂ := by
        have hval : borderFacetSimplex b₁ = borderFacetSimplex b₂ :=
          congrArg (fun c ↦ c.1.1) heq
        rw [← hval]; simp
      rcases mem_borderFacetSimplex_iff.mp hmem with hinr | ⟨_, _, hinl⟩
      · exact congrArg Sum.inr (Sum.inr.inj hinr)
      · cases hinl
  · intro c
    rcases mem_borderFacetExtension_iff.mp c.1.2 with ⟨σ, hσ, hmap⟩ | ⟨b, -, hsub⟩
    · have hcard : σ.card = m + 1 := by
        have hc := c.2
        rw [← hmap, Finset.card_map] at hc
        exact hc
      exact ⟨Sum.inl ⟨⟨σ, hσ⟩, hcard⟩, RealizationCell.ext hmap⟩
    · have heq : c.1.1 = borderFacetSimplex b :=
        Finset.eq_of_subset_of_card_le hsub (by rw [card_borderFacetSimplex hm, c.2])
      exact ⟨Sum.inr b, RealizationCell.ext heq.symm⟩

/-- Canonical decomposition of the $m$-cells of `borderFacetExtension K m` ($1 \le m$) into the
original $m$-cells of $K$ and the newly adjoined border facets indexed by `BorderVertex K m`. -/
def borderFacetCellEquiv (K : AbstractSimplicialComplex ι) {m : ℕ} (hm : 1 ≤ m) :
    K.RealizationCell m ⊕ BorderVertex K m ≃ (borderFacetExtension K m).RealizationCell m :=
  Equiv.ofBijective (borderFacetCellMap K hm) (bijective_borderFacetCellMap K hm)

@[simp, grind =]
theorem borderFacetCellEquiv_inl_val {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (σ : K.RealizationCell m) :
    (borderFacetCellEquiv K hm (Sum.inl σ)).1.1 = σ.1.1.map Function.Embedding.inl := by
  rfl

@[simp, grind =]
theorem borderFacetCellEquiv_inr_val {K : AbstractSimplicialComplex ι} {m : ℕ} (hm : 1 ≤ m)
    (b : BorderVertex K m) :
    (borderFacetCellEquiv K hm (Sum.inr b)).1.1 = borderFacetSimplex b := by
  rfl

/-- If $K$ is a simplicial $m$-complex ($1 \le m$), then its border-facet extension
`borderFacetExtension K m` is also a simplicial $m$-complex. -/
theorem isSimplicialMComplex_borderFacetExtension {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m) :
    IsSimplicialMComplex (borderFacetExtension K m) m := by
  have _ : Finite (TauCeti.SetLike.Face K) := hK.finite_face
  have hfin : (borderFacetExtension K m).faces.Finite := by
    have hsub : (borderFacetExtension K m).faces ⊆
        (fun σ : Finset ι ↦ σ.map Function.Embedding.inl) '' K.faces ∪
          ⋃ b : BorderVertex K m, (borderFacetSimplex b).powerset := by
      intro τ hτ
      rcases mem_borderFacetExtension_iff.mp hτ with ⟨σ, hσ, rfl⟩ | ⟨b, -, hsub⟩
      · exact Or.inl ⟨σ, hσ, rfl⟩
      · exact Or.inr (Set.mem_iUnion.mpr ⟨b, Finset.mem_powerset.mpr hsub⟩)
    exact ((hK.1.image _).union (Set.finite_iUnion fun _ ↦ Finset.finite_toSet _)).subset hsub
  obtain ⟨σ₀⟩ := hK.2.1
  refine ⟨hfin, ⟨borderFacetCellEquiv K hm (Sum.inl σ₀)⟩, ⟨fun c ↦ ?_⟩⟩
  rcases mem_borderFacetExtension_iff.mp c.1.2 with ⟨σ, hσ, hmap⟩ | ⟨b, -, hsub⟩
  · have hcard : σ.card = m + 2 := by
      have hc := c.2
      rw [← hmap, Finset.card_map] at hc
      exact hc
    exact hK.2.2.false ⟨⟨σ, hσ⟩, hcard⟩
  · have hle := (Finset.card_le_card hsub).trans_eq (card_borderFacetSimplex hm b)
    have hc := c.2
    omega

/-- Canonical embedding of an $(m - 1)$-cell of $K$ into `(borderFacetExtension K m).RealizationCell
(m - 1)` along `Sum.inl`. -/
def inlPrevCell (K : AbstractSimplicialComplex ι) {m : ℕ} (s : K.RealizationCell (m - 1)) :
    (borderFacetExtension K m).RealizationCell (m - 1) :=
  ⟨⟨s.1.1.map Function.Embedding.inl, inl_mem_borderFacetExtension_iff.mpr s.1.2⟩,
    by rw [Finset.card_map, s.2]⟩

@[simp, grind =]
theorem inlPrevCell_val (K : AbstractSimplicialComplex ι) {m : ℕ}
    (s : K.RealizationCell (m - 1)) :
    (inlPrevCell K s).1.1 = s.1.1.map Function.Embedding.inl := by
  rfl

/-- Characterization of $m$-cells in `borderFacetExtension K m` containing an embedded
$(m - 1)$-cell `inlPrevCell K s`. -/
theorem inlPrevCell_subset_borderFacetCellEquiv_iff {K : AbstractSimplicialComplex ι}
    {m : ℕ} (hm : 1 ≤ m) (s : K.RealizationCell (m - 1)) :
    ∀ u : K.RealizationCell m ⊕ BorderVertex K m,
      (inlPrevCell K s).1.1 ⊆ (borderFacetCellEquiv K hm u).1.1 ↔
        match u with
        | Sum.inl σ => s.1.1 ⊆ σ.1.1
        | Sum.inr b => b.1 = s
  | Sum.inl σ => by
    rw [inlPrevCell_val, borderFacetCellEquiv_inl_val, Finset.map_subset_map]
  | Sum.inr b => by
    rw [inlPrevCell_val, borderFacetCellEquiv_inr_val]
    refine ⟨fun hsub ↦ ?_, fun heq ↦ ?_⟩
    · have hsb : s.1.1 ⊆ b.1.1.1 := by
        intro v hv
        have hmem := hsub (Finset.mem_map_of_mem Function.Embedding.inl hv)
        rcases mem_borderFacetSimplex_iff.mp hmem with hinr | ⟨w, hw, hw_eq⟩
        · cases hinr
        · rwa [← Sum.inl.inj hw_eq]
      exact (RealizationCell.ext (Finset.eq_of_subset_of_card_le hsb
        (by rw [b.1.2, s.2]))).symm
    · rw [← heq]
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact mem_borderFacetSimplex_iff.mpr (Or.inr ⟨v, hv, rfl⟩)

/-- Every $(m - 1)$-cell $s$ of a non-branching simplicial $m$-complex $K$ ($1 \le m$) that is
contained in at least one $m$-cell of $K$ has exact coface degree $2$ in
`borderFacetExtension K m`. -/
theorem cofaceCount_inlPrevCell_borderFacetExtension_eq_two {K : AbstractSimplicialComplex ι}
    {m : ℕ} (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m) (hnb : IsNonBranching K m)
    (s : K.RealizationCell (m - 1)) (hact : ∃ σ : K.RealizationCell m, s.1.1 ⊆ σ.1.1) :
    cofaceCount (borderFacetExtension K m) (inlPrevCell K s) = 2 := by
  have _ : Finite (TauCeti.SetLike.Face K) := hK.finite_face
  have _ : Finite (TauCeti.SetLike.Face (borderFacetExtension K m)) :=
    (isSimplicialMComplex_borderFacetExtension hK hm).finite_face
  cases m with
  | zero => omega
  | succ n =>
    rw [cofaceCount_def]
    let e := borderFacetCellEquiv K hm
    have hset : {τ : (borderFacetExtension K (n + 1)).RealizationCell (n + 1) |
        (inlPrevCell K (m := n + 1) s).1.1 ⊆ τ.1.1} =
        e '' ((Sum.inl '' {σ : K.RealizationCell (n + 1) | s.1.1 ⊆ σ.1.1}) ∪
          (Sum.inr '' {b : BorderVertex K (n + 1) | b.1 = s})) := by
      ext τ
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_union]
      constructor
      · intro hsub
        refine ⟨e.symm τ, ?_, e.apply_symm_apply τ⟩
        have hiff := (inlPrevCell_subset_borderFacetCellEquiv_iff hm s (e.symm τ)).mp
          (by simpa [e] using hsub)
        rcases h : e.symm τ with σ | b
        · rw [h] at hiff; exact Or.inl ⟨σ, hiff, rfl⟩
        · rw [h] at hiff; exact Or.inr ⟨b, hiff, rfl⟩
      · rintro ⟨u, (⟨σ, hσ, rfl⟩ | ⟨b, hb, rfl⟩), rfl⟩
        · exact (inlPrevCell_subset_borderFacetCellEquiv_iff hm s (Sum.inl σ)).mpr hσ
        · exact (inlPrevCell_subset_borderFacetCellEquiv_iff hm s (Sum.inr b)).mpr hb
    have hdisj : Disjoint
        (Sum.inl '' {σ : K.RealizationCell (n + 1) | s.1.1 ⊆ σ.1.1} :
          Set (K.RealizationCell (n + 1) ⊕ BorderVertex K (n + 1)))
        (Sum.inr '' {b : BorderVertex K (n + 1) | b.1 = s}) := by
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨_, _, rfl⟩, ⟨_, _, hinr⟩⟩
      cases hinr
    change {τ : (borderFacetExtension K (n + 1)).RealizationCell (n + 1) |
        (inlPrevCell K (m := n + 1) s).1.1 ⊆ τ.1.1}.ncard = 2
    rw [hset, Set.ncard_image_of_injective _ e.injective,
      Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective]
    have hridge : K.toPreAbstractSimplicialComplex.IsRidge (n + 1) s.1.1 :=
      PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨s.1.2, s.2⟩
    have hcof_le : {σ : K.RealizationCell (n + 1) | s.1.1 ⊆ σ.1.1}.ncard ≤ 2 := by
      have heq := cofaceCount_eq_ncard_incidentFacets K hm s
      rw [cofaceCount_def] at heq
      change {σ : K.RealizationCell (n + 1) | s.1.1 ⊆ σ.1.1}.ncard = _ at heq
      rw [heq]
      have henc := hnb hridge
      rw [← Set.Finite.cast_ncard_eq
        (PreAbstractSimplicialComplex.finite_incidentFacets_of_finite_faces hK.1 (n + 1) s.1.1)]
        at henc
      exact Nat.cast_le.mp henc
    obtain ⟨σ₀, hσ₀⟩ := hact
    have hcof_pos : 1 ≤ {σ : K.RealizationCell (n + 1) | s.1.1 ⊆ σ.1.1}.ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨σ₀, hσ₀⟩
    by_cases hb : IsBoundaryFace K (n + 1) s.1.1
    · have hcof1 : {σ : K.RealizationCell (n + 1) | s.1.1 ⊆ σ.1.1}.ncard = 1 := by
        have heq := cofaceCount_eq_ncard_incidentFacets K hm s
        rw [cofaceCount_def] at heq
        change {σ : K.RealizationCell (n + 1) | s.1.1 ⊆ σ.1.1}.ncard = _ at heq
        rw [heq]
        exact ((PreAbstractSimplicialComplex.isBoundaryRidge_iff_ncard_of_finite hK.1).mp
          (K.isBoundaryRidge_iff.mp hb)).2
      have hb1 : {b : BorderVertex K (n + 1) | b.1 = s}.ncard = 1 := by
        have hsing : {b : BorderVertex K (n + 1) | b.1 = s} = {⟨s, hb⟩} := by
          ext b
          exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
        rw [hsing, Set.ncard_singleton]
      omega
    · have hcof_ne1 : {σ : K.RealizationCell (n + 1) | s.1.1 ⊆ σ.1.1}.ncard ≠ 1 := by
        intro h1
        apply hb
        rw [isBoundaryFace_iff, K.isBoundaryRidge_iff,
          PreAbstractSimplicialComplex.isBoundaryRidge_iff_ncard_of_finite hK.1]
        have heq := cofaceCount_eq_ncard_incidentFacets K hm s
        rw [cofaceCount_def] at heq
        change {σ : K.RealizationCell (n + 1) | s.1.1 ⊆ σ.1.1}.ncard = _ at heq
        exact ⟨hridge, heq ▸ h1⟩
      have hb0 : {b : BorderVertex K (n + 1) | b.1 = s} = ∅ := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun heq ↦ hb (heq ▸ b.2)
      rw [hb0, Set.ncard_empty]
      omega

/-- On a pure non-branching simplicial $m$-complex $K$ ($1 \le m$), every $(m - 1)$-cell of $K$ has
exact coface degree $2$ in `borderFacetExtension K m`. -/
theorem cofaceCount_inlPrevCell_borderFacetExtension_eq_two_of_isPure
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m)
    (hnb : IsNonBranching K m) (hpure : K.toPreAbstractSimplicialComplex.IsPure m)
    (s : K.RealizationCell (m - 1)) :
    cofaceCount (borderFacetExtension K m) (inlPrevCell K s) = 2 := by
  obtain ⟨τ, hτK, hsτ, hτcard⟩ := hpure.exists_coface s.1.2
  exact cofaceCount_inlPrevCell_borderFacetExtension_eq_two hK hm hnb s ⟨⟨⟨τ, hτK⟩, hτcard⟩, hsτ⟩

/-- Two embedded original $m$-cells in `borderFacetExtension K m` are lower adjacent if and only if
they are lower adjacent in $K$. -/
theorem lowerAdjacent_borderFacetExtension_inl_inl_iff {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (σ τ : K.RealizationCell m) :
    LowerAdjacent (borderFacetExtension K m)
        (borderFacetCellEquiv K hm (Sum.inl σ))
        (borderFacetCellEquiv K hm (Sum.inl τ)) ↔
      LowerAdjacent K σ τ := by
  rw [lowerAdjacent_iff, lowerAdjacent_iff]
  refine and_congr ⟨fun h heq ↦ h (congrArg (borderFacetCellEquiv K hm) (congrArg Sum.inl heq)),
    fun h heq ↦ h (Sum.inl.inj ((borderFacetCellEquiv K hm).injective heq))⟩ ?_
  constructor
  · rintro ⟨ρ, hρ_mem, hρ_card, hρσ, hρτ⟩
    classical
    have hρ_inl : ∀ x ∈ ρ, ∃ v ∈ σ.1.1, Sum.inl v = x := by
      intro x hx
      have hxσ := hρσ hx
      rw [borderFacetCellEquiv_inl_val, Finset.mem_map] at hxσ
      exact hxσ
    let pre : Finset ι := σ.1.1.filter fun v ↦ Sum.inl v ∈ ρ
    have hmap : pre.map Function.Embedding.inl = ρ := by
      ext x
      simp only [pre, Finset.mem_map, Function.Embedding.inl_apply, Finset.mem_filter]
      refine ⟨fun ⟨v, ⟨_, hv⟩, hvx⟩ ↦ hvx ▸ hv, fun hx ↦ ?_⟩
      obtain ⟨v, hvσ, hvx⟩ := hρ_inl x hx
      exact ⟨v, ⟨hvσ, hvx ▸ hx⟩, hvx⟩
    have hpreK : pre ∈ K := inl_mem_borderFacetExtension_iff.mp (hmap.symm ▸ hρ_mem)
    have hpre_card : pre.card = m := by
      rw [← Finset.card_map Function.Embedding.inl, hmap, hρ_card]
    have hpreσ : pre ⊆ σ.1.1 := by
      rw [← Finset.map_subset_map (f := Function.Embedding.inl), hmap]; exact hρσ
    have hpreτ : pre ⊆ τ.1.1 := by
      rw [← Finset.map_subset_map (f := Function.Embedding.inl), hmap]; exact hρτ
    exact ⟨pre, hpreK, hpre_card, hpreσ, hpreτ⟩
  · rintro ⟨r, hrK, hrcard, hrσ, hrτ⟩
    refine ⟨r.map Function.Embedding.inl, inl_mem_borderFacetExtension_iff.mpr hrK,
      by rw [Finset.card_map, hrcard], ?_, ?_⟩
    · rw [borderFacetCellEquiv_inl_val, Finset.map_subset_map]; exact hrσ
    · rw [borderFacetCellEquiv_inl_val, Finset.map_subset_map]; exact hrτ

/-- An original $m$-cell $\sigma$ and a border facet $\sigma_b$ are lower adjacent in
`borderFacetExtension K m` if and only if $b \subseteq \sigma$. -/
theorem lowerAdjacent_borderFacetExtension_inl_inr_iff {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (σ : K.RealizationCell m) (b : BorderVertex K m) :
    LowerAdjacent (borderFacetExtension K m)
        (borderFacetCellEquiv K hm (Sum.inl σ))
        (borderFacetCellEquiv K hm (Sum.inr b)) ↔
      b.1.1.1 ⊆ σ.1.1 := by
  rw [lowerAdjacent_iff]
  have hne : borderFacetCellEquiv K hm (Sum.inl σ) ≠ borderFacetCellEquiv K hm (Sum.inr b) :=
    fun h ↦ by cases (borderFacetCellEquiv K hm).injective h
  constructor
  · rintro ⟨-, ρ, -, hρ_card, hρσ, hρb⟩
    have hρ_sub : ρ ⊆ b.1.1.1.map Function.Embedding.inl := by
      intro x hx
      have hxσ := hρσ hx
      rw [borderFacetCellEquiv_inl_val, Finset.mem_map] at hxσ
      obtain ⟨v, _, rfl⟩ := hxσ
      have hxb := hρb hx
      rw [borderFacetCellEquiv_inr_val, mem_borderFacetSimplex_iff] at hxb
      rcases hxb with hinr | ⟨w, hw, hw_eq⟩
      · cases hinr
      · rw [← Sum.inl.inj hw_eq]
        exact Finset.mem_map_of_mem Function.Embedding.inl hw
    have hρ_eq : ρ = b.1.1.1.map Function.Embedding.inl :=
      Finset.eq_of_subset_of_card_le hρ_sub (by rw [Finset.card_map, b.1.2, hρ_card]; omega)
    rw [hρ_eq, borderFacetCellEquiv_inl_val, Finset.map_subset_map] at hρσ
    exact hρσ
  · intro hbσ
    refine ⟨hne, b.1.1.1.map Function.Embedding.inl, inl_mem_borderFacetExtension_iff.mpr b.1.1.2,
      by rw [Finset.card_map, b.1.2]; omega, ?_, ?_⟩
    · rw [borderFacetCellEquiv_inl_val, Finset.map_subset_map]; exact hbσ
    · rw [borderFacetCellEquiv_inr_val]
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨v, hv, rfl⟩
      exact mem_borderFacetSimplex_iff.mpr (Or.inr ⟨v, hv, rfl⟩)

/-- Distinct border facets are never lower adjacent in `borderFacetExtension K m`. -/
theorem not_lowerAdjacent_borderFacetExtension_inr_inr {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (b₁ b₂ : BorderVertex K m) :
    ¬ LowerAdjacent (borderFacetExtension K m)
        (borderFacetCellEquiv K hm (Sum.inr b₁))
        (borderFacetCellEquiv K hm (Sum.inr b₂)) := by
  rintro ⟨hne, ρ, -, hρ_card, hρ₁, hρ₂⟩
  rw [borderFacetCellEquiv_inr_val] at hρ₁ hρ₂
  have hb_ne : b₁ ≠ b₂ := fun h ↦ hne (congrArg (fun b ↦ borderFacetCellEquiv K hm (Sum.inr b)) h)
  have hsub₁ : ρ ⊆ b₁.1.1.1.map Function.Embedding.inl := by
    intro x hx
    rcases mem_borderFacetSimplex_iff.mp (hρ₁ hx) with rfl | ⟨v, hv, rfl⟩
    · rcases mem_borderFacetSimplex_iff.mp (hρ₂ hx) with hinr | ⟨_, _, hinl⟩
      · exact (hb_ne (Sum.inr.inj hinr)).elim
      · cases hinl
    · exact Finset.mem_map_of_mem Function.Embedding.inl hv
  have hsub₂ : ρ ⊆ b₂.1.1.1.map Function.Embedding.inl := by
    intro x hx
    rcases mem_borderFacetSimplex_iff.mp (hρ₂ hx) with rfl | ⟨v, hv, rfl⟩
    · rcases mem_borderFacetSimplex_iff.mp (hρ₁ hx) with hinr | ⟨_, _, hinl⟩
      · exact (hb_ne (Sum.inr.inj hinr).symm).elim
      · cases hinl
    · exact Finset.mem_map_of_mem Function.Embedding.inl hv
  have heq₁ : ρ = b₁.1.1.1.map Function.Embedding.inl :=
    Finset.eq_of_subset_of_card_le hsub₁ (by rw [Finset.card_map, b₁.1.2, hρ_card]; omega)
  have heq₂ : ρ = b₂.1.1.1.map Function.Embedding.inl :=
    Finset.eq_of_subset_of_card_le hsub₂ (by rw [Finset.card_map, b₂.1.2, hρ_card]; omega)
  exact hb_ne (Subtype.ext (RealizationCell.ext
    (Finset.map_injective Function.Embedding.inl (heq₁.symm.trans heq₂))))

end BorderFacetExtension

/-! ### 2. Ridge-edge bijection, level cuts $C_i$, sweep quotient $h[f]$, and discrete coarea -/

section SweepAndCoarea

/-- Symmetric predicate on unordered pairs `Sym2 (L.RealizationCell m)` encoding lower adjacency
$\sigma \sim \tau$. -/
def IsLowerAdjPair {α : Type*} (L : AbstractSimplicialComplex α) {m : ℕ} :
    Sym2 (L.RealizationCell m) → Prop :=
  Sym2.lift ⟨LowerAdjacent L, fun _ _ ↦ propext ⟨LowerAdjacent.symm, LowerAdjacent.symm⟩⟩

@[simp, grind =]
theorem isLowerAdjPair_mk {α : Type*} (L : AbstractSimplicialComplex α) {m : ℕ}
    (u v : L.RealizationCell m) :
    IsLowerAdjPair L s(u, v) ↔ LowerAdjacent L u v := by
  rfl

/-- Subtype of unordered lower-adjacent $m$-cell pairs $\{\sigma, \tau\}$ in $L$. -/
abbrev LowerAdjEdge {α : Type*} (L : AbstractSimplicialComplex α) (m : ℕ) : Type _ :=
  {p : Sym2 (L.RealizationCell m) // IsLowerAdjPair L p}

/-- Absolute difference $\lvert g(u)^2 - g(v)^2 \rvert$ across an unordered pair $s(u, v)$. -/
def edgeSqDiff {α : Type*} (g : α → ℝ) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun u v ↦ |g u ^ 2 - g v ^ 2|, fun u v ↦ abs_sub_comm (g u ^ 2) (g v ^ 2)⟩

@[simp, grind =]
theorem edgeSqDiff_mk {α : Type*} (g : α → ℝ) (u v : α) :
    edgeSqDiff g s(u, v) = |g u ^ 2 - g v ^ 2| := by
  rfl

/-- Subtype of $(m - 1)$-cells of $K$ that are faces of at least one $m$-cell of $K$. -/
abbrev ActivePrevCell {ι : Type u} (K : AbstractSimplicialComplex ι) (m : ℕ) : Type u :=
  {ρ : K.RealizationCell (m - 1) // ∃ σ : K.RealizationCell m, ρ.1.1 ⊆ σ.1.1}

private theorem existsUnique_lowerAdjEdge_of_activePrevCell {ι : Type u}
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m)
    (hnb : IsNonBranching K m) (ρ : ActivePrevCell K m) :
    ∃! e : LowerAdjEdge (borderFacetExtension K m) m,
      ∀ w : (borderFacetExtension K m).RealizationCell m,
        w ∈ e.1 ↔ (inlPrevCell K ρ.1).1.1 ⊆ w.1.1 := by
  have hcof := cofaceCount_inlPrevCell_borderFacetExtension_eq_two hK hm hnb ρ.1 ρ.2
  cases m with
  | zero => omega
  | succ n =>
    rw [cofaceCount_def, Set.ncard_eq_two] at hcof
    obtain ⟨u, v, hne, hset⟩ := hcof
    have hu : (inlPrevCell K ρ.1).1.1 ⊆ u.1.1 := by
      have h : u ∈ ({u, v} : Set _) := Set.mem_insert u {v}
      rw [← hset] at h; exact h
    have hv : (inlPrevCell K ρ.1).1.1 ⊆ v.1.1 := by
      have h : v ∈ ({u, v} : Set _) := Set.mem_insert_of_mem u (Set.mem_singleton v)
      rw [← hset] at h; exact h
    have hadj : LowerAdjacent (borderFacetExtension K (n + 1)) u v :=
      ⟨hne, (inlPrevCell K ρ.1).1.1, (inlPrevCell K ρ.1).1.2, (inlPrevCell K ρ.1).2, hu, hv⟩
    refine ⟨⟨s(u, v), hadj⟩, fun w ↦ ?_, fun e he ↦ Subtype.ext (Sym2.ext fun w ↦ ?_)⟩
    · have hw : w ∈ ({u, v} : Set _) ↔ (inlPrevCell K ρ.1).1.1 ⊆ w.1.1 := by rw [← hset]; rfl
      simpa [Sym2.mem_iff] using hw
    · rw [he w]
      have hw : w ∈ ({u, v} : Set _) ↔ (inlPrevCell K ρ.1).1.1 ⊆ w.1.1 := by rw [← hset]; rfl
      simpa [Sym2.mem_iff] using hw.symm

private def activeRidgeEdgeMap {ι : Type u} {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m) (hnb : IsNonBranching K m)
    (ρ : ActivePrevCell K m) : LowerAdjEdge (borderFacetExtension K m) m :=
  (existsUnique_lowerAdjEdge_of_activePrevCell hK hm hnb ρ).choose

private theorem mem_activeRidgeEdgeMap_iff {ι : Type u} {K : AbstractSimplicialComplex ι}
    {m : ℕ} (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m) (hnb : IsNonBranching K m)
    (ρ : ActivePrevCell K m) (w : (borderFacetExtension K m).RealizationCell m) :
    w ∈ (activeRidgeEdgeMap hK hm hnb ρ).1 ↔ (inlPrevCell K ρ.1).1.1 ⊆ w.1.1 :=
  (existsUnique_lowerAdjEdge_of_activePrevCell hK hm hnb ρ).choose_spec.1 w

private theorem bijective_activeRidgeEdgeMap {ι : Type u} {K : AbstractSimplicialComplex ι}
    {m : ℕ} (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m) (hnb : IsNonBranching K m) :
    Function.Bijective (activeRidgeEdgeMap hK hm hnb) := by
  constructor
  · intro ρ₁ ρ₂ heq
    let e := activeRidgeEdgeMap hK hm hnb ρ₁
    obtain ⟨u, v, huv⟩ := Sym2.exists.mp ⟨e.1, rfl⟩
    have hadj : LowerAdjacent (borderFacetExtension K m) u v := by
      have h := e.2; rw [huv] at h; exact h
    have hu_mem₁ : u ∈ (activeRidgeEdgeMap hK hm hnb ρ₁).1 := by
      change u ∈ e.1; rw [huv]; exact Sym2.mem_mk_left u v
    have hv_mem₁ : v ∈ (activeRidgeEdgeMap hK hm hnb ρ₁).1 := by
      change v ∈ e.1; rw [huv]; exact Sym2.mem_mk_right u v
    have hu₁ : (inlPrevCell K ρ₁.1).1.1 ⊆ u.1.1 :=
      (mem_activeRidgeEdgeMap_iff hK hm hnb ρ₁ u).mp hu_mem₁
    have hv₁ : (inlPrevCell K ρ₁.1).1.1 ⊆ v.1.1 :=
      (mem_activeRidgeEdgeMap_iff hK hm hnb ρ₁ v).mp hv_mem₁
    have hu₂ : (inlPrevCell K ρ₂.1).1.1 ⊆ u.1.1 :=
      (mem_activeRidgeEdgeMap_iff hK hm hnb ρ₂ u).mp (heq ▸ hu_mem₁)
    have hv₂ : (inlPrevCell K ρ₂.1).1.1 ⊆ v.1.1 :=
      (mem_activeRidgeEdgeMap_iff hK hm hnb ρ₂ v).mp (heq ▸ hv_mem₁)
    let _ := Classical.typeDecidableEq (ι ⊕ BorderVertex K m)
    have hc₁ : (inlPrevCell K ρ₁.1).1.1.card = m := by rw [(inlPrevCell K ρ₁.1).2]; omega
    have hc₂ : (inlPrevCell K ρ₂.1).1.1.card = m := by rw [(inlPrevCell K ρ₂.1).2]; omega
    have heq_inter := (hadj.eq_inter hc₁ hu₁ hv₁).trans (hadj.eq_inter hc₂ hu₂ hv₂).symm
    exact Subtype.ext (RealizationCell.ext
      (Finset.map_injective Function.Embedding.inl heq_inter))
  · intro e
    obtain ⟨u, v, huv⟩ := Sym2.exists.mp ⟨e.1, rfl⟩
    have hadj : LowerAdjacent (borderFacetExtension K m) u v := by
      have h := e.2; rw [huv] at h; exact h
    have hex_ρ : ∃ ρ : ActivePrevCell K m,
        (inlPrevCell K ρ.1).1.1 ⊆ u.1.1 ∧ (inlPrevCell K ρ.1).1.1 ⊆ v.1.1 := by
      rcases hu_eq : (borderFacetCellEquiv K hm).symm u with σ | b <;>
        rcases hv_eq : (borderFacetCellEquiv K hm).symm v with τ | b'
      · have hu' : u = borderFacetCellEquiv K hm (Sum.inl σ) := by
          rw [← hu_eq, Equiv.apply_symm_apply]
        have hv' : v = borderFacetCellEquiv K hm (Sum.inl τ) := by
          rw [← hv_eq, Equiv.apply_symm_apply]
        have hadj' : LowerAdjacent K σ τ :=
          (lowerAdjacent_borderFacetExtension_inl_inl_iff hm σ τ).mp (hu' ▸ hv' ▸ hadj)
        obtain ⟨-, r, hrK, hrc, hrσ, hrτ⟩ := lowerAdjacent_iff.mp hadj'
        let ρ₀ : K.RealizationCell (m - 1) := ⟨⟨r, hrK⟩, by dsimp; omega⟩
        exact ⟨⟨ρ₀, ⟨σ, hrσ⟩⟩,
          hu' ▸ (inlPrevCell_subset_borderFacetCellEquiv_iff hm ρ₀ (Sum.inl σ)).mpr hrσ,
          hv' ▸ (inlPrevCell_subset_borderFacetCellEquiv_iff hm ρ₀ (Sum.inl τ)).mpr hrτ⟩
      · have hu' : u = borderFacetCellEquiv K hm (Sum.inl σ) := by
          rw [← hu_eq, Equiv.apply_symm_apply]
        have hv' : v = borderFacetCellEquiv K hm (Sum.inr b') := by
          rw [← hv_eq, Equiv.apply_symm_apply]
        have hbσ : b'.1.1.1 ⊆ σ.1.1 :=
          (lowerAdjacent_borderFacetExtension_inl_inr_iff hm σ b').mp (hu' ▸ hv' ▸ hadj)
        exact ⟨⟨b'.1, ⟨σ, hbσ⟩⟩,
          hu' ▸ (inlPrevCell_subset_borderFacetCellEquiv_iff hm b'.1 (Sum.inl σ)).mpr hbσ,
          hv' ▸ (inlPrevCell_subset_borderFacetCellEquiv_iff hm b'.1 (Sum.inr b')).mpr rfl⟩
      · have hu' : u = borderFacetCellEquiv K hm (Sum.inr b) := by
          rw [← hu_eq, Equiv.apply_symm_apply]
        have hv' : v = borderFacetCellEquiv K hm (Sum.inl τ) := by
          rw [← hv_eq, Equiv.apply_symm_apply]
        have hbτ : b.1.1.1 ⊆ τ.1.1 :=
          (lowerAdjacent_borderFacetExtension_inl_inr_iff hm τ b).mp (hv' ▸ hu' ▸ hadj.symm)
        exact ⟨⟨b.1, ⟨τ, hbτ⟩⟩,
          hu' ▸ (inlPrevCell_subset_borderFacetCellEquiv_iff hm b.1 (Sum.inr b)).mpr rfl,
          hv' ▸ (inlPrevCell_subset_borderFacetCellEquiv_iff hm b.1 (Sum.inl τ)).mpr hbτ⟩
      · exfalso
        have hu' : u = borderFacetCellEquiv K hm (Sum.inr b) := by
          rw [← hu_eq, Equiv.apply_symm_apply]
        have hv' : v = borderFacetCellEquiv K hm (Sum.inr b') := by
          rw [← hv_eq, Equiv.apply_symm_apply]
        exact not_lowerAdjacent_borderFacetExtension_inr_inr hm b b' (hu' ▸ hv' ▸ hadj)
    obtain ⟨ρ, huρ, hvρ⟩ := hex_ρ
    refine ⟨ρ, ?_⟩
    have huniq := (existsUnique_lowerAdjEdge_of_activePrevCell hK hm hnb ρ).choose_spec.2
    refine (huniq e ?_).symm
    have hcof := cofaceCount_inlPrevCell_borderFacetExtension_eq_two hK hm hnb ρ.1 ρ.2
    have hfin_set : {w : (borderFacetExtension K m).RealizationCell m |
        (inlPrevCell K ρ.1).1.1 ⊆ w.1.1}.Finite := by
      have _ : Finite (TauCeti.SetLike.Face (borderFacetExtension K m)) :=
        (isSimplicialMComplex_borderFacetExtension hK hm).finite_face
      exact Set.toFinite _
    have hpair_sub : ({u, v} : Set ((borderFacetExtension K m).RealizationCell m)) ⊆
        {w | (inlPrevCell K ρ.1).1.1 ⊆ w.1.1} := by
      rintro w (rfl | rfl)
      · exact huρ
      · exact hvρ
    have hncard2 : {w : (borderFacetExtension K m).RealizationCell m |
        (inlPrevCell K ρ.1).1.1 ⊆ w.1.1}.ncard = 2 := by
      cases m with
      | zero => omega
      | succ n => simpa [cofaceCount_def] using hcof
    have hset_eq : ({u, v} : Set ((borderFacetExtension K m).RealizationCell m)) =
        {w | (inlPrevCell K ρ.1).1.1 ⊆ w.1.1} :=
      Set.eq_of_subset_of_ncard_le hpair_sub (by rw [hncard2, Set.ncard_pair hadj.1]) hfin_set
    intro w
    have hw : w ∈ ({u, v} : Set _) ↔ (inlPrevCell K ρ.1).1.1 ⊆ w.1.1 := by
      rw [hset_eq]; rfl
    rw [huv]
    simpa [Sym2.mem_iff] using hw

/-- Canonical bijection between active $(m - 1)$-cells of a non-branching simplicial $m$-complex $K$
($1 \le m$) and unordered lower-adjacent $m$-cell pairs in `borderFacetExtension K m`. -/
def activeRidgeEdgeEquiv {ι : Type u} {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m) (hnb : IsNonBranching K m) :
    ActivePrevCell K m ≃ LowerAdjEdge (borderFacetExtension K m) m :=
  Equiv.ofBijective (activeRidgeEdgeMap hK hm hnb) (bijective_activeRidgeEdgeMap hK hm hnb)

/-- Membership characterization for `activeRidgeEdgeEquiv`. -/
theorem mem_activeRidgeEdgeEquiv_iff {ι : Type u} {K : AbstractSimplicialComplex ι}
    {m : ℕ} (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m) (hnb : IsNonBranching K m)
    (ρ : ActivePrevCell K m) (w : (borderFacetExtension K m).RealizationCell m) :
    w ∈ (activeRidgeEdgeEquiv hK hm hnb ρ).1 ↔ (inlPrevCell K ρ.1).1.1 ⊆ w.1.1 :=
  mem_activeRidgeEdgeMap_iff hK hm hnb ρ w

variable {ι : Type u}

/-- Nonnegative extension of $\lvert f \rvert$ from `K.HilbertChain m` ($1 \le m$) to all
$m$-cells of `borderFacetExtension K m`, assigning $\lvert f(\sigma) \rvert$ to original $m$-cells
and $0$ to border facets. -/
def borderExtendAbs (K : AbstractSimplicialComplex ι) {m : ℕ} (hm : 1 ≤ m)
    (f : K.HilbertChain m) (w : (borderFacetExtension K m).RealizationCell m) : ℝ :=
  match (borderFacetCellEquiv K hm).symm w with
  | Sum.inl σ => |f σ|
  | Sum.inr _ => 0

@[simp, grind =]
theorem borderExtendAbs_inl (K : AbstractSimplicialComplex ι) {m : ℕ} (hm : 1 ≤ m)
    (f : K.HilbertChain m) (σ : K.RealizationCell m) :
    borderExtendAbs K hm f (borderFacetCellEquiv K hm (Sum.inl σ)) = |f σ| := by
  simp [borderExtendAbs]

@[simp, grind =]
theorem borderExtendAbs_inr (K : AbstractSimplicialComplex ι) {m : ℕ} (hm : 1 ≤ m)
    (f : K.HilbertChain m) (b : BorderVertex K m) :
    borderExtendAbs K hm f (borderFacetCellEquiv K hm (Sum.inr b)) = 0 := by
  simp [borderExtendAbs]

/-- Enumeration `Fin (Nat.card (K.RealizationCell m)) ≃ K.RealizationCell m` ordering the $m$-cells
of $K$ in nondecreasing order of $\lvert f(\sigma) \rvert$. -/
def sortedCellEquiv (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (f : K.HilbertChain m) :
    Fin (Nat.card (K.RealizationCell m)) ≃ K.RealizationCell m :=
  let e₀ := (Finite.equivFin (K.RealizationCell m)).symm
  (Tuple.sort (fun i ↦ |f (e₀ i)|)).trans e₀

/-- Monotonicity of $\lvert f(\sigma_i) \rvert$ along `sortedCellEquiv K f`. -/
theorem monotone_abs_sortedCellEquiv (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (f : K.HilbertChain m) :
    Monotone (fun i ↦ |f (sortedCellEquiv K f i)|) := by
  exact Tuple.monotone_sort (fun i ↦ |f ((Finite.equivFin (K.RealizationCell m)).symm i)|)

/-- Extended sorted nonnegative value sequence $0 = g_0 \le g_1 \le \dots \le g_N$ indexed by
`Fin (Nat.card (K.RealizationCell m) + 1)`, with $g_0 = 0$ (border facets) and
$g_{i + 1} = \lvert f(\sigma_{i + 1}) \rvert$. -/
def sortedExtVal (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (f : K.HilbertChain m) : Fin (Nat.card (K.RealizationCell m) + 1) → ℝ :=
  Fin.cases 0 (fun i ↦ |f (sortedCellEquiv K f i)|)

@[simp, grind =]
theorem sortedExtVal_zero (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {m : ℕ} (f : K.HilbertChain m) :
    sortedExtVal K f 0 = 0 := by
  simp [sortedExtVal]

@[simp, grind =]
theorem sortedExtVal_succ (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {m : ℕ} (f : K.HilbertChain m) (i : Fin (Nat.card (K.RealizationCell m))) :
    sortedExtVal K f i.succ = |f (sortedCellEquiv K f i)| := by
  simp [sortedExtVal]

/-- Monotonicity of `sortedExtVal K f` on `Fin (Nat.card (K.RealizationCell m) + 1)`. -/
theorem monotone_sortedExtVal (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {m : ℕ} (f : K.HilbertChain m) :
    Monotone (sortedExtVal K f) := by
  intro a b
  refine Fin.cases ?_ (fun i ↦ ?_) a
  · refine Fin.cases ?_ (fun j ↦ ?_) b
    · intro _; exact le_rfl
    · intro _; simp [abs_nonneg]
  · refine Fin.cases ?_ (fun j ↦ ?_) b
    · intro hab; exact absurd hab (not_le_of_gt (Fin.succ_pos i))
    · intro hij
      simp only [sortedExtVal_succ]
      exact monotone_abs_sortedCellEquiv K f (Fin.succ_le_succ_iff.mp hij)

private def cellRank (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hm : 1 ≤ m) (f : K.HilbertChain m)
    (w : (borderFacetExtension K m).RealizationCell m) :
    Fin (Nat.card (K.RealizationCell m) + 1) :=
  match (borderFacetCellEquiv K hm).symm w with
  | Sum.inl σ => ((sortedCellEquiv K f).symm σ).succ
  | Sum.inr _ => 0

private theorem sortedExtVal_cellRank (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hm : 1 ≤ m) (f : K.HilbertChain m)
    (w : (borderFacetExtension K m).RealizationCell m) :
    sortedExtVal K f (cellRank K hm f w) = borderExtendAbs K hm f w := by
  dsimp only [cellRank, borderExtendAbs]
  rcases (borderFacetCellEquiv K hm).symm w with σ | b <;> simp

/-- Superlevel set $\{\sigma_k : i \le k\} \subseteq \mathcal{C}_m(X')$ at sweep threshold
`i : Fin (Nat.card (K.RealizationCell m))`. -/
def upperLevelCells (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hm : 1 ≤ m) (f : K.HilbertChain m) (i : Fin (Nat.card (K.RealizationCell m))) :
    Set ((borderFacetExtension K m).RealizationCell m) :=
  {w | ∃ k : Fin (Nat.card (K.RealizationCell m)),
    i ≤ k ∧ w = borderFacetCellEquiv K hm (Sum.inl (sortedCellEquiv K f k))}

private theorem mem_upperLevelCells_iff_cellRank {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hm : 1 ≤ m) (f : K.HilbertChain m)
    (i : Fin (Nat.card (K.RealizationCell m)))
    (w : (borderFacetExtension K m).RealizationCell m) :
    w ∈ upperLevelCells K hm f i ↔ i.succ ≤ cellRank K hm f w := by
  dsimp only [upperLevelCells, cellRank]
  constructor
  · rintro ⟨k, hik, rfl⟩
    simp [hik]
  · intro hle
    rcases hw : (borderFacetCellEquiv K hm).symm w with σ | b
    · rw [hw] at hle
      refine ⟨(sortedCellEquiv K f).symm σ, Fin.succ_le_succ_iff.mp hle, ?_⟩
      simp [← hw]
    · rw [hw] at hle
      exact absurd hle (not_le_of_gt (Fin.succ_pos i))

/-- Level-set edge cut $C_i$ in `borderFacetExtension K m` separating lower cells ($\le i$,
including all border facets) from upper cells ($> i$). -/
def levelCut (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hm : 1 ≤ m) (f : K.HilbertChain m) (i : Fin (Nat.card (K.RealizationCell m))) :
    Set (Sym2 ((borderFacetExtension K m).RealizationCell m)) :=
  {p | IsLowerAdjPair (borderFacetExtension K m) p ∧
    ∃ u v : (borderFacetExtension K m).RealizationCell m,
      p = s(u, v) ∧ u ∉ upperLevelCells K hm f i ∧ v ∈ upperLevelCells K hm f i}

/-- Sweep Cheeger quotient $h[f] = \min_{0 \le i < N} \lvert C_i \rvert / (N - i)$ of a Hilbert
$m$-chain $f$ on $K$. -/
def sweepCheeger (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hm : 1 ≤ m) (f : K.HilbertChain m) : ℝ :=
  sInf ((fun i : Fin (Nat.card (K.RealizationCell m)) ↦
    ((levelCut K hm f i).ncard : ℝ) /
      ((Nat.card (K.RealizationCell m) - (i : ℕ) : ℕ) : ℝ)) '' Set.univ)

/-- Definitional equation for `sweepCheeger`. -/
theorem sweepCheeger_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {m : ℕ} (hm : 1 ≤ m) (f : K.HilbertChain m) :
    sweepCheeger K hm f =
      sInf ((fun i : Fin (Nat.card (K.RealizationCell m)) ↦
        ((levelCut K hm f i).ncard : ℝ) /
          ((Nat.card (K.RealizationCell m) - (i : ℕ) : ℕ) : ℝ)) '' Set.univ) := by
  rfl

/-- Nonnegativity of `sweepCheeger K hm f`. -/
theorem sweepCheeger_nonneg (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {m : ℕ} (hm : 1 ≤ m) (f : K.HilbertChain m) :
    0 ≤ sweepCheeger K hm f := by
  rw [sweepCheeger_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_, -, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Upper bound on `sweepCheeger K hm f` at every sweep index $i$. -/
theorem sweepCheeger_le_cut_div (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hm : 1 ≤ m) (f : K.HilbertChain m)
    (i : Fin (Nat.card (K.RealizationCell m))) :
    sweepCheeger K hm f ≤
      ((levelCut K hm f i).ncard : ℝ) /
        ((Nat.card (K.RealizationCell m) - (i : ℕ) : ℕ) : ℝ) := by
  rw [sweepCheeger_def]
  refine csInf_le ⟨0, ?_⟩ ⟨i, Set.mem_univ i, rfl⟩
  rintro _ ⟨_, -, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

section WithLinearOrder

variable [LinearOrder ι]

private theorem zmod2_eq_one_of_ne_zero' {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  revert a; decide

private theorem boundary_zmod2_apply_card_mod2 {K : AbstractSimplicialComplex ι} {n : ℕ}
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) (n + 1)) (ρ : K.RealizationCell n) :
    TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ ρ =
      ((ϕ.support.filter (fun σ ↦ ρ.1.1 ⊆ σ.1.1)).card : ZMod 2) := by
  classical
  have hϕ_sum : (∑ σ ∈ ϕ.support, Finsupp.single σ (1 : ZMod 2)) = ϕ := by
    ext τ
    rw [Finsupp.finsetSum_apply]
    by_cases hτ : τ ∈ ϕ.support
    · rw [Finset.sum_eq_single τ
        (fun η _ hne ↦ Finsupp.single_eq_of_ne hne.symm)
        (fun h ↦ (h hτ).elim), Finsupp.single_eq_same,
        zmod2_eq_one_of_ne_zero' (Finsupp.mem_support_iff.mp hτ)]
    · rw [Finset.sum_eq_zero fun η hη ↦
        Finsupp.single_eq_of_ne (fun heq : τ = η ↦ hτ (heq ▸ hη))]
      exact (Finsupp.notMem_support_iff.mp hτ).symm
  conv_lhs => rw [← hϕ_sum]
  rw [map_sum, Finsupp.finsetSum_apply,
    ← Finset.sum_filter_add_sum_filter_not ϕ.support (fun σ ↦ ρ.1.1 ⊆ σ.1.1)]
  have hzero : ∑ σ ∈ ϕ.support.filter (fun σ ↦ ¬ ρ.1.1 ⊆ σ.1.1),
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n (Finsupp.single σ 1) ρ = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset (ZMod 2) σ ρ
        (Finset.mem_filter.mp hσ).2]
  have hone : ∀ σ ∈ ϕ.support.filter (fun σ ↦ ρ.1.1 ⊆ σ.1.1),
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n (Finsupp.single σ 1) ρ = 1 := by
    intro σ hσ
    obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset ρ).mpr (Finset.mem_filter.mp hσ).2
    rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    have hneg : (-1 : ZMod 2) = 1 := by decide
    simp [hneg]
  rw [hzero, add_zero, Finset.sum_congr rfl hone, Finset.sum_const, nsmul_one]

/-- Sweep quotient lower bound ($h[f] \ge h_m(K)$, line 386): on any non-branching simplicial
$m$-complex $K$ ($1 \le m$), every level cut $C_i$ realizes the $\mathbb{Z}_2$-boundary support of
the superlevel $m$-chain $\phi_i = \sum_{k \ge i} \sigma_k$, yielding
`boundaryCheeger K m ≤ sweepCheeger K hm f`. -/
theorem boundaryCheeger_le_sweepCheeger {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m)
    (hnb : IsNonBranching K m) (f : K.HilbertChain m) :
    boundaryCheeger K m ≤ sweepCheeger K hm f := by
  classical
  have hNpos : 0 < Nat.card (K.RealizationCell m) := Nat.card_pos_iff.mpr ⟨hK.2.1, inferInstance⟩
  let i₀ : Fin (Nat.card (K.RealizationCell m)) := ⟨0, hNpos⟩
  rw [sweepCheeger_def]
  refine le_csInf ⟨_, ⟨i₀, Set.mem_univ i₀, rfl⟩⟩ ?_
  rintro _ ⟨i, -, rfl⟩
  dsimp only
  let S : Finset (K.RealizationCell m) :=
    (Finset.Ici i).map (sortedCellEquiv K f).toEmbedding
  let ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) m :=
    ∑ σ ∈ S, Finsupp.single σ 1
  have hsupp : ϕ.support = S := by
    ext σ
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply]
    by_cases hσ : σ ∈ S
    · rw [Finset.sum_eq_single σ
        (fun τ _ hne ↦ Finsupp.single_eq_of_ne hne.symm)
        (fun h ↦ (h hσ).elim), Finsupp.single_eq_same]
      simp [hσ]
    · rw [Finset.sum_eq_zero fun τ hτ ↦
        Finsupp.single_eq_of_ne (fun heq : σ = τ ↦ hσ (heq ▸ hτ))]
      simp [hσ]
  have hScard : S.card = Nat.card (K.RealizationCell m) - (i : ℕ) := by
    simp [S, Fin.card_Ici]
  have hϕ_norm : chainHammingNorm ϕ = Nat.card (K.RealizationCell m) - (i : ℕ) := by
    rw [chainHammingNorm_def, hsupp, hScard]
  have hϕ_ne : ϕ ≠ 0 := fun h0 ↦ by
    have hnorm0 : chainHammingNorm ϕ = 0 := chainHammingNorm_eq_zero_iff.mpr h0
    rw [hϕ_norm] at hnorm0
    omega
  have hcut_eq : (levelCut K hm f i).ncard =
      prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) m ϕ) := by
    cases m with
    | zero => omega
    | succ n =>
      have _ : Finite (TauCeti.SetLike.Face (borderFacetExtension K (n + 1))) :=
        (isSimplicialMComplex_borderFacetExtension hK hm).finite_face
      let eqv := activeRidgeEdgeEquiv hK hm hnb
      have hinl_mem_upper : ∀ σ : K.RealizationCell (n + 1),
          borderFacetCellEquiv K hm (Sum.inl σ) ∈ upperLevelCells K hm f i ↔ σ ∈ S := by
        intro σ
        simp only [upperLevelCells, S, Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_Ici,
          Equiv.toEmbedding_apply]
        refine ⟨fun ⟨k, hik, heq⟩ ↦
            ⟨k, hik, (Sum.inl.inj ((borderFacetCellEquiv K hm).injective heq)).symm⟩,
          fun ⟨k, hik, heq⟩ ↦
            ⟨k, hik, congrArg (fun x ↦ borderFacetCellEquiv K hm (Sum.inl x)) heq.symm⟩⟩
      have hbij_set : levelCut K hm f i =
          (fun ρ : ActivePrevCell K (n + 1) ↦ (eqv ρ).1) ''
            {ρ : ActivePrevCell K (n + 1) |
              ρ.1 ∈ (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support} := by
        ext p
        constructor
        · rintro ⟨hadj, u, v, rfl, hu, hv⟩
          let ρ := eqv.symm ⟨s(u, v), hadj⟩
          have heqv_ρ : (eqv ρ).1 = s(u, v) := congrArg Subtype.val (eqv.apply_symm_apply _)
          refine ⟨ρ, ?_, heqv_ρ⟩
          change ρ.1 ∈ (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support
          rw [Finsupp.mem_support_iff, boundary_zmod2_apply_card_mod2, hsupp]
          have hmem_w : ∀ w, w ∈ ({u, v} : Set _) ↔ (inlPrevCell K ρ.1).1.1 ⊆ w.1.1 := by
            intro w
            have hw := mem_activeRidgeEdgeEquiv_iff hK hm hnb ρ w
            rw [heqv_ρ] at hw
            simpa [Sym2.mem_iff] using hw
          have hS_sub : (S.filter (fun σ ↦ ρ.1.1.1 ⊆ σ.1.1)).card = 1 := by
            have hfilter_eq : S.filter (fun σ ↦ ρ.1.1.1 ⊆ σ.1.1) =
                S.filter (fun σ ↦ borderFacetCellEquiv K hm (Sum.inl σ) = v) := by
              ext σ
              simp only [Finset.mem_filter, and_congr_right_iff]
              intro hσS
              have hσ_up : borderFacetCellEquiv K hm (Sum.inl σ) ∈ upperLevelCells K hm f i :=
                (hinl_mem_upper σ).mpr hσS
              have hsub_iff :=
                (inlPrevCell_subset_borderFacetCellEquiv_iff hm ρ.1 (Sum.inl σ)).symm
              dsimp only at hsub_iff
              rw [hsub_iff, ← hmem_w, Set.mem_insert_iff, Set.mem_singleton_iff]
              exact ⟨fun h ↦ h.resolve_left (fun heq ↦ hu (heq ▸ hσ_up)), Or.inr⟩
            rcases hv with ⟨k, hik, rfl⟩
            have hsing : S.filter (fun σ ↦ borderFacetCellEquiv K hm (Sum.inl σ) =
                borderFacetCellEquiv K hm (Sum.inl (sortedCellEquiv K f k))) =
                {sortedCellEquiv K f k} := by
              ext σ
              simp only [Finset.mem_filter, Finset.mem_singleton]
              refine ⟨fun ⟨_, heq⟩ ↦ Sum.inl.inj ((borderFacetCellEquiv K hm).injective heq), ?_⟩
              rintro rfl
              exact ⟨Finset.mem_map.mpr ⟨k, Finset.mem_Ici.mpr hik, rfl⟩, rfl⟩
            rw [hfilter_eq, hsing, Finset.card_singleton]
          rw [hS_sub]
          decide
        · rintro ⟨ρ, hρ_supp, rfl⟩
          change ρ.1 ∈ (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support at hρ_supp
          rw [Finsupp.mem_support_iff, boundary_zmod2_apply_card_mod2, hsupp] at hρ_supp
          obtain ⟨u, v, huv⟩ := Sym2.exists.mp ⟨(eqv ρ).1, rfl⟩
          have hadj : LowerAdjacent (borderFacetExtension K (n + 1)) u v := by
            simpa [huv] using (eqv ρ).2
          have hmem_w : ∀ w, (w = u ∨ w = v) ↔ (inlPrevCell K ρ.1).1.1 ⊆ w.1.1 := by
            intro w
            have hw := mem_activeRidgeEdgeEquiv_iff hK hm hnb ρ w
            rw [huv, Sym2.mem_iff] at hw
            exact hw
          have hnot_same : ¬ (u ∈ upperLevelCells K hm f i ↔ v ∈ upperLevelCells K hm f i) := by
            intro hiff
            apply hρ_supp
            by_cases hu_up : u ∈ upperLevelCells K hm f i
            · have hv_up : v ∈ upperLevelCells K hm f i := hiff.mp hu_up
              rcases hu_up with ⟨k₁, hk₁, rfl⟩
              rcases hv_up with ⟨k₂, hk₂, rfl⟩
              have hne_σ : sortedCellEquiv K f k₁ ≠ sortedCellEquiv K f k₂ := fun h ↦
                hadj.1 (congrArg (fun x ↦ borderFacetCellEquiv K hm (Sum.inl x)) h)
              have hpair : S.filter (fun σ ↦ ρ.1.1.1 ⊆ σ.1.1) =
                  {sortedCellEquiv K f k₁, sortedCellEquiv K f k₂} := by
                ext σ
                simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                constructor
                · rintro ⟨_, hsub⟩
                  have hw := (hmem_w (borderFacetCellEquiv K hm (Sum.inl σ))).mpr
                    ((inlPrevCell_subset_borderFacetCellEquiv_iff hm ρ.1 (Sum.inl σ)).mpr hsub)
                  exact hw.imp
                    (fun h ↦ Sum.inl.inj ((borderFacetCellEquiv K hm).injective h))
                    (fun h ↦ Sum.inl.inj ((borderFacetCellEquiv K hm).injective h))
                · rintro (rfl | rfl)
                  · exact ⟨Finset.mem_map.mpr ⟨k₁, Finset.mem_Ici.mpr hk₁, rfl⟩,
                      (inlPrevCell_subset_borderFacetCellEquiv_iff hm ρ.1 _).mp
                        ((hmem_w _).mp (Or.inl rfl))⟩
                  · exact ⟨Finset.mem_map.mpr ⟨k₂, Finset.mem_Ici.mpr hk₂, rfl⟩,
                      (inlPrevCell_subset_borderFacetCellEquiv_iff hm ρ.1 _).mp
                        ((hmem_w _).mp (Or.inr rfl))⟩
              rw [hpair, Finset.card_pair hne_σ]
              decide
            · have hv_not : v ∉ upperLevelCells K hm f i := fun hv_up ↦ hu_up (hiff.mpr hv_up)
              have hemp : S.filter (fun σ ↦ ρ.1.1.1 ⊆ σ.1.1) = ∅ := by
                ext σ
                simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                intro hσS hsub
                have hσ_up : borderFacetCellEquiv K hm (Sum.inl σ) ∈ upperLevelCells K hm f i :=
                  (hinl_mem_upper σ).mpr hσS
                rcases (hmem_w (borderFacetCellEquiv K hm (Sum.inl σ))).mpr
                    ((inlPrevCell_subset_borderFacetCellEquiv_iff hm ρ.1 (Sum.inl σ)).mpr hsub)
                  with heq | heq
                · exact hu_up (heq ▸ hσ_up)
                · exact hv_not (heq ▸ hσ_up)
              rw [hemp, Finset.card_empty, Nat.cast_zero]
          refine ⟨(eqv ρ).2, ?_⟩
          by_cases hu_up : u ∈ upperLevelCells K hm f i
          · have hv_not : v ∉ upperLevelCells K hm f i := fun hv_up ↦
              hnot_same ⟨fun _ ↦ hv_up, fun _ ↦ hu_up⟩
            exact ⟨v, u, huv.trans Sym2.eq_swap, hv_not, hu_up⟩
          · have hv_up : v ∈ upperLevelCells K hm f i := by
              by_contra hv_not
              exact hnot_same ⟨fun h ↦ (hu_up h).elim, fun h ↦ (hv_not h).elim⟩
            exact ⟨u, v, huv, hu_up, hv_up⟩
      have hinj_eqv : Function.Injective (fun ρ : ActivePrevCell K (n + 1) ↦ (eqv ρ).1) :=
        Subtype.val_injective.comp eqv.injective
      have hsupp_act : ∀ r ∈ (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support,
          ∃ σ : K.RealizationCell (n + 1), r.1.1 ⊆ σ.1.1 := by
        intro r hr
        rw [Finsupp.mem_support_iff, boundary_zmod2_apply_card_mod2] at hr
        have hpos : 0 < (ϕ.support.filter (fun σ ↦ r.1.1 ⊆ σ.1.1)).card := by
          by_contra h0
          rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hr
          exact hr rfl
        obtain ⟨σ, hσ⟩ := Finset.card_pos.mp hpos
        exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩
      have hncard_supp :
          {ρ : ActivePrevCell K (n + 1) |
            ρ.1 ∈ (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support}.ncard =
          (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support.card := by
        rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _
          (Subtype.val_injective : Function.Injective (Subtype.val : ActivePrevCell K (n + 1) → _))]
        congr 1
        ext r
        simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe]
        exact ⟨fun ⟨ρ, hρ, hr⟩ ↦ hr ▸ hρ, fun hr ↦ ⟨⟨r, hsupp_act r hr⟩, hr, rfl⟩⟩
      change (levelCut K hm f i).ncard =
        (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support.card
      rw [hbij_set, Set.ncard_image_of_injective _ hinj_eqv, hncard_supp]
  rw [hcut_eq, ← hϕ_norm]
  exact boundaryCheeger_top_le_div hK hϕ_ne

end WithLinearOrder

private theorem abs_sub_eq_sum_fin_diff {N : ℕ} {h : Fin (N + 1) → ℝ} (hmono : Monotone h)
    (a b : Fin (N + 1)) :
    |h a - h b| =
      ∑ i : Fin N, (h i.succ - h i.castSucc) *
        (if (a ≤ i.castSucc ∧ i.succ ≤ b) ∨ (b ≤ i.castSucc ∧ i.succ ≤ a) then 1 else 0) := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, this b a (le_of_not_ge hab)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    by_cases h1 : b ≤ i.castSucc ∧ i.succ ≤ a <;>
      by_cases h2 : a ≤ i.castSucc ∧ i.succ ≤ b <;> simp [h1, h2]
  rw [abs_of_nonpos (sub_nonpos.mpr (hmono hab)), neg_sub]
  have hor_iff : ∀ i : Fin N,
      ((a ≤ i.castSucc ∧ i.succ ≤ b) ∨ (b ≤ i.castSucc ∧ i.succ ≤ a)) ↔
        ((a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ)) := by
    intro i
    have hnot : ¬ (b ≤ i.castSucc ∧ i.succ ≤ a) := by
      rintro ⟨hbi, hia⟩
      have h1 : (b : ℕ) ≤ (i : ℕ) := hbi
      have h2 : (i : ℕ) + 1 ≤ (a : ℕ) := hia
      have h3 : (a : ℕ) ≤ (b : ℕ) := hab
      omega
    rw [or_iff_left hnot]
    change ((a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) + 1 ≤ (b : ℕ)) ↔ _
    omega
  simp_rw [hor_iff]
  let H : ℕ → ℝ := fun k ↦ if hk : k < N + 1 then h ⟨k, hk⟩ else 0
  have hcongr :
      (∑ i : Fin N, (h i.succ - h i.castSucc) *
        if (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ) then (1 : ℝ) else 0) =
      ∑ i : Fin N, (H ((i : ℕ) + 1) - H (i : ℕ)) *
        if (a : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) < (b : ℕ) then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 : (i : ℕ) + 1 < N + 1 := Nat.succ_lt_succ i.2
    have hi0 : (i : ℕ) < N + 1 := Nat.lt_succ_of_lt i.2
    simp only [H, hi1, hi0, ↓reduceDIte]
    rfl
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun k ↦
    (H (k + 1) - H k) * if (a : ℕ) ≤ k ∧ k < (b : ℕ) then (1 : ℝ) else 0) N]
  have hfilt_sum :
      (∑ k ∈ Finset.range N,
        (H (k + 1) - H k) * if (a : ℕ) ≤ k ∧ k < (b : ℕ) then (1 : ℝ) else 0) =
      ∑ k ∈ Finset.Ico (a : ℕ) (b : ℕ), (H (k + 1) - H k) := by
    have hfilt : (Finset.range N).filter (fun k ↦ (a : ℕ) ≤ k ∧ k < (b : ℕ)) =
        Finset.Ico (a : ℕ) (b : ℕ) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      have hbN : (b : ℕ) < N + 1 := b.2
      omega
    rw [← hfilt, Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [hfilt_sum, Finset.sum_Ico_sub H hab]
  simp only [H, b.2, a.2, ↓reduceDIte]

/-- Exact discrete coarea identity on `borderFacetExtension K m` (lines 404–410): the sum of
$\lvert f(\sigma)^2 - f(\tau)^2 \rvert$ over all unordered lower-adjacent $m$-cell pairs in $X'$
equals $\sum_{i = 0}^{N - 1} (g_{i + 1}^2 - g_i^2) \lvert C_i \rvert$. -/
theorem coarea_borderFacetExtension {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m)
    (f : K.HilbertChain m) :
    (∑ᶠ e : LowerAdjEdge (borderFacetExtension K m) m,
      edgeSqDiff (borderExtendAbs K hm f) e.1) =
      ∑ i : Fin (Nat.card (K.RealizationCell m)),
        (sortedExtVal K f i.succ ^ 2 - sortedExtVal K f i.castSucc ^ 2) *
          ((levelCut K hm f i).ncard : ℝ) := by
  classical
  have _ : Finite (TauCeti.SetLike.Face (borderFacetExtension K m)) :=
    (isSimplicialMComplex_borderFacetExtension hK hm).finite_face
  let _ := Fintype.ofFinite (LowerAdjEdge (borderFacetExtension K m) m)
  rw [finsum_eq_sum_of_fintype]
  have hmono_sq : Monotone (fun j ↦ sortedExtVal K f j ^ 2) := by
    intro j₁ j₂ hj
    have hnonneg : 0 ≤ sortedExtVal K f j₁ := by
      have h0 : sortedExtVal K f 0 ≤ sortedExtVal K f j₁ :=
        monotone_sortedExtVal K f (Fin.zero_le j₁)
      simpa using h0
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hnonneg,
      abs_of_nonneg (hnonneg.trans (monotone_sortedExtVal K f hj))]; exact
      monotone_sortedExtVal K f hj)
  have hedge : ∀ e : LowerAdjEdge (borderFacetExtension K m) m,
      edgeSqDiff (borderExtendAbs K hm f) e.1 =
        ∑ i : Fin (Nat.card (K.RealizationCell m)),
          (sortedExtVal K f i.succ ^ 2 - sortedExtVal K f i.castSucc ^ 2) *
            if e.1 ∈ levelCut K hm f i then 1 else 0 := by
    intro e
    obtain ⟨u, v, huv⟩ := Sym2.exists.mp ⟨e.1, rfl⟩
    rw [huv, edgeSqDiff_mk, ← sortedExtVal_cellRank K hm f u, ← sortedExtVal_cellRank K hm f v,
      abs_sub_eq_sum_fin_diff hmono_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    have hmem_cut : s(u, v) ∈ levelCut K hm f i ↔
        (cellRank K hm f u ≤ i.castSucc ∧ i.succ ≤ cellRank K hm f v) ∨
          (cellRank K hm f v ≤ i.castSucc ∧ i.succ ≤ cellRank K hm f u) := by
      rw [levelCut, Set.mem_ofPred_eq]
      have hadj : IsLowerAdjPair (borderFacetExtension K m) s(u, v) := huv ▸ e.2
      simp only [hadj, true_and, Sym2.eq_iff, mem_upperLevelCells_iff_cellRank]
      have hlt_iff : ∀ r : Fin (Nat.card (K.RealizationCell m) + 1),
          ¬ i.succ ≤ r ↔ r ≤ i.castSucc := fun r ↦ by
        change ¬ ((i : ℕ) + 1 ≤ (r : ℕ)) ↔ (r : ℕ) ≤ (i : ℕ)
        omega
      constructor
      · rintro ⟨u', v', (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hu', hv'⟩
        · exact Or.inl ⟨(hlt_iff _).mp hu', hv'⟩
        · exact Or.inr ⟨(hlt_iff _).mp hu', hv'⟩
      · rintro (⟨hu', hv'⟩ | ⟨hv', hu'⟩)
        · exact ⟨u, v, Or.inl ⟨rfl, rfl⟩, (hlt_iff _).mpr hu', hv'⟩
        · exact ⟨v, u, Or.inr ⟨rfl, rfl⟩, (hlt_iff _).mpr hv', hu'⟩
    by_cases hc : s(u, v) ∈ levelCut K hm f i
    · simp [hc, hmem_cut.mp hc]
    · have hnc : ¬ ((cellRank K hm f u ≤ i.castSucc ∧ i.succ ≤ cellRank K hm f v) ∨
          (cellRank K hm f v ≤ i.castSucc ∧ i.succ ≤ cellRank K hm f u)) :=
        fun h ↦ hc (hmem_cut.mpr h)
      simp [hc, hnc]
  simp_rw [hedge]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_boole]
  congr 1
  rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _
    (Subtype.val_injective :
      Function.Injective (Subtype.val : LowerAdjEdge (borderFacetExtension K m) m → _))]
  congr 1
  ext p
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨e, he, hp⟩ ↦ hp ▸ he, fun hp ↦ ⟨⟨p, hp.1⟩, hp, rfl⟩⟩

/-- Summation-by-parts norm identity (lines 412–419):
$\sum_{i = 0}^{N - 1} (g_{i + 1}^2 - g_i^2)(N - i) = \lVert f \rVert_2^2$. -/
theorem sum_sortedExtVal_diff_mul_sub {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (f : K.HilbertChain m) :
    (∑ i : Fin (Nat.card (K.RealizationCell m)),
      (sortedExtVal K f i.succ ^ 2 - sortedExtVal K f i.castSucc ^ 2) *
        ((Nat.card (K.RealizationCell m) - (i : ℕ) : ℕ) : ℝ)) = ‖f‖ ^ 2 := by
  let _ := Fintype.ofFinite (K.RealizationCell m)
  let N := Nat.card (K.RealizationCell m)
  let Φ : ℕ → ℝ := fun k ↦
    if hk : k < N + 1 then sortedExtVal K f ⟨k, hk⟩ ^ 2 * ((N - k : ℕ) : ℝ) else 0
  have hsplit : ∀ i : Fin N,
      (sortedExtVal K f i.succ ^ 2 - sortedExtVal K f i.castSucc ^ 2) *
        ((N - (i : ℕ) : ℕ) : ℝ) =
      (Φ ((i : ℕ) + 1) - Φ (i : ℕ)) + sortedExtVal K f i.succ ^ 2 := by
    intro i
    have hi1 : (i : ℕ) + 1 < N + 1 := Nat.succ_lt_succ i.2
    have hi0 : (i : ℕ) < N + 1 := Nat.lt_succ_of_lt i.2
    have hi_le : (i : ℕ) + 1 ≤ N := i.2
    have hsub1 : ((N - ((i : ℕ) + 1) : ℕ) : ℝ) = (N : ℝ) - ((i : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub hi_le, Nat.cast_add, Nat.cast_one]
      ring
    have hsub0 : ((N - (i : ℕ) : ℕ) : ℝ) = (N : ℝ) - ((i : ℕ) : ℝ) :=
      Nat.cast_sub i.2.le
    simp only [Φ, hi1, hi0, ↓reduceDIte]
    change (sortedExtVal K f i.succ ^ 2 - sortedExtVal K f i.castSucc ^ 2) *
        ((N - (i : ℕ) : ℕ) : ℝ) =
      (sortedExtVal K f i.succ ^ 2 * ((N - ((i : ℕ) + 1) : ℕ) : ℝ) -
        sortedExtVal K f i.castSucc ^ 2 * ((N - (i : ℕ) : ℕ) : ℝ)) +
        sortedExtVal K f i.succ ^ 2
    rw [hsub1, hsub0]
    ring
  change (∑ i : Fin N,
      (sortedExtVal K f i.succ ^ 2 - sortedExtVal K f i.castSucc ^ 2) *
        ((N - (i : ℕ) : ℕ) : ℝ)) = ‖f‖ ^ 2
  simp_rw [hsplit, Finset.sum_add_distrib]
  have htel : (∑ i : Fin N, (Φ ((i : ℕ) + 1) - Φ (i : ℕ))) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Φ (k + 1) - Φ k) N, Finset.sum_range_sub Φ N]
    have hN : N < N + 1 := Nat.lt_succ_self N
    have h0 : 0 < N + 1 := Nat.succ_pos N
    simp only [Φ, hN, h0, ↓reduceDIte, Nat.sub_self, Nat.cast_zero, mul_zero]
    change 0 - sortedExtVal K f 0 ^ 2 * ↑(N - 0) = 0
    rw [sortedExtVal_zero, zero_pow (by decide), zero_mul, sub_self]
  rw [htel, zero_add]
  have hnorm : ‖f‖ ^ 2 = ∑ σ : K.RealizationCell m, (f σ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq]
  rw [hnorm, ← (sortedCellEquiv K f).sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]

end SweepAndCoarea

end Papers.arxiv_1209_5091

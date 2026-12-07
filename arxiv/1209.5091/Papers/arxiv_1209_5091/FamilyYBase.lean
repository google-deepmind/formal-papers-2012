module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.IteratedStellar

/-!
# Recursive Construction and Topological Structure of Family $Y_k$

Recursive construction of the iterated inner-facet stellar-subdivision simplicial $m$-ball family
$Y_k$ ($1 \le m$, $1 \le k$) from Section 2.6 (`arXiv:1209.5091`, *A Cheeger-type inequality on
simplicial complexes* by John Steenbergen, Caroline Klivans, and Sayan Mukherjee), together with
purity, finiteness, combinatorial ball preservation (`IsCombinatorialBall`, `IsSimplicialBall`),
non-branching, and orientability (`IsOrientablePseudomanifold`, `IsOrientableMComplex`).

## Main declarations

- **Recursive construction of $Y_k$** (`Papers.arxiv_1209_5091`):
  `centralVertex`, `supVertex`, `freshVertex`, `innerFacetsFinset`, `outerFacetsFinset`,
  `innerSubdivisionPairs`, `subdivideInnerStep`, `familyYPreAux`, `familyYPre`, `familyYVert`,
  `familyY`, `liftYCell`.
- **Topological and orientation properties** (`Papers.arxiv_1209_5091`):
  `isCombinatorialBall_familyYPre`, `isNonBranching_familyY`, `isOrientablePseudomanifold_familyY`,
  `isSimplicialMComplex_familyY`, `isOrientableMComplex_familyY`, `isSimplicialBall_familyY`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.6 (lines 525–539): recursive definition of $Y_k$ via iterated stellar subdivision
    of inner $m$-simplices containing the central vertex $v$ (`centralVertex m = m + 1`),
    preserving outer $m$-simplices and the simplicial $m$-ball property.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex PreAbstractSimplicialComplex

/-! ### 1. Recursive construction of the stellar-subdivision family $Y_k$ -/

section FamilyYConstruction

/-- Central vertex $v_* = m + 1$ introduced in the first stellar subdivision $Y_1$ of $\Sigma^m$
on `{0, ..., m}` (`Finset.range (m + 1)`). -/
def centralVertex (m : ℕ) : ℕ := m + 1

/-- Definitional equation for `centralVertex`. -/
theorem centralVertex_def (m : ℕ) : centralVertex m = m + 1 := by rfl

/-- Strict upper bound on all vertices appearing in faces of a finite precomplex on `ℕ`. -/
def supVertex (P : PreAbstractSimplicialComplex ℕ) : ℕ :=
  let _ := Classical.propDecidable
  let _ := instDecidableEqNat
  if h : P.faces.Finite then (h.toFinset.sup id).sup (· + 1) else 0

/-- Fresh vertex `supVertex P + idx` assigned to an indexed inner $m$-simplex of `P`. -/
def freshVertex (P : PreAbstractSimplicialComplex ℕ) (idx : ℕ) : ℕ :=
  supVertex P + idx

/-- Definitional equation for `freshVertex`. -/
theorem freshVertex_def (P : PreAbstractSimplicialComplex ℕ) (idx : ℕ) :
    freshVertex P idx = supVertex P + idx := by rfl

/-- Every vertex appearing in a face of a finite precomplex `P` on `ℕ` is strictly below
`supVertex P`. -/
theorem lt_supVertex_of_mem {P : PreAbstractSimplicialComplex ℕ} (hfin : P.faces.Finite)
    {τ : Finset ℕ} (hτ : τ ∈ P) {x : ℕ} (hx : x ∈ τ) : x < supVertex P := by
  let _ := Classical.propDecidable
  let _ := instDecidableEqNat
  change x < dite P.faces.Finite (fun h ↦ (h.toFinset.sup id).sup (· + 1)) (fun _ ↦ 0)
  rw [dite_eq_left hfin]
  have h1 : x + 1 ≤ τ.sup (· + 1) := Finset.le_sup (f := (· + 1)) hx
  have h2 : τ.sup (· + 1) ≤ (hfin.toFinset.sup id).sup (· + 1) :=
    Finset.sup_mono (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hτ))
  exact lt_of_lt_of_le (Nat.lt_succ_self x) (h1.trans h2)

/-- No fresh vertex `freshVertex P idx` lies in any face of the finite precomplex `P`. -/
theorem freshVertex_notMem_of_mem {P : PreAbstractSimplicialComplex ℕ} (hfin : P.faces.Finite)
    (idx : ℕ) {τ : Finset ℕ} (hτ : τ ∈ P) : freshVertex P idx ∉ τ := fun hmem ↦ by
  have hlt := lt_supVertex_of_mem hfin hτ hmem
  rw [freshVertex_def] at hlt
  omega

private theorem freshVertex_singleton_notMem {P : PreAbstractSimplicialComplex ℕ}
    (hfin : P.faces.Finite) (idx : ℕ) : ({freshVertex P idx} : Finset ℕ) ∉ P :=
  singleton_notMem_iff_forall_notMem.mpr fun _ hτ ↦ freshVertex_notMem_of_mem hfin idx hτ

/-- Injectivity of `freshVertex P` in the index `idx`. -/
theorem freshVertex_injective (P : PreAbstractSimplicialComplex ℕ) :
    Function.Injective (freshVertex P) := fun _ _ h ↦ by
  rw [freshVertex_def, freshVertex_def] at h
  omega

/-- Finite set of inner $m$-simplices of `P` (faces `σ ∈ P` of cardinality `m + 1` containing
`centralVertex m`, returning `∅` if `P` is infinite). -/
def innerFacetsFinset (m : ℕ) (P : PreAbstractSimplicialComplex ℕ) : Finset (Finset ℕ) :=
  let _ := Classical.propDecidable
  if h : P.faces.Finite then
    h.toFinset.filter (fun σ ↦ σ.card = m + 1 ∧ centralVertex m ∈ σ)
  else ∅

/-- Finite set of outer $m$-simplices of `P` (faces `σ ∈ P` of cardinality `m + 1` not containing
`centralVertex m`, returning `∅` if `P` is infinite). -/
def outerFacetsFinset (m : ℕ) (P : PreAbstractSimplicialComplex ℕ) : Finset (Finset ℕ) :=
  let _ := Classical.propDecidable
  if h : P.faces.Finite then
    h.toFinset.filter (fun σ ↦ σ.card = m + 1 ∧ centralVertex m ∉ σ)
  else ∅

@[simp, grind =]
theorem mem_innerFacetsFinset_iff {m : ℕ} {P : PreAbstractSimplicialComplex ℕ}
    (hfin : P.faces.Finite) {σ : Finset ℕ} :
    σ ∈ innerFacetsFinset m P ↔ σ ∈ P ∧ σ.card = m + 1 ∧ centralVertex m ∈ σ := by
  let _ := Classical.propDecidable
  change σ ∈ dite P.faces.Finite
    (fun h ↦ h.toFinset.filter (fun σ ↦ σ.card = m + 1 ∧ centralVertex m ∈ σ)) (fun _ ↦ ∅) ↔ _
  rw [dite_eq_left hfin, Finset.mem_filter, hfin.mem_toFinset]
  rfl

@[simp, grind =]
theorem mem_outerFacetsFinset_iff {m : ℕ} {P : PreAbstractSimplicialComplex ℕ}
    (hfin : P.faces.Finite) {σ : Finset ℕ} :
    σ ∈ outerFacetsFinset m P ↔ σ ∈ P ∧ σ.card = m + 1 ∧ centralVertex m ∉ σ := by
  let _ := Classical.propDecidable
  change σ ∈ dite P.faces.Finite
    (fun h ↦ h.toFinset.filter (fun σ ↦ σ.card = m + 1 ∧ centralVertex m ∉ σ)) (fun _ ↦ ∅) ↔ _
  rw [dite_eq_left hfin, Finset.mem_filter, hfin.mem_toFinset]
  rfl

/-- Ordered list of `(σ, freshVertex P idx)` pairs subdividing every inner $m$-simplex of `P`
(`(innerFacetsFinset m P).toList.zipIdx`). -/
def innerSubdivisionPairs (m : ℕ) (P : PreAbstractSimplicialComplex ℕ) : List (Finset ℕ × ℕ) :=
  (innerFacetsFinset m P).toList.zipIdx.map fun p ↦ (p.1, freshVertex P p.2)

/-- One step of the $Y_k$ construction: subdivide all inner $m$-simplices of `P` along
`innerSubdivisionPairs m P`. -/
def subdivideInnerStep (m : ℕ) (P : PreAbstractSimplicialComplex ℕ) :
    PreAbstractSimplicialComplex ℕ :=
  iteratedStellarSubdivision P (innerSubdivisionPairs m P)

/-- Definitional equation for `subdivideInnerStep`. -/
theorem subdivideInnerStep_def (m : ℕ) (P : PreAbstractSimplicialComplex ℕ) :
    subdivideInnerStep m P = iteratedStellarSubdivision P (innerSubdivisionPairs m P) := by
  rfl

private theorem innerSubdivisionPairs_map_fst (m : ℕ) (P : PreAbstractSimplicialComplex ℕ) :
    (innerSubdivisionPairs m P).map Prod.fst = (innerFacetsFinset m P).toList := by
  rw [innerSubdivisionPairs, List.map_map]
  exact List.zipIdx_map_fst 0 (innerFacetsFinset m P).toList

/-- The list `innerSubdivisionPairs m P` has length `(innerFacetsFinset m P).card`. -/
theorem innerSubdivisionPairs_length (m : ℕ) (P : PreAbstractSimplicialComplex ℕ) :
    (innerSubdivisionPairs m P).length = (innerFacetsFinset m P).card := by
  rw [innerSubdivisionPairs, List.length_map, List.length_zipIdx, Finset.length_toList]

/-- The list `innerSubdivisionPairs m P` is duplicate-free. -/
theorem innerSubdivisionPairs_nodup {m : ℕ} (P : PreAbstractSimplicialComplex ℕ) :
    (innerSubdivisionPairs m P).Nodup :=
  List.Nodup.of_map Prod.fst ((innerSubdivisionPairs_map_fst m P) ▸ Finset.nodup_toList _)

/-- Every pair `(σ, w)` in `innerSubdivisionPairs m P` comes from `σ ∈ innerFacetsFinset m P` and
some fresh vertex `w = freshVertex P i`. -/
theorem mem_innerSubdivisionPairs_iff {m : ℕ} {P : PreAbstractSimplicialComplex ℕ}
    {σ : Finset ℕ} {w : ℕ} :
    (σ, w) ∈ innerSubdivisionPairs m P →
      σ ∈ innerFacetsFinset m P ∧ ∃ i, w = freshVertex P i := fun hp ↦ by
  obtain ⟨⟨σ', i⟩, hmem, heq⟩ := List.mem_map.mp hp
  obtain ⟨hi, hσ'⟩ := List.mem_zipIdx' hmem
  have h1 : σ' = σ := congrArg Prod.fst heq
  have h2 : freshVertex P i = w := congrArg Prod.snd heq
  exact ⟨Finset.mem_toList.mp (h1 ▸ hσ' ▸ List.getElem_mem hi), i, h2.symm⟩

/-- Pairs in `innerSubdivisionPairs m P` are uniquely determined by their second coordinate. -/
theorem innerSubdivisionPairs_fst_eq_snd {m : ℕ} {P : PreAbstractSimplicialComplex ℕ}
    {p₁ p₂ : Finset ℕ × ℕ} (hp₁ : p₁ ∈ innerSubdivisionPairs m P)
    (hp₂ : p₂ ∈ innerSubdivisionPairs m P) (hsnd : p₁.2 = p₂.2) : p₁ = p₂ := by
  obtain ⟨⟨σ₁, i₁⟩, hm₁, rfl⟩ := List.mem_map.mp hp₁
  obtain ⟨⟨σ₂, i₂⟩, hm₂, rfl⟩ := List.mem_map.mp hp₂
  obtain rfl := freshVertex_injective P hsnd
  rw [(List.mem_zipIdx' hm₁).2, (List.mem_zipIdx' hm₂).2]

/-- Pairs in `innerSubdivisionPairs m P` are uniquely determined by their first coordinate. -/
theorem innerSubdivisionPairs_eq_of_fst {m : ℕ} {P : PreAbstractSimplicialComplex ℕ}
    {p₁ p₂ : Finset ℕ × ℕ} (hp₁ : p₁ ∈ innerSubdivisionPairs m P)
    (hp₂ : p₂ ∈ innerSubdivisionPairs m P) (hfst : p₁.1 = p₂.1) : p₁ = p₂ := by
  obtain ⟨⟨σ₁, i₁⟩, hm₁, rfl⟩ := List.mem_map.mp hp₁
  obtain ⟨⟨σ₂, i₂⟩, hm₂, rfl⟩ := List.mem_map.mp hp₂
  obtain ⟨h1a, h1b⟩ := List.mem_zipIdx' hm₁
  obtain ⟨h2a, h2b⟩ := List.mem_zipIdx' hm₂
  have hi_fin : (⟨i₁, h1a⟩ : Fin (innerFacetsFinset m P).toList.length) = ⟨i₂, h2a⟩ :=
    (List.nodup_iff_injective_getElem.mp (Finset.nodup_toList _))
      (by simpa [← h1b, ← h2b] using hfst)
  obtain rfl : i₁ = i₂ := congrArg Fin.val hi_fin
  rw [h1b, h2b]

/-- Membership in `innerFacetsFinset m P` is equivalent to appearing as the first coordinate of a
pair in `innerSubdivisionPairs m P`. -/
theorem innerFacetsFinset_sub_pairs_fst {m : ℕ} {P : PreAbstractSimplicialComplex ℕ} :
    ∀ σ : Finset ℕ, σ ∈ innerFacetsFinset m P ↔ ∃ p ∈ innerSubdivisionPairs m P, p.1 = σ := by
  intro σ
  refine ⟨fun hσ ↦ ?_, fun ⟨⟨_, _⟩, hp, rfl⟩ ↦ (mem_innerSubdivisionPairs_iff hp).1⟩
  obtain ⟨i, hi, his⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hσ)
  refine ⟨(σ, freshVertex P i), List.mem_map.mpr ⟨((innerFacetsFinset m P).toList[i], i),
    List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zipIdx]; exact hi,
      (List.getElem_zipIdx (by rw [List.length_zipIdx]; exact hi)).trans
        (Prod.ext rfl (Nat.zero_add i))⟩, Prod.ext his rfl⟩, rfl⟩

/-- Validity of `innerSubdivisionPairs m P` for iterated facet stellar subdivision. -/
theorem validFacetSubdivisionPairs_innerSubdivisionPairs {m : ℕ}
    {P : PreAbstractSimplicialComplex ℕ} (hfin : P.faces.Finite)
    (hle : ∀ τ ∈ P, τ.card ≤ m + 1) :
    ValidFacetSubdivisionPairs P m (innerSubdivisionPairs m P) := by
  let s := (innerFacetsFinset m P).toList
  have hfst : (innerSubdivisionPairs m P).map Prod.fst = s :=
    innerSubdivisionPairs_map_fst m P
  have hsnd : (innerSubdivisionPairs m P).map Prod.snd =
      (List.range' 0 s.length).map (freshVertex P) := by
    rw [innerSubdivisionPairs, List.map_map, ← List.zipIdx_map_snd 0 s, List.map_map]
    rfl
  rw [validFacetSubdivisionPairs_iff]
  refine ⟨hle, hfst ▸ Finset.nodup_toList _,
    hsnd ▸ ((List.nodup_range').map (freshVertex_injective P)), fun p hp ↦ ?_⟩
  obtain ⟨⟨σ, i⟩, hmem, rfl⟩ := List.mem_map.mp hp
  have hσ_mem : σ ∈ innerFacetsFinset m P :=
    Finset.mem_toList.mp ((List.mem_zipIdx' hmem).2 ▸ List.getElem_mem (List.mem_zipIdx' hmem).1)
  obtain ⟨hP, hc, _⟩ := (mem_innerFacetsFinset_iff hfin).mp hσ_mem
  exact ⟨hP, hc, freshVertex_singleton_notMem hfin _⟩

/-- Independence of `subdivideInnerStep` from the enumeration order of inner $m$-simplices:
permuting `innerSubdivisionPairs m P` yields the exact same precomplex. -/
theorem subdivideInnerStep_eq_of_perm {m : ℕ} {P : PreAbstractSimplicialComplex ℕ}
    (hfin : P.faces.Finite) (hle : ∀ τ ∈ P, τ.card ≤ m + 1)
    {pairs : List (Finset ℕ × ℕ)} (hperm : (innerSubdivisionPairs m P).Perm pairs) :
    subdivideInnerStep m P = iteratedStellarSubdivision P pairs :=
  iteratedStellarSubdivision_perm hperm (validFacetSubdivisionPairs_innerSubdivisionPairs hfin hle)

/-- 0-based auxiliary recursion for `familyYPre`: `familyYPreAux m 0` is $Y_1$
(`stellarSubdivision (simplex (range (m + 1))) (range (m + 1)) (m + 1)`), and
`familyYPreAux m (r + 1) = subdivideInnerStep m (familyYPreAux m r)`. -/
def familyYPreAux (m : ℕ) : ℕ → PreAbstractSimplicialComplex ℕ
  | 0 =>
    PreAbstractSimplicialComplex.stellarSubdivision
      (PreAbstractSimplicialComplex.simplex (Finset.range (m + 1)))
      (Finset.range (m + 1)) (centralVertex m)
  | r + 1 => subdivideInnerStep m (familyYPreAux m r)

/-- 1-indexed simplicial precomplex $Y_k$ in dimension $m$ (`familyYPreAux m (k - 1)`). -/
def familyYPre (m k : ℕ) : PreAbstractSimplicialComplex ℕ :=
  familyYPreAux m (k - 1)

/-- Definitional equation for `familyYPre m 1`. -/
theorem familyYPre_one (m : ℕ) :
    familyYPre m 1 =
      PreAbstractSimplicialComplex.stellarSubdivision
        (PreAbstractSimplicialComplex.simplex (Finset.range (m + 1)))
        (Finset.range (m + 1)) (centralVertex m) := by
  rfl

/-- Definitional recursion step `familyYPre m (k + 1) = subdivideInnerStep m (familyYPre m k)` for
$1 \le k$. -/
theorem familyYPre_succ {m k : ℕ} (hk : 1 ≤ k) :
    familyYPre m (k + 1) = subdivideInnerStep m (familyYPre m k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rfl

/-- Active vertex type of $Y_k$. -/
abbrev familyYVert (m k : ℕ) : Type := activeVert (familyYPre m k)

/-- Abstract simplicial complex $Y_k$ (`activeComplex (familyYPre m k)`). -/
def familyY (m k : ℕ) : AbstractSimplicialComplex (familyYVert m k) :=
  activeComplex (familyYPre m k)

@[simp, grind =]
theorem mem_familyY_iff {m k : ℕ} {σ : Finset (familyYVert m k)} :
    σ ∈ familyY m k ↔ σ.image Subtype.val ∈ familyYPre m k :=
  mem_activeComplex_iff

end FamilyYConstruction

/-! ### 2. Structural properties: purity, non-branching, simplicial $m$-ball, and orientability -/

section FamilyYStructure

/-- Lift a face `τ ∈ familyYPre m k` of cardinality `d + 1` to a $d$-cell of `familyY m k`. -/
def liftYCell {m k d : ℕ} (τ : Finset ℕ) (hτP : τ ∈ familyYPre m k)
    (hτc : τ.card = d + 1) : (familyY m k).RealizationCell d :=
  ⟨⟨liftActiveFace τ hτP, liftActiveFace_mem hτP⟩, by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftActiveFace_image_val, hτc]⟩

@[simp]
theorem liftYCell_image_val {m k d : ℕ} (τ : Finset ℕ) (hτP : τ ∈ familyYPre m k)
    (hτc : τ.card = d + 1) : (liftYCell τ hτP hτc).1.1.image Subtype.val = τ :=
  liftActiveFace_image_val hτP

private theorem simplex_range_top_mem (m : ℕ) :
    Finset.range (m + 1) ∈ PreAbstractSimplicialComplex.simplex (Finset.range (m + 1)) :=
  PreAbstractSimplicialComplex.self_mem_simplex.mpr
    (Finset.card_pos.mp (by rw [Finset.card_range]; exact Nat.succ_pos m))

private theorem simplex_range_isWeakPseudomanifold (m : ℕ) :
    (PreAbstractSimplicialComplex.simplex (Finset.range (m + 1))).IsWeakPseudomanifold m := by
  refine PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr
    ⟨PreAbstractSimplicialComplex.isPure_simplex (Finset.card_range (m + 1)), fun ρ hρ ↦ ?_⟩
  have hsub : (PreAbstractSimplicialComplex.simplex (Finset.range (m + 1))).incidentFacets m ρ ⊆
      {Finset.range (m + 1)} := fun σ hσ ↦ by
    obtain ⟨hσS, -, hσc⟩ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp hσ
    exact Set.mem_singleton_iff.mpr
      (Finset.eq_of_subset_of_card_le (PreAbstractSimplicialComplex.mem_simplex.mp hσS).2
        (by rw [Finset.card_range, hσc]))
  exact (Set.encard_mono hsub).trans (by simp)

private theorem activeComplex_simplex_range_isOrientable {m : ℕ} :
    (activeComplex
      (PreAbstractSimplicialComplex.simplex (Finset.range (m + 1)))).IsOrientablePseudomanifold
      m := by
  let S := PreAbstractSimplicialComplex.simplex (Finset.range (m + 1))
  let K := activeComplex S
  have htop_mem : Finset.range (m + 1) ∈ S := simplex_range_top_mem m
  let σ₀ : K.RealizationCell m :=
    ⟨⟨liftActiveFace (Finset.range (m + 1)) htop_mem, liftActiveFace_mem htop_mem⟩, by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftActiveFace_image_val,
        Finset.card_range]⟩
  have huniq : ∀ τ : K.RealizationCell m, τ = σ₀ := fun τ ↦ RealizationCell.ext <|
    Finset.image_injective Subtype.val_injective <| by
      rw [liftActiveFace_image_val]
      exact Finset.eq_of_subset_of_card_le
        (PreAbstractSimplicialComplex.mem_simplex.mp (mem_activeComplex_iff.mp τ.1.2)).2
        (by rw [Finset.card_range, Finset.card_image_of_injective _ Subtype.val_injective, τ.2])
  refine K.isOrientablePseudomanifold_iff.mpr
    ⟨isWeakPseudomanifold_activeComplex_iff.mpr (simplex_range_isWeakPseudomanifold m),
      finite_faces_activeComplex_iff.mpr (PreAbstractSimplicialComplex.finite_faces_simplex _),
      Finsupp.single σ₀ 1, K.isFundamentalChain_iff.mpr ⟨fun τ ↦ by simp [huniq τ], fun ρ hρ ↦ by
        exfalso
        obtain ⟨-, s₁, s₂, hsne, hinc⟩ :=
          PreAbstractSimplicialComplex.isInteriorRidge_iff_exists_pair.mp
            (K.isInteriorRidge_iff.mp hρ)
        have hs₁ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
          (hinc ▸ Set.mem_insert s₁ {s₂})
        have hs₂ := PreAbstractSimplicialComplex.mem_incidentFacets_iff.mp
          (hinc ▸ Set.mem_insert_of_mem s₁ (Set.mem_singleton s₂))
        exact hsne (congrArg (fun x : K.RealizationCell m ↦ x.1.1)
          ((huniq ⟨⟨s₁, hs₁.1⟩, hs₁.2.2⟩).trans (huniq ⟨⟨s₂, hs₂.1⟩, hs₂.2.2⟩).symm))⟩⟩

/-- The central vertex `centralVertex m = m + 1` is not in the base simplex `Finset.range (m + 1)`.
-/
theorem centralVertex_notMem_simplex_range (m : ℕ) :
    ({centralVertex m} : Finset ℕ) ∉
      PreAbstractSimplicialComplex.simplex (Finset.range (m + 1)) := fun h ↦ by
  have := Finset.mem_range.mp
    ((PreAbstractSimplicialComplex.mem_simplex.mp h).2 (Finset.mem_singleton_self _))
  rw [centralVertex_def] at this; omega

private theorem familyYPreAux_properties (m : ℕ) (hm : 1 ≤ m) :
    ∀ r : ℕ,
      (familyYPreAux m r).faces.Finite ∧
      (familyYPreAux m r).IsPure m ∧
      IsCombinatorialBall (familyYPreAux m r) m ∧
      IsNonBranchingPre (familyYPreAux m r) m ∧
      (activeComplex (familyYPreAux m r)).IsOrientablePseudomanifold m
  | 0 => by
    let S := PreAbstractSimplicialComplex.simplex (Finset.range (m + 1))
    have hSpure := PreAbstractSimplicialComplex.isPure_simplex (Finset.card_range (m + 1))
    have hvnot := centralVertex_notMem_simplex_range m
    have htop := simplex_range_top_mem m
    have hSnb : IsNonBranchingPre S m := by
      rw [isNonBranchingPre_def]
      exact (PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mp
        (simplex_range_isWeakPseudomanifold m)).2
    exact ⟨PreAbstractSimplicialComplex.finite_faces_stellarSubdivision
        (PreAbstractSimplicialComplex.finite_faces_simplex _),
      hSpure.stellarSubdivision hvnot,
      (PreAbstractSimplicialComplex.isCombinatorialBall_simplex
        (Finset.card_range (m + 1))).stellarSubdivision htop hvnot,
      isNonBranchingPre_stellarSubdivision_of_facet hm (fun _ hτ ↦ hSpure.card_le hτ)
        hSnb htop (Finset.card_range _) hvnot,
      isOrientablePseudomanifold_activeComplex_stellarSubdivision hm
        activeComplex_simplex_range_isOrientable htop (Finset.card_range _) hvnot⟩
  | r + 1 => by
    obtain ⟨hfin, hpure, hball, hnb, horient⟩ := familyYPreAux_properties m hm r
    have hvalid := validFacetSubdivisionPairs_innerSubdivisionPairs hfin
      (fun _ hτ ↦ hpure.card_le hτ)
    exact ⟨finite_faces_iteratedStellarSubdivision hfin _,
      isPure_iteratedStellarSubdivision hpure hvalid,
      isCombinatorialBall_iteratedStellarSubdivision hball hvalid,
      isNonBranchingPre_iteratedStellarSubdivision hm hnb hvalid,
      isOrientablePseudomanifold_activeComplex_iteratedStellarSubdivision hm hvalid horient⟩

private theorem finite_familyYPreAux (m : ℕ) : ∀ r : ℕ, (familyYPreAux m r).faces.Finite
  | 0 => PreAbstractSimplicialComplex.finite_faces_stellarSubdivision
      (PreAbstractSimplicialComplex.finite_faces_simplex _)
  | r + 1 => finite_faces_iteratedStellarSubdivision (finite_familyYPreAux m r) _

/-- `familyYPre m k` has finitely many faces for all `m` and `k`. -/
theorem finite_familyYPre (m k : ℕ) : (familyYPre m k).faces.Finite :=
  finite_familyYPreAux m (k - 1)

/-- `familyY m k` has finitely many bundled faces for all `m` and `k`. -/
instance instFiniteFaceFamilyY (m k : ℕ) : Finite (TauCeti.SetLike.Face (familyY m k)) := by
  have hfin : (familyY m k).faces.Finite :=
    finite_faces_activeComplex_iff.mpr (finite_familyYPre m k)
  have _ : Finite (familyY m k).faces := hfin.to_subtype
  exact Finite.of_injective
    (fun σ : TauCeti.SetLike.Face (familyY m k) ↦ (⟨σ.1, σ.2⟩ : (familyY m k).faces))
    fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)

/-- Finiteness of the face set of `familyYPre m k` for $1 \le m$. -/
theorem familyYPre_finite {m k : ℕ} (hm : 1 ≤ m) : (familyYPre m k).faces.Finite :=
  (familyYPreAux_properties m hm (k - 1)).1

/-- Purity of dimension $m$ of `familyYPre m k` for $1 \le m$. -/
theorem familyYPre_isPure {m k : ℕ} (hm : 1 ≤ m) : (familyYPre m k).IsPure m :=
  (familyYPreAux_properties m hm (k - 1)).2.1

/-- `familyYPre m k` is a combinatorial $m$-ball for all $1 \le m$ and $k \ge 1$. -/
theorem isCombinatorialBall_familyYPre {m k : ℕ} (hm : 1 ≤ m) :
    IsCombinatorialBall (familyYPre m k) m :=
  (familyYPreAux_properties m hm (k - 1)).2.2.1

/-- `familyY m k` is a non-branching $m$-complex (`IsNonBranching (familyY m k) m`) for all
$1 \le m$ and $k \ge 1$. -/
theorem isNonBranching_familyY {m k : ℕ} (hm : 1 ≤ m) : IsNonBranching (familyY m k) m := by
  have hnb := (familyYPreAux_properties m hm (k - 1)).2.2.2.1
  rw [isNonBranchingPre_def] at hnb
  exact isNonBranching_of_isWeakPseudomanifold <| isWeakPseudomanifold_activeComplex_iff.mpr <|
    PreAbstractSimplicialComplex.isWeakPseudomanifold_iff.mpr ⟨familyYPre_isPure hm, hnb⟩

/-- `familyY m k` is an orientable weak $m$-pseudomanifold for all $1 \le m$ and $k \ge 1$. -/
theorem isOrientablePseudomanifold_familyY {m k : ℕ} (hm : 1 ≤ m) :
    (familyY m k).IsOrientablePseudomanifold m :=
  (familyYPreAux_properties m hm (k - 1)).2.2.2.2

/-- `familyY m k` is a simplicial $m$-complex for all $1 \le m$ and $k \ge 1$. -/
theorem isSimplicialMComplex_familyY {m k : ℕ} (hm : 1 ≤ m) :
    IsSimplicialMComplex (familyY m k) m := by
  have hfaces_ne : (familyYPre m k).faces.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact (isCombinatorialBall_familyYPre hm).ne_bot (PreAbstractSimplicialComplex.ext_iff.mpr hemp)
  obtain ⟨τ, hτP⟩ := hfaces_ne
  obtain ⟨v, hvτ⟩ := (familyYPre m k).isRelLowerSet_faces hτP |>.1
  let _ : Nonempty (familyYVert m k) :=
    ⟨⟨v, PreAbstractSimplicialComplex.singleton_mem_of_mem hτP hvτ⟩⟩
  exact isSimplicialMComplex_of_isWeakPseudomanifold
    (AbstractSimplicialComplex.isOrientablePseudomanifold_iff.mp
      (isOrientablePseudomanifold_familyY hm)).1
    (finite_faces_activeComplex_iff.mpr (familyYPre_finite hm))

/-- `familyY m k` is an orientable simplicial $m$-complex (`IsOrientableMComplex`) for all
$1 \le m$ and $k \ge 1$. -/
theorem isOrientableMComplex_familyY {m k : ℕ} (hm : 1 ≤ m) :
    IsOrientableMComplex (familyY m k) m :=
  isOrientableMComplex_activeComplex_of_isOrientablePseudomanifold hm
    (isOrientablePseudomanifold_familyY hm)

/-- `familyY m k` is a simplicial $m$-ball for all $1 \le m$ and $k \ge 1$. -/
theorem isSimplicialBall_familyY {m k : ℕ} (hm : 1 ≤ m) :
    IsSimplicialBall (familyY m k) m := by
  refine ⟨isSimplicialMComplex_familyY hm, ?_⟩
  let e : familyYVert m k ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hrel : (familyY m k).toPreAbstractSimplicialComplex.PLHomeomorphic (familyYPre m k) := by
    have h1 := PreAbstractSimplicialComplex.PLHomeomorphic.relabeling
      (familyY m k).toPreAbstractSimplicialComplex e
    have heq : (familyY m k).toPreAbstractSimplicialComplex.map e = familyYPre m k :=
      toPreAbstractSimplicialComplex_activeComplex_map (familyYPre m k)
    rwa [heq] at h1
  have htop_eq :
      (⊤ : AbstractSimplicialComplex (Fin (m + 1))).toPreAbstractSimplicialComplex =
        PreAbstractSimplicialComplex.simplex (Finset.univ : Finset (Fin (m + 1))) := by
    rw [AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex,
      PreAbstractSimplicialComplex.simplex_univ]
  have hpl : (familyY m k).toPreAbstractSimplicialComplex.PLHomeomorphic
      (⊤ : AbstractSimplicialComplex (Fin (m + 1))).toPreAbstractSimplicialComplex := by
    rw [htop_eq]
    exact hrel.trans (isCombinatorialBall_familyYPre hm).plHomeomorphic_standardSimplex
  obtain ⟨hreal, -⟩ :=
    PreAbstractSimplicialComplex.PLHomeomorphic.exists_homeomorph_realization hpl le_rfl
  have huniv :
      {x : (familyY m k).Realization |
          x.1.support ∈ (familyY m k).toPreAbstractSimplicialComplex} = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (familyY m k).support_mem x
  exact ⟨((Homeomorph.Set.univ (familyY m k).Realization).symm.trans
    (Homeomorph.setCongr huniv.symm)).trans
    (hreal.trans (AbstractSimplicialComplex.realizationTopHomeomorphClosedBall m))⟩

end FamilyYStructure

end Papers.arxiv_1209_5091

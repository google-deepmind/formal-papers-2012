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
import Mathlib.Algebra.Field.ZMod

/-!
# Cheeger Numbers and Spectral Gap Bounds on the Boundary-Collar Family $X_k$

Exact values and asymptotics for the recursive boundary-collar $m$-ball family `familyX m k`
($m > 1$, $k \ge 1$) from `arXiv:1209.5091` (*A Cheeger-type inequality on simplicial complexes* by
John Steenbergen, Caroline Klivans, and Sayan Mukherjee):
1. cell and boundary-face bridges between $X_k$ and $X_{k+1}$,
2. Lemma 2.13: $\mathrm{rad}(X_k) = k$ and $h^{m-1}(X_k) = 1 / k$,
3. Lemma 2.14: $h_m(X_k) \ge m - 1$, and
4. Proposition 2.10(1) bounds: $\lambda^{m-1}(X_k) \ge (m - 1)^2 / (2(m + 1))$ and
   $h^{m-1}(X_k) \to 0$ as $k \to \infty$.

## Main declarations

- **Cell and boundary-face bridges** (`Papers.arxiv_1209_5091`):
  `oldVert`, `oldCell`, `liftFace`, `liftRidgeCell`, `collarCell`,
  `cell_familyX_succ_eq_old_or_collar`, `isBoundaryFace_familyX_iff`,
  `oldCell_not_isBoundaryFace_succ`, `isBoundaryFace_collarCell_face_iff`, `collarCell_face_eq_s`.
- **Radius and coboundary Cheeger formula (Lemma 2.13)** (`Papers.arxiv_1209_5091`):
  `simplicialRadius_familyX_one`, `simplexDepth_familyX_collarCell`, `simplexDepth_familyX_oldCell`,
  `simplicialRadius_familyX`, `coboundaryCheeger_familyX`.
- **Boundary Cheeger bound and Proposition 2.10(1)** (`Papers.arxiv_1209_5091`):
  `boundaryCheeger_familyX_ge`, `upSpectralGap_familyX_ge`, `tendsto_coboundaryCheeger_familyX`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 2.6, Proposition 2.10(1) (lines 425–431, 514): counterexample family
    $X_k$ with $\lambda^{m-1}(X_k) \ge (m - 1)^2 / (2(m + 1))$ and $h^{m-1}(X_k) \to 0$.
  - Section 2.6, Lemma 2.13 (lines 491–500): $h^{m-1}(X_k) = 1 / k$ for all $k \ge 1$.
  - Section 2.6, Lemma 2.14 (lines 501–513): $h_m(X_k) \ge m - 1$ for all $k \ge 1$.

## Formalization Notes

None.
-/

public section

noncomputable section

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Cell and boundary-face bridges between $X_k$ and $X_{k+1}$ -/

section CellBridges

/-- Embed an active vertex of `X_k` into `X_{k+1}` (`1 ≤ k`). -/
def oldVert {m k : ℕ} (hk : 1 ≤ k) (v : familyXVert m k) : familyXVert m (k + 1) :=
  ⟨v.1, mem_familyXPre_succ_of_mem hk v.2⟩

/-- Embed a $d$-cell of `X_k` into `X_{k+1}` (`1 ≤ k`). -/
def oldCell {m k d : ℕ} (hk : 1 ≤ k) (σ : (familyX m k).RealizationCell d) :
    (familyX m (k + 1)).RealizationCell d :=
  ⟨⟨σ.1.1.image (oldVert hk), by
    rw [mem_familyX_iff, Finset.image_image]
    have himg : σ.1.1.image (Subtype.val ∘ oldVert hk) = σ.1.1.image Subtype.val := by
      ext x
      simp [oldVert]
    rw [himg]
    exact mem_familyXPre_succ_of_mem hk (mem_familyX_iff.mp σ.1.2)⟩,
   by
     have hinj : Function.Injective (oldVert (m := m) (k := k) hk) := fun _ _ h ↦
       Subtype.ext (congrArg (fun v : familyXVert m (k + 1) ↦ v.1) h)
     rw [Finset.card_image_of_injective _ hinj, σ.2]⟩

@[simp]
theorem oldCell_image_val {m k d : ℕ} (hk : 1 ≤ k) (σ : (familyX m k).RealizationCell d) :
    (oldCell hk σ).1.1.image Subtype.val = σ.1.1.image Subtype.val := by
  change (σ.1.1.image (oldVert hk)).image Subtype.val = σ.1.1.image Subtype.val
  rw [Finset.image_image]
  rfl

theorem oldCell_injective {m k d : ℕ} (hk : 1 ≤ k) :
    Function.Injective (oldCell (m := m) (k := k) (d := d) hk) := by
  intro σ τ h
  apply RealizationCell.ext
  apply Finset.image_injective Subtype.val_injective
  have := congrArg (fun c : (familyX m (k + 1)).RealizationCell d ↦ c.1.1.image Subtype.val) h
  simpa only [oldCell_image_val] using this

/-- `oldCell hk` preserves the codimension-one face relation `r ⊆ σ`. -/
theorem oldCell_subset_oldCell_iff {m k d₁ d₂ : ℕ} (hk : 1 ≤ k)
    (r : (familyX m k).RealizationCell d₁) (σ : (familyX m k).RealizationCell d₂) :
    (oldCell hk r).1.1 ⊆ (oldCell hk σ).1.1 ↔ r.1.1 ⊆ σ.1.1 := by
  rw [← Finset.image_subset_image_iff Subtype.val_injective, oldCell_image_val, oldCell_image_val,
    Finset.image_subset_image_iff Subtype.val_injective]

/-- Lift a face `ρ ∈ familyXPre m k` to a `Finset (familyXVert m k)`. -/
def liftFace {m k : ℕ} (ρ : Finset ℕ) (hρ : ρ ∈ familyXPre m k) : Finset (familyXVert m k) :=
  ρ.attach.image fun x ↦ ⟨x.1, PreAbstractSimplicialComplex.singleton_mem_of_mem hρ x.2⟩

@[simp]
theorem liftFace_image_val {m k : ℕ} {ρ : Finset ℕ} (hρ : ρ ∈ familyXPre m k) :
    (liftFace ρ hρ).image Subtype.val = ρ := by
  ext a
  simp only [liftFace, Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨_, ⟨⟨x, hx⟩, hxb⟩, rfl⟩
    exact (congrArg (fun v : familyXVert m k ↦ v.1) hxb) ▸ hx
  · intro ha
    exact ⟨⟨a, PreAbstractSimplicialComplex.singleton_mem_of_mem hρ ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩

theorem liftFace_mem {m k : ℕ} {ρ : Finset ℕ} (hρ : ρ ∈ familyXPre m k) :
    liftFace ρ hρ ∈ familyX m k := by
  rw [mem_familyX_iff, liftFace_image_val]
  exact hρ

/-- Lift a boundary $m$-ridge `s` of `familyXPre m k` (`1 ≤ m`) to an `(m - 1)`-cell of
`familyX m k`. -/
def liftRidgeCell {m k : ℕ} (hm : 1 ≤ m) {s : Finset ℕ}
    (hs : (familyXPre m k).IsBoundaryRidge m s) : (familyX m k).RealizationCell (m - 1) :=
  have hs_ridge := (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hs).1
  have hsP := (PreAbstractSimplicialComplex.isRidge_iff.mp hs_ridge).1
  have hsc := (PreAbstractSimplicialComplex.isRidge_iff.mp hs_ridge).2
  ⟨⟨liftFace s hsP, liftFace_mem hsP⟩, by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftFace_image_val, hsc]
    omega⟩

@[simp]
theorem liftRidgeCell_image_val {m k : ℕ} (hm : 1 ≤ m) {s : Finset ℕ}
    (hs : (familyXPre m k).IsBoundaryRidge m s) :
    (liftRidgeCell hm hs).1.1.image Subtype.val = s :=
  liftFace_image_val ((PreAbstractSimplicialComplex.isRidge_iff.mp
    (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hs).1).1)

/-- Collar $m$-cell of `familyX m (k + 1)` glued along a boundary $m$-ridge `s` of `familyXPre m k`
(`1 ≤ k`). -/
def collarCell {m k : ℕ} (hk : 1 ≤ k) {s : Finset ℕ}
    (hs : (familyXPre m k).IsBoundaryRidge m s) : (familyX m (k + 1)).RealizationCell m :=
  have hfin := finite_familyXPre m k
  have hs_ridge := (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hs).1
  have hsP := (PreAbstractSimplicialComplex.isRidge_iff.mp hs_ridge).1
  have hsc := (PreAbstractSimplicialComplex.isRidge_iff.mp hs_ridge).2
  have hv_not_s : collarVertex (familyXPre m k) s ∉ s :=
    not_singleton_mem_iff_forall_notMem.mp (singleton_collarVertex_notMem hfin s) s hsP
  have hmem_ins : insert (collarVertex (familyXPre m k) s) s ∈ familyXPre m (k + 1) := by
    rw [familyXPre_succ m hk]
    exact (mem_boundaryCollarStep_iff hfin).mpr
      (Or.inr ⟨s, hs, Finset.insert_nonempty _ _, Finset.Subset.rfl⟩)
  ⟨⟨liftFace (insert (collarVertex (familyXPre m k) s) s) hmem_ins, liftFace_mem hmem_ins⟩, by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftFace_image_val,
      Finset.card_insert_of_notMem hv_not_s, hsc]⟩

@[simp]
theorem collarCell_image_val {m k : ℕ} (hk : 1 ≤ k) {s : Finset ℕ}
    (hs : (familyXPre m k).IsBoundaryRidge m s) :
    (collarCell hk hs).1.1.image Subtype.val = insert (collarVertex (familyXPre m k) s) s :=
  liftFace_image_val (by
    rw [familyXPre_succ m hk]
    exact (mem_boundaryCollarStep_iff (finite_familyXPre m k)).mpr
      (Or.inr ⟨s, hs, Finset.insert_nonempty _ _, Finset.Subset.rfl⟩))

theorem collarCell_injective {m k : ℕ} (hk : 1 ≤ k) {s₁ s₂ : Finset ℕ}
    (hs₁ : (familyXPre m k).IsBoundaryRidge m s₁)
    (hs₂ : (familyXPre m k).IsBoundaryRidge m s₂)
    (heq : collarCell hk hs₁ = collarCell hk hs₂) : s₁ = s₂ := by
  have hfin := finite_familyXPre m k
  have himg : insert (collarVertex (familyXPre m k) s₁) s₁ =
      insert (collarVertex (familyXPre m k) s₂) s₂ := by
    have := congrArg (fun c : (familyX m (k + 1)).RealizationCell m ↦ c.1.1.image Subtype.val) heq
    simpa only [collarCell_image_val] using this
  have hmem : collarVertex (familyXPre m k) s₁ ∈ insert (collarVertex (familyXPre m k) s₂) s₂ :=
    himg ▸ Finset.mem_insert_self _ _
  rcases Finset.mem_insert.mp hmem with h12 | h1_s2
  · exact collarVertex_injective (familyXPre m k) h12
  · exfalso
    have hs₂P : s₂ ∈ familyXPre m k := (PreAbstractSimplicialComplex.isRidge_iff.mp
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hs₂).1).1
    exact not_singleton_mem_iff_forall_notMem.mp
      (singleton_collarVertex_notMem hfin s₁) s₂ hs₂P h1_s2

theorem oldCell_ne_collarCell {m k : ℕ} (hk : 1 ≤ k) (τ : (familyX m k).RealizationCell m)
    {s : Finset ℕ} (hs : (familyXPre m k).IsBoundaryRidge m s) :
    oldCell hk τ ≠ collarCell hk hs := by
  intro heq
  have himg : τ.1.1.image Subtype.val = insert (collarVertex (familyXPre m k) s) s := by
    have := congrArg (fun c : (familyX m (k + 1)).RealizationCell m ↦ c.1.1.image Subtype.val) heq
    simpa only [oldCell_image_val, collarCell_image_val] using this
  have hmem : collarVertex (familyXPre m k) s ∈ τ.1.1.image Subtype.val :=
    himg ▸ Finset.mem_insert_self _ _
  exact not_singleton_mem_iff_forall_notMem.mp
    (singleton_collarVertex_notMem (finite_familyXPre m k) s) _ (mem_familyX_iff.mp τ.1.2) hmem

/-- Every $m$-cell of `familyX m (k + 1)` (`1 ≤ k`) is either an old $m$-cell `oldCell hk τ` or a
collar $m$-cell `collarCell hk hs`. -/
theorem cell_familyX_succ_eq_old_or_collar {m k : ℕ} (hk : 1 ≤ k)
    (σ : (familyX m (k + 1)).RealizationCell m) :
    (∃ τ : (familyX m k).RealizationCell m, σ = oldCell hk τ) ∨
      ∃ (s : Finset ℕ) (hs : (familyXPre m k).IsBoundaryRidge m s), σ = collarCell hk hs := by
  have hfin := finite_familyXPre m k
  have hσ_pre : σ.1.1.image Subtype.val ∈ familyXPre m (k + 1) := mem_familyX_iff.mp σ.1.2
  have hσ_step : σ.1.1.image Subtype.val ∈ boundaryCollarStep m (familyXPre m k) := by
    rwa [← familyXPre_succ m hk]
  rw [mem_boundaryCollarStep_iff hfin] at hσ_step
  rcases hσ_step with hσP | ⟨s, hsB, -, hsub⟩
  · left
    have hcard : (liftFace (σ.1.1.image Subtype.val) hσP).card = m + 1 := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftFace_image_val,
        Finset.card_image_of_injective _ Subtype.val_injective, σ.2]
    refine ⟨⟨⟨liftFace _ hσP, liftFace_mem hσP⟩, hcard⟩, RealizationCell.ext ?_⟩
    apply Finset.image_injective Subtype.val_injective
    rw [oldCell_image_val, liftFace_image_val]
  · right
    have hsP : s ∈ familyXPre m k := (PreAbstractSimplicialComplex.isRidge_iff.mp
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hsB).1).1
    have hsc : s.card = m := (PreAbstractSimplicialComplex.isRidge_iff.mp
      (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hsB).1).2
    have hv_not_s : collarVertex (familyXPre m k) s ∉ s :=
      not_singleton_mem_iff_forall_notMem.mp (singleton_collarVertex_notMem hfin s) s hsP
    have hcard_ins : (insert (collarVertex (familyXPre m k) s) s).card = m + 1 := by
      rw [Finset.card_insert_of_notMem hv_not_s, hsc]
    have hσ_eq : σ.1.1.image Subtype.val = insert (collarVertex (familyXPre m k) s) s :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [hcard_ins, Finset.card_image_of_injective _ Subtype.val_injective, σ.2])
    refine ⟨s, hsB, RealizationCell.ext ?_⟩
    apply Finset.image_injective Subtype.val_injective
    rw [collarCell_image_val, hσ_eq]

/-- Boundary-face characterization in `familyX m k`: an `(m - 1)`-cell `r` is a boundary face of
`familyX m k` iff `r.1.1.image Subtype.val` is a boundary $m$-ridge of `familyXPre m k`. -/
theorem isBoundaryFace_familyX_iff {m k : ℕ} (hm : 1 ≤ m)
    (r : (familyX m k).RealizationCell (m - 1)) :
    IsBoundaryFace (familyX m k) m r.1.1 ↔
      (familyXPre m k).IsBoundaryRidge m (r.1.1.image Subtype.val) := by
  have hr_pre_mem : r.1.1.image Subtype.val ∈ familyXPre m k := mem_familyX_iff.mp r.1.2
  have hr_pre_card : (r.1.1.image Subtype.val).card = m := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, r.2]; omega
  have hr_ridgeK : (familyX m k).toPreAbstractSimplicialComplex.IsRidge m r.1.1 :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨r.1.2, by have := r.2; omega⟩
  have hr_ridgeP : (familyXPre m k).IsRidge m (r.1.1.image Subtype.val) :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨hr_pre_mem, hr_pre_card⟩
  rw [isBoundaryFace_iff, AbstractSimplicialComplex.isBoundaryRidge_iff,
    PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    and_iff_right hr_ridgeK, and_iff_right hr_ridgeP]
  have hinj : Function.Injective (fun τ : Finset (familyXVert m k) ↦ τ.image Subtype.val) :=
    Finset.image_injective Subtype.val_injective
  have himg_eq : (fun τ : Finset (familyXVert m k) ↦ τ.image Subtype.val) ''
      (familyX m k).toPreAbstractSimplicialComplex.incidentFacets m r.1.1 =
      (familyXPre m k).incidentFacets m (r.1.1.image Subtype.val) := by
    ext σ
    simp only [Set.mem_image, PreAbstractSimplicialComplex.mem_incidentFacets_iff,
      mem_toPreAbstractSimplicialComplex]
    constructor
    · rintro ⟨τ, ⟨hτK, hrτ, hτc⟩, rfl⟩
      exact ⟨mem_familyX_iff.mp hτK, Finset.image_subset_image hrτ,
        by rw [Finset.card_image_of_injective _ Subtype.val_injective, hτc]⟩
    · rintro ⟨hσP, hrσ, hσc⟩
      refine ⟨liftFace σ hσP, ⟨liftFace_mem hσP, fun x hx ↦ ?_, ?_⟩, liftFace_image_val hσP⟩
      · have hx_img : x.1 ∈ σ := hrσ (Finset.mem_image_of_mem Subtype.val hx)
        simp only [liftFace, Finset.mem_image, Finset.mem_attach, true_and]
        exact ⟨⟨x.1, hx_img⟩, rfl⟩
      · rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftFace_image_val, hσc]
  rw [← himg_eq, hinj.encard_image]

/-- In `familyX m (k + 1)` (`1 ≤ m`, `1 ≤ k`), no old `(m - 1)`-cell of `familyX m k` is a
boundary face of `familyX m (k + 1)`. -/
theorem oldCell_not_isBoundaryFace_succ {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (r : (familyX m k).RealizationCell (m - 1)) :
    ¬ IsBoundaryFace (familyX m (k + 1)) m (oldCell hk r).1.1 := by
  intro hb
  rw [isBoundaryFace_familyX_iff hm, oldCell_image_val] at hb
  have hb' : (boundaryCollarStep m (familyXPre m k)).IsBoundaryRidge m (r.1.1.image Subtype.val) :=
    familyXPre_succ m hk ▸ hb
  rw [isBoundaryRidge_boundaryCollarStep_iff (finite_familyXPre m k)
      (familyXPre_properties m k hm).2.1.isPure (familyXPre_properties m k hm).2.2.1] at hb'
  obtain ⟨s, -, hv_mem, -, -⟩ := hb'
  exact not_singleton_mem_iff_forall_notMem.mp
    (singleton_collarVertex_notMem (finite_familyXPre m k) s) _ (mem_familyX_iff.mp r.1.2) hv_mem

/-- Characterization of boundary faces among the codimension-one faces of a collar simplex
`collarCell hk hs` (`1 ≤ k`): every `j : Fin (n + 2)` gives a boundary face of
`familyX (n + 1) (k + 1)` except the unique face whose image is `s`. -/
theorem isBoundaryFace_collarCell_face_iff {n k : ℕ} (hk : 1 ≤ k)
    {s : Finset ℕ} (hs : (familyXPre (n + 1) k).IsBoundaryRidge (n + 1) s)
    (j : Fin (n + 2)) :
    IsBoundaryFace (familyX (n + 1) (k + 1)) (n + 1) ((collarCell hk hs).face j).1.1 ↔
      ((collarCell hk hs).face j).1.1.image Subtype.val ≠ s := by
  have hm : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hfin := finite_familyXPre (n + 1) k
  have hpure := (familyXPre_properties (n + 1) k hm).2.1.isPure
  have hnb := (familyXPre_properties (n + 1) k hm).2.2.1
  have hs_ridge := (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hs).1
  have hsP := (PreAbstractSimplicialComplex.isRidge_iff.mp hs_ridge).1
  have hsc := (PreAbstractSimplicialComplex.isRidge_iff.mp hs_ridge).2
  let ρ := ((collarCell hk hs).face j).1.1.image Subtype.val
  have hface_sub : ρ ⊆ insert (collarVertex (familyXPre (n + 1) k) s) s := by
    dsimp only [ρ]
    rw [← collarCell_image_val hk hs]
    exact Finset.image_subset_image ((collarCell hk hs).face_val_subset j)
  have hface_card : ρ.card = n + 1 := by
    dsimp only [ρ]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact ((collarCell hk hs).face j).2
  rw [isBoundaryFace_familyX_iff hm]
  change (familyXPre (n + 1) (k + 1)).IsBoundaryRidge (n + 1) ρ ↔ ρ ≠ s
  have hiff : (familyXPre (n + 1) (k + 1)).IsBoundaryRidge (n + 1) ρ ↔
      (boundaryCollarStep (n + 1) (familyXPre (n + 1) k)).IsBoundaryRidge (n + 1) ρ := by
    rw [familyXPre_succ (n + 1) hk]
  rw [hiff, isBoundaryRidge_boundaryCollarStep_iff hfin hpure hnb]
  constructor
  · rintro ⟨t, -, hv_mem, -, -⟩ heq_s
    rw [heq_s] at hv_mem
    exact not_singleton_mem_iff_forall_notMem.mp
      (singleton_collarVertex_notMem hfin t) s hsP hv_mem
  · intro hne_s
    refine ⟨s, hs, ?_, hface_card, hface_sub⟩
    by_contra hv_not
    apply hne_s
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by rw [hsc, hface_card])
    rcases Finset.mem_insert.mp (hface_sub hx) with rfl | hxs
    · exact (hv_not hx).elim
    · exact hxs

/-- Every collar `(n + 1)`-cell `collarCell hk hs` has a unique face index `j₀` whose face equals
`oldCell hk (liftRidgeCell (Nat.succ_pos n) hs)` (image `s`). -/
theorem collarCell_face_eq_s {n k : ℕ} (hk : 1 ≤ k)
    {s : Finset ℕ} (hs : (familyXPre (n + 1) k).IsBoundaryRidge (n + 1) s) :
    ∃! j₀ : Fin (n + 2),
      ((collarCell hk hs).face j₀).1.1.image Subtype.val = s ∧
        (collarCell hk hs).face j₀ = oldCell hk (liftRidgeCell (Nat.succ_pos n) hs) := by
  let r₀ : (familyX (n + 1) (k + 1)).RealizationCell n :=
    oldCell hk (liftRidgeCell (Nat.succ_pos n) hs)
  have hr₀_sub : r₀.1.1 ⊆ (collarCell hk hs).1.1 := by
    intro x hx
    have hx_val : x.1 ∈ s := by
      have hx' := Finset.mem_image_of_mem Subtype.val hx
      rwa [oldCell_image_val, liftRidgeCell_image_val] at hx'
    have hx_img : x.1 ∈ (collarCell hk hs).1.1.image Subtype.val := by
      rw [collarCell_image_val]
      exact Finset.mem_insert_of_mem hx_val
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx_img
    exact (Subtype.ext hyx) ▸ hy
  obtain ⟨j₀, hj₀⟩ := ((collarCell hk hs).exists_face_eq_iff_subset r₀).mpr hr₀_sub
  refine ⟨j₀, ⟨?_, hj₀⟩, fun j ⟨hj_s, _⟩ ↦ ?_⟩
  · have h1 := congrArg (fun c : (familyX (n + 1) (k + 1)).RealizationCell n ↦
      c.1.1.image Subtype.val) hj₀
    rw [h1, oldCell_image_val, liftRidgeCell_image_val]
  · apply (collarCell hk hs).face_injective
    apply RealizationCell.ext
    apply Finset.image_injective Subtype.val_injective
    rw [hj_s]
    have h1 := congrArg (fun c : (familyX (n + 1) (k + 1)).RealizationCell n ↦
      c.1.1.image Subtype.val) hj₀
    rw [h1, oldCell_image_val, liftRidgeCell_image_val]

private theorem oldCell_subset_collarCell_iff {n k : ℕ} (hk : 1 ≤ k)
    (r : (familyX (n + 1) k).RealizationCell n)
    {s : Finset ℕ} (hs : (familyXPre (n + 1) k).IsBoundaryRidge (n + 1) s) :
    (oldCell hk r).1.1 ⊆ (collarCell hk hs).1.1 ↔ r.1.1.image Subtype.val = s := by
  have hfin := finite_familyXPre (n + 1) k
  have hsc : s.card = n + 1 := (PreAbstractSimplicialComplex.isRidge_iff.mp
    (PreAbstractSimplicialComplex.isBoundaryRidge_iff.mp hs).1).2
  have hrc : (r.1.1.image Subtype.val).card = n + 1 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact r.2
  constructor
  · intro hsub
    have himg : r.1.1.image Subtype.val ⊆ insert (collarVertex (familyXPre (n + 1) k) s) s := by
      rw [← oldCell_image_val hk r, ← collarCell_image_val hk hs]
      exact Finset.image_subset_image hsub
    have hsub_s : r.1.1.image Subtype.val ⊆ s := fun x hx ↦ by
      rcases Finset.mem_insert.mp (himg hx) with rfl | hxs
      · exact (not_singleton_mem_iff_forall_notMem.mp
          (singleton_collarVertex_notMem hfin s) _ (mem_familyX_iff.mp r.1.2) hx).elim
      · exact hxs
    exact Finset.eq_of_subset_of_card_le hsub_s (by rw [hsc, hrc])
  · intro heq_s x hx
    have hx_val : x.1 ∈ s := by
      have hx' := Finset.mem_image_of_mem Subtype.val hx
      rwa [oldCell_image_val, heq_s] at hx'
    have hx_img : x.1 ∈ (collarCell hk hs).1.1.image Subtype.val := by
      rw [collarCell_image_val]
      exact Finset.mem_insert_of_mem hx_val
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx_img
    exact (Subtype.ext hyx) ▸ hy

end CellBridges

/-! ### 2. Simplicial radius and Lemma 2.13 ($h^{m-1}(X_k) = 1 / k$) -/

section Lemma213

private theorem coboundaryMap_single_zmod2 {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {q : ℕ}
    (r : K.RealizationCell q) {_ : DecidablePred (fun x : K.RealizationCell q ↦ x = r)}
    (τ : K.RealizationCell (q + 1)) :
    coboundaryMap K (ZMod 2) q (fun x ↦ if x = r then (1 : ZMod 2) else 0) τ =
      if r.1.1 ⊆ τ.1.1 then 1 else 0 := by
  rw [coboundaryMap_zmod2_apply]
  split_ifs with hsub
  · obtain ⟨j₀, hj₀⟩ := (τ.exists_face_eq_iff_subset r).mpr hsub
    rw [Finset.sum_eq_single j₀]
    · simp [hj₀]
    · intro j _ hj; simp [(τ.face_injective.ne hj), ← hj₀]
    · simp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : τ.face j ≠ r := fun h ↦ hsub (h ▸ τ.face_val_subset j)
    simp [hne]

private theorem simplexDepth_le_of_coboundaryMap_eq_ite {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    {σ : K.RealizationCell (q + 1)}
    {_ : DecidablePred (fun τ : K.RealizationCell (q + 1) ↦ τ = σ)}
    {ϕ : SimplicialCochain K (ZMod 2) q}
    (hϕ : coboundaryMap K (ZMod 2) q ϕ = fun τ ↦ if τ = σ then 1 else 0) :
    simplexDepth K (q + 1) σ ≤ cochainHammingNorm ϕ := by
  refine simplexDepth_le_of_coboundaryMap_eq (hϕ.trans ?_)
  ext τ
  classical
  simp [Pi.single_apply]

private theorem coboundaryMap_isDepthAttaining_apply_self {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {ϕ : SimplicialCochain K (ZMod 2) q}
    (hϕ : IsDepthAttainingCochain K (q + 1) σ ϕ) :
    coboundaryMap K (ZMod 2) q ϕ σ = 1 := by
  have h := congrFun (isDepthAttainingCochain_succ_iff.mp hϕ).1 σ
  rw [h, Pi.single_eq_same]

private theorem coboundaryMap_isDepthAttaining_apply_ne {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    {σ τ : K.RealizationCell (q + 1)} {ϕ : SimplicialCochain K (ZMod 2) q}
    (hϕ : IsDepthAttainingCochain K (q + 1) σ ϕ) (hτσ : τ ≠ σ) :
    coboundaryMap K (ZMod 2) q ϕ τ = 0 := by
  have h := congrFun (isDepthAttainingCochain_succ_iff.mp hϕ).1 τ
  rw [h, Pi.single_eq_of_ne hτσ]

private theorem sum_fin_eq_sum_init_add_last {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ZMod 2) :
    (∑ i : Fin n, g i) =
      (∑ i : Fin (n - 1), g ⟨i.1, by omega⟩) + g ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  cases n with
  | zero => omega
  | succ m => simp only [Nat.add_sub_cancel, Fin.sum_univ_castSucc]; rfl

private theorem cochainHammingNorm_single_ite {ι : Type u}
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    (r : K.RealizationCell q) {_ : DecidablePred (fun x : K.RealizationCell q ↦ x = r)} :
    cochainHammingNorm (fun x ↦ if x = r then (1 : ZMod 2) else 0 :
      SimplicialCochain K (ZMod 2) q) = 1 := by
  rw [cochainHammingNorm_def]
  have hsupp : Function.support (fun x ↦ if x = r then (1 : ZMod 2) else 0 :
      SimplicialCochain K (ZMod 2) q) = {r} := by ext x; simp
  rw [hsupp, Set.ncard_singleton]

private theorem cochainHammingNorm_sum_single_ite_le {ι : Type u}
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    {q : ℕ} (d : ℕ) (s : Fin d → K.RealizationCell q)
    {_ : ∀ i : Fin d, DecidablePred (fun x : K.RealizationCell q ↦ x = s i)} :
    cochainHammingNorm (∑ i : Fin d,
      (fun r ↦ if r = s i then (1 : ZMod 2) else 0 : SimplicialCochain K (ZMod 2) q)) ≤ d := by
  refine (cochainHammingNorm_sum_le Finset.univ _).trans_eq ?_
  calc ∑ i : Fin d, cochainHammingNorm (fun r ↦ if r = s i then (1 : ZMod 2) else 0 :
          SimplicialCochain K (ZMod 2) q)
      = ∑ _i : Fin d, 1 := Finset.sum_congr rfl fun i _ ↦ cochainHammingNorm_single_ite (s i)
    _ = d := by simp

private theorem familyX_one_cell_eq {m : ℕ} (σ τ : (familyX m 1).RealizationCell m) : τ = σ := by
  apply RealizationCell.ext; apply Finset.image_injective Subtype.val_injective
  have himg : ∀ c : (familyX m 1).RealizationCell m,
      c.1.1.image Subtype.val = Finset.range (m + 1) := fun c ↦ by
    have hmem : c.1.1.image Subtype.val ∈
        PreAbstractSimplicialComplex.simplex (Finset.range (m + 1)) := by
      simpa only [familyXPre_one] using mem_familyX_iff.mp c.1.2
    rw [PreAbstractSimplicialComplex.mem_simplex] at hmem
    refine Finset.eq_of_subset_of_card_le hmem.2 ?_
    rw [Finset.card_range, Finset.card_image_of_injective _ Subtype.val_injective, c.2]
  exact (himg τ).trans (himg σ).symm

/-- On `familyX m 1` ($2 \le m$, isomorphic to $\Sigma^m$),
`simplicialRadius (familyX m 1) m = 1`. -/
theorem simplicialRadius_familyX_one {m : ℕ} (hm : 2 ≤ m) :
    simplicialRadius (familyX m 1) m = 1 := by
  cases m with
  | zero => omega
  | succ n =>
    have hm1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hball := isSimplicialBall_familyX (k := 1) hm1
    have hM := hball.1
    have hHm : Subsingleton ((familyX (n + 1) 1).SimplicialHomology (ZMod 2) (n + 1)) :=
      hball.subsingleton_simplicialHomology (ZMod 2) n
    have hrad_pos := simplicialRadius_pos_of_isSimplicialMComplex hM hHm
    have hle1 : ∀ σ : (familyX (n + 1) 1).RealizationCell (n + 1),
        simplexDepth (familyX (n + 1) 1) (n + 1) σ ≤ 1 := by
      intro σ
      classical
      let φ : SimplicialCochain (familyX (n + 1) 1) (ZMod 2) n :=
        fun r ↦ if r = σ.face 0 then 1 else 0
      have hδ : coboundaryMap (familyX (n + 1) 1) (ZMod 2) n φ =
          fun τ ↦ if τ = σ then 1 else 0 := by
        ext τ
        obtain rfl := familyX_one_cell_eq σ τ
        dsimp only [φ]
        rw [coboundaryMap_single_zmod2]
        simp only [τ.face_val_subset 0, ↓reduceIte]
      exact (simplexDepth_le_of_coboundaryMap_eq_ite hδ).trans_eq (cochainHammingNorm_single_ite _)
    have hrad_le : simplicialRadius (familyX (n + 1) 1) (n + 1) ≤ 1 := by
      rw [simplicialRadius_def]
      refine csSup_le ?_ ?_
      · obtain ⟨σ₀⟩ := hM.2.1; exact ⟨_, σ₀, rfl⟩
      · rintro _ ⟨σ, rfl⟩; exact hle1 σ
    omega

/-- Every collar simplex `collarCell hk hs` in `familyX (n + 1) (k + 1)` (`1 ≤ n`, `1 ≤ k`) has
depth `1`. -/
theorem simplexDepth_familyX_collarCell {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {s : Finset ℕ} (hs : (familyXPre (n + 1) k).IsBoundaryRidge (n + 1) s) :
    simplexDepth (familyX (n + 1) (k + 1)) (n + 1) (collarCell hk hs) = 1 := by
  have hm : 1 ≤ n + 1 := Nat.succ_pos n
  have hball := isSimplicialBall_familyX (m := n + 1) (k := k + 1) hm
  have hM := hball.1
  have _ : Finite (TauCeti.SetLike.Face (familyX (n + 1) (k + 1))) := hM.finite_face
  have hHm : Subsingleton ((familyX (n + 1) (k + 1)).SimplicialHomology (ZMod 2) (n + 1)) :=
    hball.subsingleton_simplicialHomology (ZMod 2) n
  have hpos : 1 ≤ simplexDepth (familyX (n + 1) (k + 1)) (n + 1) (collarCell hk hs) := by
    obtain ⟨φ₀, hφ₀⟩ := exists_isDepthAttainingCochain hM hHm (collarCell hk hs)
    rw [← (isDepthAttainingCochain_succ_iff.mp hφ₀).2]
    exact hφ₀.cochainHammingNorm_pos
  obtain ⟨j₀, -, hj₀_uniq⟩ := collarCell_face_eq_s hk hs
  let j₁ : Fin (n + 2) := if (0 : Fin (n + 2)) = j₀ then ⟨1, by omega⟩ else 0
  have hj₁_ne : j₁ ≠ j₀ := by
    dsimp only [j₁]
    split_ifs with h0
    · intro h; have := congrArg Fin.val (h0.trans h.symm); simp at this
    · exact h0
  have hface_ne_s : ((collarCell hk hs).face j₁).1.1.image Subtype.val ≠ s := fun heq ↦
    hj₁_ne (hj₀_uniq j₁ ⟨heq, by
      apply RealizationCell.ext; apply Finset.image_injective Subtype.val_injective
      rw [heq, oldCell_image_val, liftRidgeCell_image_val]⟩)
  have hbdy := (isBoundaryFace_collarCell_face_iff hk hs j₁).mpr hface_ne_s
  have hstar_eq : simplexStar (familyX (n + 1) (k + 1)) ((collarCell hk hs).face j₁) =
      {collarCell hk hs} := by
    have hsub : collarCell hk hs ∈
        simplexStar (familyX (n + 1) (k + 1)) ((collarCell hk hs).face j₁) :=
      mem_simplexStar_iff.mpr ((collarCell hk hs).face_val_subset j₁)
    obtain ⟨τ, hτ⟩ :=
      (exists_simplexStar_eq_singleton_iff_isBoundaryFace ((collarCell hk hs).face j₁)).mpr hbdy
    have hτeq : collarCell hk hs = τ := Set.mem_singleton_iff.mp (hτ ▸ hsub)
    exact hτ.trans (congrArg Set.singleton hτeq.symm)
  classical
  let ψ : SimplicialCochain (familyX (n + 1) (k + 1)) (ZMod 2) n :=
    fun r ↦ if r = (collarCell hk hs).face j₁ then 1 else 0
  have hδψ : coboundaryMap (familyX (n + 1) (k + 1)) (ZMod 2) n ψ =
      fun τ ↦ if τ = collarCell hk hs then 1 else 0 := by
    ext τ
    dsimp only [ψ]
    rw [coboundaryMap_single_zmod2]
    have hiff : ((collarCell hk hs).face j₁).1.1 ⊆ τ.1.1 ↔ τ = collarCell hk hs := by
      have h1 : τ ∈ simplexStar (familyX (n + 1) (k + 1)) ((collarCell hk hs).face j₁) ↔
          τ = collarCell hk hs := by
        rw [hstar_eq, Set.mem_singleton_iff]
      simpa only [mem_simplexStar_iff] using h1
    by_cases hsub : ((collarCell hk hs).face j₁).1.1 ⊆ τ.1.1
    · obtain rfl := hiff.mp hsub
      simp only [hsub, ↓reduceIte]
    · have hτ : τ ≠ collarCell hk hs := fun h ↦ hsub (hiff.mpr h)
      simp only [hsub, ↓reduceIte, hτ]
  have hle1 : simplexDepth (familyX (n + 1) (k + 1)) (n + 1) (collarCell hk hs) ≤ 1 :=
    (simplexDepth_le_of_coboundaryMap_eq_ite hδψ).trans_eq (cochainHammingNorm_single_ite _)
  omega

private theorem simplexDepth_familyX_oldCell_le {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (τ : (familyX (n + 1) k).RealizationCell (n + 1)) :
    simplexDepth (familyX (n + 1) (k + 1)) (n + 1) (oldCell hk τ) ≤
      simplexDepth (familyX (n + 1) k) (n + 1) τ + 1 := by
  classical
  have hm : 1 ≤ n + 1 := Nat.succ_pos n
  have hball_k := isSimplicialBall_familyX (m := n + 1) (k := k) hm
  have hM_k := hball_k.1
  have hnb_k := isNonBranching_familyX (m := n + 1) (k := k) hm
  have _ : Finite (TauCeti.SetLike.Face (familyX (n + 1) k)) := hM_k.finite_face
  have hHm_k : Subsingleton ((familyX (n + 1) k).SimplicialHomology (ZMod 2) (n + 1)) :=
    hball_k.subsingleton_simplicialHomology (ZMod 2) n
  obtain ⟨ϕ, hϕ⟩ := exists_isDepthAttainingCochain hM_k hHm_k τ
  obtain ⟨hd, s, τseq, hs_inj, hτ_inj, -, hϕ_sum, hstar, hlast⟩ :=
    exists_chain_of_isDepthAttainingCochain hM_k hnb_k hϕ
  let d := simplexDepth (familyX (n + 1) k) (n + 1) τ
  have hd_pos : 1 ≤ d := hd
  let sLast : (familyX (n + 1) k).RealizationCell n := s ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩
  have hbdy : IsBoundaryFace (familyX (n + 1) k) (n + 1) sLast.1.1 :=
    (exists_simplexStar_eq_singleton_iff_isBoundaryFace sLast).mp ⟨_, hlast⟩
  have hsLast_img_bdy : (familyXPre (n + 1) k).IsBoundaryRidge (n + 1)
      (sLast.1.1.image Subtype.val) :=
    (isBoundaryFace_familyX_iff hm sLast).mp hbdy
  let σCol := collarCell hk hsLast_img_bdy
  obtain ⟨j₀, -, hj₀_uniq⟩ := collarCell_face_eq_s hk hsLast_img_bdy
  let j₁ : Fin (n + 2) := if (0 : Fin (n + 2)) = j₀ then ⟨1, by omega⟩ else 0
  have hj₁_ne : j₁ ≠ j₀ := by
    dsimp only [j₁]; split_ifs with h0
    · intro h; have := congrArg Fin.val (h0.trans h.symm); simp at this
    · exact h0
  let tNew := σCol.face j₁
  have htNew_ne_s : tNew.1.1.image Subtype.val ≠ sLast.1.1.image Subtype.val := by
    intro heq
    have h1 : tNew = oldCell hk (liftRidgeCell hm hsLast_img_bdy) := by
      apply RealizationCell.ext; apply Finset.image_injective Subtype.val_injective
      rw [heq, oldCell_image_val, liftRidgeCell_image_val]
    exact hj₁_ne (hj₀_uniq j₁ ⟨heq, h1⟩)
  have htNew_bdy : IsBoundaryFace (familyX (n + 1) (k + 1)) (n + 1) tNew.1.1 :=
    (isBoundaryFace_collarCell_face_iff hk hsLast_img_bdy j₁).mpr htNew_ne_s
  have htNew_star : simplexStar (familyX (n + 1) (k + 1)) tNew = {σCol} := by
    obtain ⟨η, hη⟩ := (exists_simplexStar_eq_singleton_iff_isBoundaryFace tNew).mpr htNew_bdy
    have hη_eq : σCol = η := Set.mem_singleton_iff.mp
      (hη ▸ mem_simplexStar_iff.mpr (σCol.face_val_subset j₁))
    exact hη.trans (congrArg Set.singleton hη_eq.symm)
  let liftCochain : SimplicialCochain (familyX (n + 1) (k + 1)) (ZMod 2) n :=
    (∑ i : Fin d, (fun r ↦ if r = oldCell hk (s i) then 1 else 0)) +
      (fun r ↦ if r = tNew then 1 else 0)
  have hδ_tNew : coboundaryMap (familyX (n + 1) (k + 1)) (ZMod 2) n
      (fun r ↦ if r = tNew then 1 else 0) =
      fun η ↦ if η = σCol then 1 else 0 := by
    ext η
    rw [coboundaryMap_single_zmod2]
    have hiff : tNew.1.1 ⊆ η.1.1 ↔ η = σCol := by
      have h1 : η ∈ simplexStar (familyX (n + 1) (k + 1)) tNew ↔ η = σCol := by
        rw [htNew_star, Set.mem_singleton_iff]
      simpa only [mem_simplexStar_iff] using h1
    by_cases hsub : tNew.1.1 ⊆ η.1.1
    · obtain rfl := hiff.mp hsub
      simp only [hsub, ↓reduceIte]
    · have hne : η ≠ σCol := fun h ↦ hsub (hiff.mpr h)
      simp only [hsub, ↓reduceIte, hne]
  have hϕ_eq_sum : (∑ i : Fin d, (fun r ↦ if r = s i then (1 : ZMod 2) else 0)) = ϕ := by
    rw [hϕ_sum]
    ext r
    simp only [Finset.sum_apply, Pi.single_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hr : r = s i
    · subst hr; simp
    · simp [hr]
  have hδ_old : coboundaryMap (familyX (n + 1) (k + 1)) (ZMod 2) n
      (∑ i : Fin d, (fun r ↦ if r = oldCell hk (s i) then 1 else 0)) =
      fun η ↦ (if η = oldCell hk τ then (1 : ZMod 2) else 0) +
        (if η = σCol then 1 else 0) := by
    ext η
    rw [map_sum, Finset.sum_apply]
    rcases cell_familyX_succ_eq_old_or_collar hk η with ⟨η₀, rfl⟩ | ⟨t, htB, rfl⟩
    · have hterm_eq : ∀ i : Fin d,
          coboundaryMap (familyX (n + 1) (k + 1)) (ZMod 2) n
            (fun r ↦ if r = oldCell hk (s i) then 1 else 0) (oldCell hk η₀) =
          coboundaryMap (familyX (n + 1) k) (ZMod 2) n
            (fun r ↦ if r = s i then 1 else 0) η₀ := fun i ↦ by
        rw [coboundaryMap_single_zmod2, coboundaryMap_single_zmod2]
        have hiff := oldCell_subset_oldCell_iff hk (s i) η₀
        by_cases hsub : (s i).1.1 ⊆ η₀.1.1
        · simp only [hsub, ↓reduceIte, hiff.mpr hsub]
        · have hns : ¬ (oldCell hk (s i)).1.1 ⊆ (oldCell hk η₀).1.1 := fun h ↦ hsub (hiff.mp h)
          simp only [hsub, ↓reduceIte, hns]
      simp_rw [hterm_eq]
      rw [← Finset.sum_apply, ← map_sum, hϕ_eq_sum]
      have hne_col : oldCell hk η₀ ≠ σCol := oldCell_ne_collarCell hk η₀ hsLast_img_bdy
      simp only [hne_col, ↓reduceIte, add_zero]
      have heq_iff := @Function.Injective.eq_iff _ _ _ (oldCell_injective hk) η₀ τ
      by_cases hητ : η₀ = τ
      · subst hητ
        rw [coboundaryMap_isDepthAttaining_apply_self hϕ]
        simp only [↓reduceIte]
      · have hns : oldCell hk η₀ ≠ oldCell hk τ := fun h ↦ hητ (heq_iff.mp h)
        rw [coboundaryMap_isDepthAttaining_apply_ne hϕ hητ]
        simp only [hns, ↓reduceIte]
    · have hne_old : collarCell hk htB ≠ oldCell hk τ :=
        (oldCell_ne_collarCell hk τ htB).symm
      simp_rw [coboundaryMap_single_zmod2, oldCell_subset_collarCell_iff]
      by_cases hts : t = sLast.1.1.image Subtype.val
      · subst hts
        have hcol_eq : collarCell hk htB = σCol := rfl
        simp only [hne_old, ↓reduceIte]
        simp only [hcol_eq, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩]
        · simp [sLast]
        · intro i _ hi
          have hne_s : (s i).1.1.image Subtype.val ≠ sLast.1.1.image Subtype.val := fun heq ↦
            hi (hs_inj (RealizationCell.ext (Finset.image_injective Subtype.val_injective heq)))
          simp [hne_s]
        · simp
      · have hcol_ne : collarCell hk htB ≠ σCol := fun heq ↦
          hts (collarCell_injective hk htB hsLast_img_bdy heq)
        simp only [hne_old, ↓reduceIte, hcol_ne, add_zero]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne_t : (s i).1.1.image Subtype.val ≠ t := by
          intro himg_t
          have hbdy_si : IsBoundaryFace (familyX (n + 1) k) (n + 1) (s i).1.1 :=
            (isBoundaryFace_familyX_iff hm (s i)).mpr (himg_t.symm ▸ htB)
          obtain ⟨η₀, hη₀⟩ :=
            (exists_simplexStar_eq_singleton_iff_isBoundaryFace (s i)).mpr hbdy_si
          by_cases hilt : i.1 + 1 < d
          · have h2 := hstar i hilt
            have hne_pair : τseq i ≠ τseq ⟨i.1 + 1, hilt⟩ := fun heqτ ↦ by
              have := congrArg Fin.val (hτ_inj heqτ)
              simp at this
            have hm1 : τseq i ∈ simplexStar (familyX (n + 1) k) (s i) :=
              h2 ▸ Set.mem_insert _ _
            have hm2 : τseq ⟨i.1 + 1, hilt⟩ ∈ simplexStar (familyX (n + 1) k) (s i) :=
              h2 ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
            rw [hη₀, Set.mem_singleton_iff] at hm1 hm2
            exact hne_pair (hm1.trans hm2.symm)
          · have hi_lt : i.1 < d := i.2
            have hieq : i = ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩ :=
              Fin.ext (show i.1 = d - 1 by omega)
            rw [hieq] at himg_t
            exact hts himg_t.symm
        simp [hne_t]
  have hδ_lift : coboundaryMap (familyX (n + 1) (k + 1)) (ZMod 2) n liftCochain =
      fun η ↦ if η = oldCell hk τ then 1 else 0 := by
    dsimp only [liftCochain]
    rw [map_add, hδ_old, hδ_tNew]
    ext η
    dsimp only [Pi.add_apply]
    split_ifs <;> decide
  have _ : Finite (TauCeti.SetLike.Face (familyX (n + 1) (k + 1))) :=
    (isSimplicialBall_familyX (m := n + 1) (k := k + 1) hm).1.finite_face
  have hnorm_lift : cochainHammingNorm liftCochain ≤ d + 1 :=
    (cochainHammingNorm_add_le _ _).trans
      (Nat.add_le_add (cochainHammingNorm_sum_single_ite_le d (fun i ↦ oldCell hk (s i)))
        (le_of_eq (cochainHammingNorm_single_ite (K := familyX (n + 1) (k + 1)) tNew)))
  exact (simplexDepth_le_of_coboundaryMap_eq_ite hδ_lift).trans hnorm_lift

private theorem ge_simplexDepth_familyX_oldCell {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (τ : (familyX (n + 1) k).RealizationCell (n + 1)) :
    simplexDepth (familyX (n + 1) k) (n + 1) τ + 1 ≤
      simplexDepth (familyX (n + 1) (k + 1)) (n + 1) (oldCell hk τ) := by
  classical
  have hm : 1 ≤ n + 1 := Nat.succ_pos n
  have hball_succ := isSimplicialBall_familyX (m := n + 1) (k := k + 1) hm
  have hM_succ := hball_succ.1
  have hnb_succ := isNonBranching_familyX (m := n + 1) (k := k + 1) hm
  have _ : Finite (TauCeti.SetLike.Face (familyX (n + 1) (k + 1))) := hM_succ.finite_face
  have hHm_succ : Subsingleton ((familyX (n + 1) (k + 1)).SimplicialHomology (ZMod 2) (n + 1)) :=
    hball_succ.subsingleton_simplicialHomology (ZMod 2) n
  have hlower : simplexDepth (familyX (n + 1) k) (n + 1) τ + 1 ≤
      simplexDepth (familyX (n + 1) (k + 1)) (n + 1) (oldCell hk τ) := by
    obtain ⟨ψ, hψ⟩ := exists_isDepthAttainingCochain hM_succ hHm_succ (oldCell hk τ)
    obtain ⟨hd', s', τ', hs'_inj, hτ'_inj, hτ'_0, hψ_sum, hstar', hlast'⟩ :=
      exists_chain_of_isDepthAttainingCochain hM_succ hnb_succ hψ
    let d' := simplexDepth (familyX (n + 1) (k + 1)) (n + 1) (oldCell hk τ)
    have hd'_pos : 1 ≤ d' := hd'
    have hbdy_last : IsBoundaryFace (familyX (n + 1) (k + 1)) (n + 1)
        (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).1.1 :=
      (exists_simplexStar_eq_singleton_iff_isBoundaryFace _).mp ⟨_, hlast'⟩
    have hd'_gt1 : 1 < d' := by
      by_contra hle1
      have hd'1 : d' = 1 := by omega
      have h0_eq : (⟨0, hd'_pos⟩ : Fin d') = ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩ := by
        ext; simp [hd'1]
      have hsub_τ0 : (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).1.1 ⊆ (oldCell hk τ).1.1 := by
        have hmem_star : τ' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩ ∈
            simplexStar (familyX (n + 1) (k + 1))
              (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩) :=
          hlast' ▸ Set.mem_singleton _
        have hτ_last : τ' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩ = oldCell hk τ :=
          (congrArg τ' h0_eq.symm).trans hτ'_0
        rw [hτ_last] at hmem_star
        exact mem_simplexStar_iff.mp hmem_star
      have himg_old : (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).1.1.image Subtype.val ⊆
          τ.1.1.image Subtype.val := by
        rw [← oldCell_image_val hk τ]
        exact Finset.image_subset_image hsub_τ0
      have hs'_mem_k : (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).1.1.image Subtype.val ∈
          familyXPre (n + 1) k := by
        have hne_s : (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).1.1.Nonempty := by
          rw [← Finset.card_pos, (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).2]; omega
        exact ((familyXPre (n + 1) k).isRelLowerSet_faces (mem_familyX_iff.mp τ.1.2)).2
          himg_old (hne_s.image Subtype.val)
      let r₀ : (familyX (n + 1) k).RealizationCell n :=
        ⟨⟨liftFace _ hs'_mem_k, liftFace_mem hs'_mem_k⟩, by
          rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftFace_image_val,
            Finset.card_image_of_injective _ Subtype.val_injective,
            (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).2]⟩
      have heq_old : oldCell hk r₀ = s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩ := by
        apply RealizationCell.ext; apply Finset.image_injective Subtype.val_injective
        rw [oldCell_image_val, liftFace_image_val]
      exact oldCell_not_isBoundaryFace_succ hm hk r₀ (heq_old ▸ hbdy_last)
    have hτ'_old : ∀ i : Fin d', i.1 + 1 < d' →
        ∃ η : (familyX (n + 1) k).RealizationCell (n + 1), τ' i = oldCell hk η := by
      intro i hi
      rcases cell_familyX_succ_eq_old_or_collar hk (τ' i) with ⟨η, hη⟩ | ⟨t, htB, hcol⟩
      · exact ⟨η, hη⟩
      · exfalso
        by_cases hi0 : i.1 = 0
        · have hi0_eq : i = ⟨0, hd'_pos⟩ := by ext; exact hi0
          rw [hi0_eq, hτ'_0] at hcol
          exact oldCell_ne_collarCell hk τ htB hcol
        · have hipred : i.1 - 1 + 1 < d' := by omega
          let iPrev : Fin d' := ⟨i.1 - 1, by omega⟩
          have hmem_prev : τ' i ∈ simplexStar (familyX (n + 1) (k + 1)) (s' iPrev) := by
            have h1 := hstar' iPrev hipred
            have hidx : (⟨iPrev.1 + 1, hipred⟩ : Fin d') = i := by ext; simp [iPrev]; omega
            rw [hidx] at h1
            exact h1 ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
          have hmem_curr : τ' i ∈ simplexStar (familyX (n + 1) (k + 1)) (s' i) :=
            (hstar' i hi) ▸ Set.mem_insert _ _
          obtain ⟨jP, hjP⟩ := ((collarCell hk htB).exists_face_eq_iff_subset _).mpr
            (hcol ▸ mem_simplexStar_iff.mp hmem_prev)
          obtain ⟨jC, hjC⟩ := ((collarCell hk htB).exists_face_eq_iff_subset _).mpr
            (hcol ▸ mem_simplexStar_iff.mp hmem_curr)
          have hnbdy_of_step : ∀ (a : Fin d') (ha : a.1 + 1 < d'),
              ¬ IsBoundaryFace (familyX (n + 1) (k + 1)) (n + 1) (s' a).1.1 := by
            intro a ha hb
            obtain ⟨ω, hω⟩ := (exists_simplexStar_eq_singleton_iff_isBoundaryFace (s' a)).mpr hb
            have h1 := hstar' a ha
            have hne : τ' a ≠ τ' ⟨a.1 + 1, ha⟩ := fun h ↦ by
              have := congrArg Fin.val (hτ'_inj h); simp at this
            have hm1 : τ' a ∈ simplexStar (familyX (n + 1) (k + 1)) (s' a) :=
              h1 ▸ Set.mem_insert _ _
            have hm2 : τ' ⟨a.1 + 1, ha⟩ ∈ simplexStar (familyX (n + 1) (k + 1)) (s' a) :=
              h1 ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
            rw [hω, Set.mem_singleton_iff] at hm1 hm2
            exact hne (hm1.trans hm2.symm)
          have hP_s : ((collarCell hk htB).face jP).1.1.image Subtype.val = t := by
            by_contra hne
            exact hnbdy_of_step iPrev hipred
              (hjP ▸ (isBoundaryFace_collarCell_face_iff hk htB jP).mpr hne)
          have hC_s : ((collarCell hk htB).face jC).1.1.image Subtype.val = t := by
            by_contra hne
            exact hnbdy_of_step i hi
              (hjC ▸ (isBoundaryFace_collarCell_face_iff hk htB jC).mpr hne)
          have hface_eq : (collarCell hk htB).face jP = (collarCell hk htB).face jC := by
            apply RealizationCell.ext; apply Finset.image_injective Subtype.val_injective
            exact hP_s.trans hC_s.symm
          have := congrArg Fin.val (hs'_inj (hjP.symm.trans (hface_eq.trans hjC)))
          simp only [iPrev] at this
          omega
    have hs'_old : ∀ i : Fin (d' - 1),
        ∃ r : (familyX (n + 1) k).RealizationCell n, s' ⟨i.1, by omega⟩ = oldCell hk r := by
      intro i
      have hi : i.1 + 1 < d' := by have := i.2; omega
      obtain ⟨η, hη⟩ := hτ'_old ⟨i.1, by omega⟩ hi
      have hsub : (s' ⟨i.1, by omega⟩).1.1 ⊆ (oldCell hk η).1.1 := by
        have hmem : τ' ⟨i.1, by omega⟩ ∈
            simplexStar (familyX (n + 1) (k + 1)) (s' ⟨i.1, by omega⟩) :=
          (hstar' ⟨i.1, by omega⟩ hi) ▸ Set.mem_insert _ _
        exact hη ▸ mem_simplexStar_iff.mp hmem
      have himg_old : (s' ⟨i.1, by omega⟩).1.1.image Subtype.val ⊆ η.1.1.image Subtype.val := by
        rw [← oldCell_image_val hk η]
        exact Finset.image_subset_image hsub
      have hmem_k : (s' ⟨i.1, by omega⟩).1.1.image Subtype.val ∈ familyXPre (n + 1) k := by
        have hne : (s' ⟨i.1, by omega⟩).1.1.Nonempty := by
          rw [← Finset.card_pos, (s' ⟨i.1, by omega⟩).2]; omega
        exact ((familyXPre (n + 1) k).isRelLowerSet_faces (mem_familyX_iff.mp η.1.2)).2
          himg_old (hne.image Subtype.val)
      let r : (familyX (n + 1) k).RealizationCell n :=
        ⟨⟨liftFace _ hmem_k, liftFace_mem hmem_k⟩, by
          rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftFace_image_val,
            Finset.card_image_of_injective _ Subtype.val_injective, (s' ⟨i.1, by omega⟩).2]⟩
      refine ⟨r, RealizationCell.ext (Finset.image_injective Subtype.val_injective ?_)⟩
      rw [oldCell_image_val, liftFace_image_val]
    choose r hr using hs'_old
    let ϕ' : SimplicialCochain (familyX (n + 1) k) (ZMod 2) n :=
      ∑ i : Fin (d' - 1), (fun c ↦ if c = r i then (1 : ZMod 2) else 0)
    have hψ_eq_sum : ψ = ∑ i : Fin d', (fun c ↦ if c = s' i then (1 : ZMod 2) else 0) := by
      rw [hψ_sum]
      ext c
      simp only [Finset.sum_apply, Pi.single_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hc : c = s' i
      · subst hc; simp
      · simp [hc]
    have hδϕ' : coboundaryMap (familyX (n + 1) k) (ZMod 2) n ϕ' =
        fun η ↦ if η = τ then 1 else 0 := by
      ext η
      have hterm_eq : ∀ i : Fin (d' - 1),
          coboundaryMap (familyX (n + 1) k) (ZMod 2) n
            (fun c ↦ if c = r i then 1 else 0) η =
          coboundaryMap (familyX (n + 1) (k + 1)) (ZMod 2) n
            (fun c ↦ if c = s' ⟨i.1, by omega⟩ then 1 else 0) (oldCell hk η) := by
        intro i
        rw [coboundaryMap_single_zmod2]
        conv_rhs => rw [coboundaryMap_single_zmod2 (r := s' ⟨i.1, by omega⟩)]
        have h1 : (r i).1.1 ⊆ η.1.1 ↔ (s' ⟨i.1, by omega⟩).1.1 ⊆ (oldCell hk η).1.1 := by
          rw [hr i, oldCell_subset_oldCell_iff]
        by_cases hsub : (r i).1.1 ⊆ η.1.1
        · simp only [hsub, ↓reduceIte, h1.mp hsub]
        · have hns : ¬ (s' ⟨i.1, by omega⟩).1.1 ⊆ (oldCell hk η).1.1 := fun h ↦ hsub (h1.mpr h)
          simp only [hsub, ↓reduceIte, hns]
      have hlast_zero : coboundaryMap (familyX (n + 1) (k + 1)) (ZMod 2) n
          (fun c ↦ if c = s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩ then (1 : ZMod 2) else 0)
          (oldCell hk η) = 0 := by
        rw [coboundaryMap_single_zmod2]
        have hnsub : ¬ (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).1.1 ⊆ (oldCell hk η).1.1 := by
          intro hsub_η
          have himg_η : (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).1.1.image Subtype.val ⊆
              η.1.1.image Subtype.val := by
            rw [← oldCell_image_val hk η]
            exact Finset.image_subset_image hsub_η
          have hmem_k : (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).1.1.image Subtype.val ∈
              familyXPre (n + 1) k := by
            have hne_s : (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).1.1.Nonempty := by
              rw [← Finset.card_pos, (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).2]; omega
            exact ((familyXPre (n + 1) k).isRelLowerSet_faces (mem_familyX_iff.mp η.1.2)).2
              himg_η (hne_s.image Subtype.val)
          let r_last : (familyX (n + 1) k).RealizationCell n :=
            ⟨⟨liftFace _ hmem_k, liftFace_mem hmem_k⟩, by
              rw [← Finset.card_image_of_injective _ Subtype.val_injective, liftFace_image_val,
                Finset.card_image_of_injective _ Subtype.val_injective,
                (s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩).2]⟩
          have heq_last : oldCell hk r_last = s' ⟨d' - 1, Nat.sub_lt hd'_pos zero_lt_one⟩ := by
            apply RealizationCell.ext; apply Finset.image_injective Subtype.val_injective
            rw [oldCell_image_val, liftFace_image_val]
          exact oldCell_not_isBoundaryFace_succ hm hk r_last (heq_last ▸ hbdy_last)
        simp [hnsub]
      dsimp only [ϕ']
      rw [map_sum, Finset.sum_apply]
      simp_rw [hterm_eq]
      have hsplit := sum_fin_eq_sum_init_add_last hd'_pos
        (fun i ↦ coboundaryMap (familyX (n + 1) (k + 1)) (ZMod 2) n
          (fun c ↦ if c = s' i then (1 : ZMod 2) else 0) (oldCell hk η))
      rw [hlast_zero, add_zero] at hsplit
      rw [← hsplit, ← Finset.sum_apply, ← map_sum, ← hψ_eq_sum]
      have heq_iff := @Function.Injective.eq_iff _ _ _ (oldCell_injective hk) η τ
      by_cases hητ : η = τ
      · subst hητ
        rw [coboundaryMap_isDepthAttaining_apply_self hψ]
        simp only [↓reduceIte]
      · have hns : oldCell hk η ≠ oldCell hk τ := fun h ↦ hητ (heq_iff.mp h)
        rw [coboundaryMap_isDepthAttaining_apply_ne hψ hns]
        simp only [hητ, ↓reduceIte]
    have _ : Finite (TauCeti.SetLike.Face (familyX (n + 1) k)) :=
      (isSimplicialBall_familyX (m := n + 1) (k := k) hm).1.finite_face
    have hnorm_ϕ' : cochainHammingNorm ϕ' ≤ d' - 1 :=
      cochainHammingNorm_sum_single_ite_le (d' - 1) r
    have hle := (simplexDepth_le_of_coboundaryMap_eq_ite hδϕ').trans hnorm_ϕ'
    omega
  exact hlower

/-- Every old `(n + 1)`-cell `oldCell hk τ` of `familyX (n + 1) k` (`1 ≤ n`, `1 ≤ k`) has its
depth increased by exactly `1` in `familyX (n + 1) (k + 1)`. -/
theorem simplexDepth_familyX_oldCell {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (τ : (familyX (n + 1) k).RealizationCell (n + 1)) :
    simplexDepth (familyX (n + 1) (k + 1)) (n + 1) (oldCell hk τ) =
      simplexDepth (familyX (n + 1) k) (n + 1) τ + 1 :=
  le_antisymm (simplexDepth_familyX_oldCell_le hn hk τ) (ge_simplexDepth_familyX_oldCell hn hk τ)

/-- On `familyX m k` (`2 ≤ m`, `1 ≤ k`), `simplicialRadius (familyX m k) m = k`. -/
theorem simplicialRadius_familyX {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    simplicialRadius (familyX m k) m = k := by
  cases m with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ q =>
      have hn : 1 ≤ q + 1 := Nat.succ_pos q
      have hm1 : 1 ≤ q + 2 := by omega
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => exact simplicialRadius_familyX_one hm
        | succ k' =>
          have hk1 : 1 ≤ k' + 1 := Nat.succ_pos k'
          have ihk : simplicialRadius (familyX (q + 2) (k' + 1)) (q + 2) = k' + 1 := by
            simpa only [Nat.add_assoc] using ih hk1
          have hM_k := (isSimplicialBall_familyX (m := q + 2) (k := k' + 1) hm1).1
          have hM_succ := (isSimplicialBall_familyX (m := q + 2) (k := k' + 2) hm1).1
          have _ : Finite (TauCeti.SetLike.Face (familyX (q + 2) (k' + 1))) := hM_k.finite_face
          have _ : Finite (TauCeti.SetLike.Face (familyX (q + 2) (k' + 2))) := hM_succ.finite_face
          have hle : simplicialRadius (familyX (q + 2) (k' + 2)) (q + 2) ≤ k' + 2 := by
            rw [simplicialRadius_def]
            refine csSup_le ?_ ?_
            · obtain ⟨σ₀⟩ := hM_succ.2.1
              exact ⟨_, σ₀, rfl⟩
            · rintro _ ⟨σ, rfl⟩
              dsimp only
              change simplexDepth (familyX (q + 2) (k' + 2)) (q + 2) σ ≤ k' + 2
              rcases cell_familyX_succ_eq_old_or_collar hk1 σ with ⟨τ, rfl⟩ | ⟨s, hs, rfl⟩
              · have h1 := simplexDepth_familyX_oldCell hn hk1 τ
                change simplexDepth (familyX (q + 2) (k' + 2)) (q + 2) (oldCell hk1 τ) =
                  simplexDepth (familyX (q + 2) (k' + 1)) (q + 2) τ + 1 at h1
                have hle_rad := simplexDepth_le_simplicialRadius τ
                change simplexDepth (familyX (q + 2) (k' + 1)) (q + 2) τ ≤
                  simplicialRadius (familyX (q + 2) (k' + 1)) (q + 2) at hle_rad
                change simplexDepth (familyX (q + 2) (k' + 2)) (q + 2) (oldCell hk1 τ) ≤ k' + 2
                omega
              · have h1 := simplexDepth_familyX_collarCell hn hk1 hs
                change simplexDepth (familyX (q + 2) (k' + 2)) (q + 2) (collarCell hk1 hs) = 1
                  at h1
                change simplexDepth (familyX (q + 2) (k' + 2)) (q + 2) (collarCell hk1 hs) ≤
                  k' + 2
                omega
          have hge : k' + 2 ≤ simplicialRadius (familyX (q + 2) (k' + 2)) (q + 2) := by
            have hHm_k := (isSimplicialBall_familyX (m := q + 2) (k := k' + 1) hm1
              ).subsingleton_simplicialHomology (ZMod 2) (q + 1)
            obtain ⟨τmax, φmax, hτmax, hτeq⟩ :=
              exists_isDepthAttainingCochain_cochainHammingNorm_eq_simplicialRadius hM_k hHm_k
            have hdepth_τ : simplexDepth (familyX (q + 2) (k' + 1)) (q + 2) τmax = k' + 1 := by
              have hτnorm := (isDepthAttainingCochain_succ_iff.mp hτmax).2
              rw [← hτnorm, hτeq, ihk]
            have h1 := simplexDepth_familyX_oldCell hn hk1 τmax
            have h2 := simplexDepth_le_simplicialRadius (K := familyX (q + 2) (k' + 2))
              (oldCell hk1 τmax)
            change simplexDepth (familyX (q + 2) (k' + 2)) (q + 2) (oldCell hk1 τmax) ≤
              simplicialRadius (familyX (q + 2) (k' + 2)) (q + 2) at h2
            change simplexDepth (familyX (q + 2) (k' + 2)) (q + 2) (oldCell hk1 τmax) =
              simplexDepth (familyX (q + 2) (k' + 1)) (q + 2) τmax + 1 at h1
            omega
          change simplicialRadius (familyX (q + 2) (k' + 2)) (q + 2) = k' + 2
          omega

/-- **Lemma 2.13** (`arXiv:1209.5091`, lines 491–500): for all $m \ge 2$ and $k \ge 1$,
$h^{m - 1}(X_k) = 1 / k$. -/
theorem coboundaryCheeger_familyX {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    coboundaryCheeger (familyX m k) (m - 1) = 1 / (k : ℝ) := by
  have hm1 : 1 ≤ m := by omega
  have hball := isSimplicialBall_familyX (m := m) (k := k) hm1
  have hM := hball.1
  have hHm : Subsingleton ((familyX m k).SimplicialHomology (ZMod 2) m) := by
    cases m with
    | zero => omega
    | succ n => exact hball.subsingleton_simplicialHomology (ZMod 2) n
  have hHco : Subsingleton (SimplicialCohomology (familyX m k) (ZMod 2) (m - 1)) := by
    cases m with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ q => exact hball.subsingleton_simplicialCohomology (ZMod 2) q
  rw [coboundaryCheeger_pred_eq_one_div_simplicialRadius hM hHco hHm,
    simplicialRadius_familyX hm hk]

end Lemma213

/-! ### 3. Lemma 2.14 ($h_m(X_k) \ge m - 1$) and Proposition 2.10(1) bounds -/

section Lemma214AndProp210

private theorem prevChainHammingNorm_orderedOutBoundary_eq {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ}
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) (n + 1)) :
    prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) (n + 1) ϕ) =
      chainHammingNorm (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ) :=
  rfl

private theorem boundary_single_zmod2_apply {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (σ : K.RealizationCell (n + 1)) (a : ZMod 2)
    (r : K.RealizationCell n) :
    TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n (Finsupp.single σ a) r =
      if r.1.1 ⊆ σ.1.1 then a else 0 := by
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply,
    TauCeti.OrderedSimplicialChain.boundary_single_one]
  split_ifs with hsub
  · obtain ⟨j, hj⟩ := (σ.exists_face_eq_iff_subset r).mpr hsub
    rw [← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    have hneg : (-1 : ZMod 2) = 1 := by decide
    simp [hneg]
  · rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset _ _ _ hsub,
      smul_zero]

private theorem card_boundary_filter_old_collar_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (ϕ : TauCeti.OrderedSimplicialChain (familyX (n + 1) (k + 1)) (ZMod 2) (n + 1))
    (ih : ∀ ψ : TauCeti.OrderedSimplicialChain (familyX (n + 1) k) (ZMod 2) (n + 1),
      ψ ≠ 0 → (n : ℝ) ≤ (prevChainHammingNorm
        ((familyX (n + 1) k).orderedOutBoundary (ZMod 2) (n + 1) ψ) : ℝ) /
        (chainHammingNorm ψ : ℝ)) :
    (n : ℝ) * (chainHammingNorm ϕ : ℝ) ≤
      (prevChainHammingNorm
        ((familyX (n + 1) (k + 1)).orderedOutBoundary (ZMod 2) (n + 1) ϕ) : ℝ) := by
  classical
  have hm : 1 ≤ n + 1 := Nat.succ_pos n
  have hM_k := (isSimplicialBall_familyX (m := n + 1) (k := k) hm).1
  have hM_succ := (isSimplicialBall_familyX (m := n + 1) (k := k + 1) hm).1
  have _ : Finite (TauCeti.SetLike.Face (familyX (n + 1) k)) := hM_k.finite_face
  have _ : Finite (TauCeti.SetLike.Face (familyX (n + 1) (k + 1))) := hM_succ.finite_face
  let _ := Fintype.ofFinite ((familyX (n + 1) k).RealizationCell (n + 1))
  let _ := Fintype.ofFinite ((familyX (n + 1) k).RealizationCell n)
  let _ := Fintype.ofFinite ((familyX (n + 1) (k + 1)).RealizationCell (n + 1))
  let _ := Fintype.ofFinite ((familyX (n + 1) (k + 1)).RealizationCell n)
  let isOld : (familyX (n + 1) (k + 1)).RealizationCell (n + 1) → Prop :=
    fun σ ↦ ∃ τ : (familyX (n + 1) k).RealizationCell (n + 1), σ = oldCell hk τ
  let ψ : TauCeti.OrderedSimplicialChain (familyX (n + 1) k) (ZMod 2) (n + 1) :=
    ∑ τ : (familyX (n + 1) k).RealizationCell (n + 1), Finsupp.single τ (ϕ (oldCell hk τ))
  have hψ_apply : ∀ τ, ψ τ = ϕ (oldCell hk τ) := fun τ ↦ by
    dsimp only [ψ]
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single τ
      (fun η _ hne ↦ by simp [Finsupp.single_eq_of_ne hne.symm])
      (fun h ↦ (h (Finset.mem_univ τ)).elim), Finsupp.single_eq_same]
  let S_old := ϕ.support.filter isOld
  let S_col := ϕ.support.filter (fun σ ↦ ¬ isOld σ)
  have hnorm_split : chainHammingNorm ϕ = S_old.card + S_col.card := by
    rw [chainHammingNorm_def, Finset.card_filter_add_card_filter_not]
  have hψ_card : chainHammingNorm ψ = S_old.card := by
    rw [chainHammingNorm_def]
    refine Finset.card_bij (fun τ _ ↦ oldCell hk τ)
      (fun τ hτ ↦ Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr (hψ_apply τ ▸ Finsupp.mem_support_iff.mp hτ), ⟨τ, rfl⟩⟩)
      (fun _ _ _ _ h ↦ oldCell_injective hk h)
      (fun σ hσ ↦ by
        obtain ⟨hσs, τ, rfl⟩ := Finset.mem_filter.mp hσ
        exact ⟨τ, Finsupp.mem_support_iff.mpr ((hψ_apply τ).symm ▸
          Finsupp.mem_support_iff.mp hσs), rfl⟩)
  have hψ_bdy_bound : (n : ℝ) * (S_old.card : ℝ) ≤
      (prevChainHammingNorm
        ((familyX (n + 1) k).orderedOutBoundary (ZMod 2) (n + 1) ψ) : ℝ) := by
    rw [← hψ_card]
    by_cases hψ0 : ψ = 0
    · simp [hψ0]
    · have hpos : (0 : ℝ) < (chainHammingNorm ψ : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt chainHammingNorm_eq_zero_iff.mp hψ0))
      exact (le_div_iff₀ hpos).mp (ih ψ hψ0)
  let B_old := (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support.filter
    (fun r ↦ ∃ r₀ : (familyX (n + 1) k).RealizationCell n, r = oldCell hk r₀)
  let B_new := (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support.filter
    (fun r ↦ ¬ ∃ r₀ : (familyX (n + 1) k).RealizationCell n, r = oldCell hk r₀)
  have hbdy_split :
      prevChainHammingNorm ((familyX (n + 1) (k + 1)).orderedOutBoundary (ZMod 2) (n + 1) ϕ) =
        B_old.card + B_new.card := by
    rw [prevChainHammingNorm_orderedOutBoundary_eq, chainHammingNorm_def,
      Finset.card_filter_add_card_filter_not]
  let B_ψ := (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ψ).support
  have hBψ_eq : prevChainHammingNorm
      ((familyX (n + 1) k).orderedOutBoundary (ZMod 2) (n + 1) ψ) = B_ψ.card := rfl
  have hcol_desc : ∀ σ ∈ S_col,
      ∃ (s : Finset ℕ) (hs : (familyXPre (n + 1) k).IsBoundaryRidge (n + 1) s),
        σ = collarCell hk hs := fun σ hσ ↦ by
    rcases cell_familyX_succ_eq_old_or_collar hk σ with h | h
    · exact ((Finset.mem_filter.mp hσ).2 h).elim
    · exact h
  have hϕ_split : ϕ = (∑ σ ∈ S_old, Finsupp.single σ (ϕ σ)) +
      ∑ σ ∈ S_col, Finsupp.single σ (ϕ σ) := by
    ext η
    rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
    by_cases hη : η ∈ ϕ.support
    · by_cases hold : isOld η
      · rw [Finset.sum_eq_single η (fun _ _ hne ↦ by simp [Finsupp.single_eq_of_ne hne.symm])
            (fun h ↦ (h (Finset.mem_filter.mpr ⟨hη, hold⟩)).elim),
          Finset.sum_eq_zero fun σ hσ ↦ by
            have hne : σ ≠ η := by rintro rfl; exact (Finset.mem_filter.mp hσ).2 hold
            simp [Finsupp.single_eq_of_ne hne.symm],
          Finsupp.single_eq_same, add_zero]
      · rw [Finset.sum_eq_zero fun σ hσ ↦ by
            have hne : σ ≠ η := by rintro rfl; exact hold (Finset.mem_filter.mp hσ).2
            simp [Finsupp.single_eq_of_ne hne.symm],
          Finset.sum_eq_single η (fun _ _ hne ↦ by simp [Finsupp.single_eq_of_ne hne.symm])
            (fun h ↦ (h (Finset.mem_filter.mpr ⟨hη, hold⟩)).elim),
          Finsupp.single_eq_same, zero_add]
    · rw [Finsupp.notMem_support_iff.mp hη,
        Finset.sum_eq_zero fun σ hσ ↦ by
          have hne : σ ≠ η := by rintro rfl; exact hη (Finset.mem_filter.mp hσ).1
          simp [Finsupp.single_eq_of_ne hne.symm],
        Finset.sum_eq_zero fun σ hσ ↦ by
          have hne : σ ≠ η := by rintro rfl; exact hη (Finset.mem_filter.mp hσ).1
          simp [Finsupp.single_eq_of_ne hne.symm],
        add_zero]
  let gluingSet : Finset ((familyX (n + 1) (k + 1)).RealizationCell n) :=
    S_col.image fun σ ↦
      if h : ∃ (s : Finset ℕ) (hs : (familyXPre (n + 1) k).IsBoundaryRidge (n + 1) s),
          σ = collarCell hk hs then
        oldCell hk (liftRidgeCell hm h.choose_spec.choose)
      else σ.face 0
  have hglu_card : gluingSet.card ≤ S_col.card := Finset.card_image_le
  have hBψ_sub : B_ψ.image (oldCell hk) ⊆ B_old ∪ gluingSet := by
    intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hr
    by_cases hglu : oldCell hk r₀ ∈ gluingSet
    · exact Finset.mem_union_right _ hglu
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, r₀, rfl⟩)
      rw [Finsupp.mem_support_iff] at hr₀ ⊢
      have hcol_zero : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n
          (∑ σ ∈ S_col, Finsupp.single σ (ϕ σ)) (oldCell hk r₀) = 0 := by
        rw [map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun σ hσ ↦ ?_
        rw [boundary_single_zmod2_apply]
        split_ifs with hsub
        · exfalso
          obtain ⟨s, hs, hσ_eq⟩ := hcol_desc σ hσ
          subst hσ_eq
          have himg_s : r₀.1.1.image Subtype.val = s :=
            (oldCell_subset_collarCell_iff hk r₀ hs).mp hsub
          apply hglu
          rw [Finset.mem_image]
          refine ⟨collarCell hk hs, hσ, ?_⟩
          have hex : ∃ (s' : Finset ℕ) (hs' : (familyXPre (n + 1) k).IsBoundaryRidge (n + 1) s'),
              collarCell hk hs = collarCell hk hs' := ⟨s, hs, rfl⟩
          simp only [hex, ↓reduceDIte]
          have hs'_eq := collarCell_injective hk hs hex.choose_spec.choose
            hex.choose_spec.choose_spec
          apply RealizationCell.ext; apply Finset.image_injective Subtype.val_injective
          simp only [oldCell_image_val, liftRidgeCell_image_val]
          exact hs'_eq ▸ himg_s.symm
        · rfl
      have hold_eq : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n
          (∑ σ ∈ S_old, Finsupp.single σ (ϕ σ)) (oldCell hk r₀) =
          TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ψ r₀ := by
        rw [map_sum, Finsupp.finsetSum_apply]
        have hsub_old : S_old ⊆ Finset.univ.image (oldCell hk) := fun σ hσ ↦ by
          obtain ⟨τ, rfl⟩ := (Finset.mem_filter.mp hσ).2
          exact Finset.mem_image_of_mem _ (Finset.mem_univ τ)
        have hsum_img : ∑ σ ∈ S_old, TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n
              (Finsupp.single σ (ϕ σ)) (oldCell hk r₀) =
            ∑ σ ∈ Finset.univ.image (oldCell hk),
              TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n
                (Finsupp.single σ (ϕ σ)) (oldCell hk r₀) := by
          refine Finset.sum_subset hsub_old fun σ hσ hnot ↦ ?_
          obtain ⟨τ, -, rfl⟩ := Finset.mem_image.mp hσ
          have h0 : ϕ (oldCell hk τ) = 0 := by
            by_contra hne0
            exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne0, ⟨τ, rfl⟩⟩)
          simp [h0]
        rw [hsum_img, Finset.sum_image (fun _ _ _ _ h ↦ oldCell_injective hk h)]
        dsimp only [ψ]
        rw [map_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [boundary_single_zmod2_apply]
        conv_rhs => rw [boundary_single_zmod2_apply]
        have hiff := oldCell_subset_oldCell_iff hk r₀ τ
        by_cases hsub : r₀.1.1 ⊆ τ.1.1
        · simp only [hsub, ↓reduceIte, hiff.mpr hsub]
        · have hns : ¬ (oldCell hk r₀).1.1 ⊆ (oldCell hk τ).1.1 := fun h ↦ hsub (hiff.mp h)
          simp only [hsub, ↓reduceIte, hns]
      conv_lhs => rw [hϕ_split]
      rw [map_add, Finsupp.add_apply, hcol_zero, add_zero, hold_eq]
      exact hr₀
  have hB_old_ge : (B_ψ.card : ℝ) - S_col.card ≤ B_old.card := by
    have h1 : B_ψ.card ≤ B_old.card + S_col.card := by
      have hcard_img : (B_ψ.image (oldCell hk)).card = B_ψ.card :=
        Finset.card_image_of_injective _ (oldCell_injective hk)
      calc B_ψ.card = (B_ψ.image (oldCell hk)).card := hcard_img.symm
        _ ≤ (B_old ∪ gluingSet).card := Finset.card_le_card hBψ_sub
        _ ≤ B_old.card + gluingSet.card := Finset.card_union_le _ _
        _ ≤ B_old.card + S_col.card := Nat.add_le_add_left hglu_card _
    have h1r : (B_ψ.card : ℝ) ≤ (B_old.card : ℝ) + (S_col.card : ℝ) := by exact_mod_cast h1
    linarith
  have hScol_newFaces : (n + 1) * S_col.card ≤ B_new.card := by
    let P := S_col.sigma fun σ ↦
      (Finset.univ : Finset (Fin (n + 2))).filter fun j ↦
        ¬ ∃ r₀ : (familyX (n + 1) k).RealizationCell n, σ.face j = oldCell hk r₀
    have hP_card : P.card = (n + 1) * S_col.card := by
      rw [Finset.card_sigma]
      have hconst : ∀ σ ∈ S_col,
          ((Finset.univ : Finset (Fin (n + 2))).filter fun j ↦
            ¬ ∃ r₀ : (familyX (n + 1) k).RealizationCell n, σ.face j = oldCell hk r₀).card =
            n + 1 := by
        intro σ hσ
        obtain ⟨s, hs, hσ_eq⟩ := hcol_desc σ hσ
        subst hσ_eq
        obtain ⟨j₀, ⟨hj₀_s, hj₀_old⟩, hj₀_uniq⟩ := collarCell_face_eq_s hk hs
        have hfilt_eq : ((Finset.univ : Finset (Fin (n + 2))).filter fun j ↦
            ¬ ∃ r₀ : (familyX (n + 1) k).RealizationCell n,
              (collarCell hk hs).face j = oldCell hk r₀) = Finset.univ.erase j₀ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
            and_true]
          constructor
          · intro hnot heq
            subst heq
            exact hnot ⟨liftRidgeCell hm hs, hj₀_old⟩
          · rintro hj ⟨r₀, hr₀⟩
            have hsub_col : (oldCell hk r₀).1.1 ⊆ (collarCell hk hs).1.1 :=
              hr₀ ▸ (collarCell hk hs).face_val_subset j
            have himg_s : r₀.1.1.image Subtype.val = s :=
              (oldCell_subset_collarCell_iff hk r₀ hs).mp hsub_col
            have hface_s : ((collarCell hk hs).face j).1.1.image Subtype.val = s := by
              rw [hr₀, oldCell_image_val, himg_s]
            have hface_old : (collarCell hk hs).face j =
                oldCell hk (liftRidgeCell hm hs) := by
              apply RealizationCell.ext; apply Finset.image_injective Subtype.val_injective
              rw [hface_s, oldCell_image_val, liftRidgeCell_image_val]
            exact hj (hj₀_uniq j ⟨hface_s, hface_old⟩)
        rw [hfilt_eq, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin]
        omega
      calc ∑ σ ∈ S_col, ((Finset.univ : Finset (Fin (n + 2))).filter fun j ↦
              ¬ ∃ r₀ : (familyX (n + 1) k).RealizationCell n, σ.face j = oldCell hk r₀).card
          = ∑ _σ ∈ S_col, (n + 1) := Finset.sum_congr rfl hconst
        _ = (n + 1) * S_col.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hP_card]
    refine Finset.card_le_card_of_injOn (fun p ↦ p.1.face p.2) ?_ ?_
    · rintro ⟨σ, j⟩ hp
      obtain ⟨hσ, hj⟩ := Finset.mem_sigma.mp hp
      have hj_not := (Finset.mem_filter.mp hj).2
      obtain ⟨s, hs, hσ_eq⟩ := hcol_desc σ hσ
      have hface_ne_s : (σ.face j).1.1.image Subtype.val ≠ s := fun heq ↦ hj_not
        ⟨liftRidgeCell hm hs, RealizationCell.ext (Finset.image_injective Subtype.val_injective
          (by rw [heq, oldCell_image_val, liftRidgeCell_image_val]))⟩
      have hbdy_face : IsBoundaryFace (familyX (n + 1) (k + 1)) (n + 1) (σ.face j).1.1 := by
        subst hσ_eq
        exact (isBoundaryFace_collarCell_face_iff hk hs j).mpr hface_ne_s
      obtain ⟨η_star, hη_star⟩ :=
        (exists_simplexStar_eq_singleton_iff_isBoundaryFace (σ.face j)).mpr hbdy_face
      have hη_eq : σ = η_star := Set.mem_singleton_iff.mp
        (hη_star ▸ mem_simplexStar_iff.mpr (σ.face_val_subset j))
      have hstar_σ : simplexStar (familyX (n + 1) (k + 1)) (σ.face j) = {σ} :=
        hη_star.trans (congrArg Set.singleton hη_eq.symm)
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, hj_not⟩
      have hϕσ : ϕ σ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hσ).1
      have hϕ_eq : (∑ τ ∈ ϕ.support, Finsupp.single τ (ϕ τ)) = ϕ := by
        ext η
        rw [Finsupp.finsetSum_apply]
        by_cases hη : η ∈ ϕ.support
        · rw [Finset.sum_eq_single η (fun _ _ hne ↦ by simp [Finsupp.single_eq_of_ne hne.symm])
              (fun h ↦ (h hη).elim), Finsupp.single_eq_same]
        · rw [Finset.sum_eq_zero fun τ hτ ↦ by
              have hne : τ ≠ η := fun heq ↦ hη (heq ▸ hτ)
              simp [Finsupp.single_eq_of_ne hne.symm],
            Finsupp.notMem_support_iff.mp hη]
      have hbdy_val : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ (σ.face j) = ϕ σ := by
        conv_lhs => rw [← hϕ_eq]
        rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single σ]
        · rw [boundary_single_zmod2_apply]
          simp only [σ.face_val_subset j, ↓reduceIte]
        · intro τ _ hτσ
          have hnsub : ¬ (σ.face j).1.1 ⊆ τ.1.1 := fun hsub ↦ hτσ <| by
            have hmem : τ ∈ simplexStar (familyX (n + 1) (k + 1)) (σ.face j) :=
              mem_simplexStar_iff.mpr hsub
            rwa [hstar_σ, Set.mem_singleton_iff] at hmem
          rw [boundary_single_zmod2_apply]
          simp only [hnsub, ↓reduceIte]
        · intro h; exact (h (Finset.mem_filter.mp hσ).1).elim
      exact hbdy_val ▸ hϕσ
    · rintro ⟨σ₁, j₁⟩ hp₁ ⟨σ₂, j₂⟩ hp₂ heq
      dsimp only at heq
      obtain ⟨hσ₁, hj₁⟩ := Finset.mem_sigma.mp hp₁
      have hj₁_not := (Finset.mem_filter.mp hj₁).2
      obtain ⟨s₁, hs₁, hσ₁_eq⟩ := hcol_desc σ₁ hσ₁
      have hface₁_ne : (σ₁.face j₁).1.1.image Subtype.val ≠ s₁ := fun h1 ↦ hj₁_not
        ⟨liftRidgeCell hm hs₁, RealizationCell.ext (Finset.image_injective Subtype.val_injective
          (by rw [h1, oldCell_image_val, liftRidgeCell_image_val]))⟩
      have hbdy₁ : IsBoundaryFace (familyX (n + 1) (k + 1)) (n + 1) (σ₁.face j₁).1.1 := by
        subst hσ₁_eq; exact (isBoundaryFace_collarCell_face_iff hk hs₁ j₁).mpr hface₁_ne
      obtain ⟨η, hη⟩ := (exists_simplexStar_eq_singleton_iff_isBoundaryFace (σ₁.face j₁)).mpr hbdy₁
      have h1 : σ₁ ∈ simplexStar (familyX (n + 1) (k + 1)) (σ₁.face j₁) :=
        mem_simplexStar_iff.mpr (σ₁.face_val_subset j₁)
      have h2 : σ₂ ∈ simplexStar (familyX (n + 1) (k + 1)) (σ₁.face j₁) := by
        rw [mem_simplexStar_iff, heq]; exact σ₂.face_val_subset j₂
      rw [hη, Set.mem_singleton_iff] at h1 h2
      have hσ_eq : σ₁ = σ₂ := h1.trans h2.symm
      subst hσ_eq
      have hj_eq : j₁ = j₂ := σ₁.face_injective heq
      subst hj_eq
      rfl
  have hB_new_ge : ((n + 1 : ℝ)) * (S_col.card : ℝ) ≤ B_new.card := by
    exact_mod_cast hScol_newFaces
  rw [hbdy_split, Nat.cast_add, hnorm_split, Nat.cast_add, mul_add]
  have hmain := add_le_add hB_old_ge hB_new_ge
  have hn_old : (n : ℝ) * (S_old.card : ℝ) ≤ (B_ψ.card : ℝ) := by
    rwa [← hBψ_eq]
  linarith

/-- **Lemma 2.14** (`arXiv:1209.5091`, lines 501–513): for all $m \ge 1$ and $k \ge 1$,
$h_m(X_k) \ge m - 1$. -/
theorem boundaryCheeger_familyX_ge {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (m - 1 : ℝ) ≤ boundaryCheeger (familyX m k) m := by
  cases m with
  | zero => omega
  | succ n =>
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    cases n with
    | zero =>
      simpa using boundaryCheeger_nonneg (familyX 1 k) 1
    | succ q =>
      have hn : 1 ≤ q + 1 := Nat.succ_pos q
      have hm1 : 1 ≤ q + 2 := by omega
      have hrec : ∀ k' : ℕ, 1 ≤ k' →
          ∀ ϕ : TauCeti.OrderedSimplicialChain (familyX (q + 2) k') (ZMod 2) (q + 2),
            ϕ ≠ 0 →
            ((q + 1 : ℕ) : ℝ) ≤
              (prevChainHammingNorm
                ((familyX (q + 2) k').orderedOutBoundary (ZMod 2) (q + 2) ϕ) : ℝ) /
                (chainHammingNorm ϕ : ℝ) := by
        intro k' hk'
        induction k' with
        | zero => omega
        | succ k' ih =>
          cases k' with
          | zero =>
            intro ϕ hϕ
            have hM1 := (isSimplicialBall_familyX (m := q + 2) (k := 1) hm1).1
            have _ : Finite (TauCeti.SetLike.Face (familyX (q + 2) 1)) := hM1.finite_face
            obtain ⟨σ₀⟩ := hM1.2.1
            have hϕ_eq : ϕ = Finsupp.single σ₀ 1 := by
              ext τ
              rw [familyX_one_cell_eq σ₀ τ]
              by_cases h0 : ϕ σ₀ = 0
              · exfalso; apply hϕ; ext η; rw [familyX_one_cell_eq σ₀ η]; exact h0
              · have h1 : ϕ σ₀ = 1 :=
                  (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) (ϕ σ₀) h0
                simp [h1]
            rw [hϕ_eq, chainHammingNorm_single_one]
            have hbdy_supp :
                (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) (q + 1)
                  (Finsupp.single σ₀ 1)).support =
                  Finset.univ.image σ₀.face := by
              ext r
              rw [Finsupp.mem_support_iff, Finset.mem_image, boundary_single_zmod2_apply]
              constructor
              · intro hne
                have hsub : r.1.1 ⊆ σ₀.1.1 := by by_contra hn; simp [hn] at hne
                obtain ⟨j, hj⟩ := (σ₀.exists_face_eq_iff_subset r).mpr hsub
                exact ⟨j, Finset.mem_univ j, hj⟩
              · rintro ⟨j, -, rfl⟩
                simp only [σ₀.face_val_subset j, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
            have hbdy_card : prevChainHammingNorm
                ((familyX (q + 2) 1).orderedOutBoundary (ZMod 2) (q + 2) (Finsupp.single σ₀ 1)) =
                q + 3 := by
              rw [prevChainHammingNorm_orderedOutBoundary_eq, chainHammingNorm_def,
                hbdy_supp, Finset.card_image_of_injective _ σ₀.face_injective, Finset.card_fin]
            rw [hbdy_card, Nat.cast_one, div_one]
            exact_mod_cast (by omega : q + 1 ≤ q + 3)
          | succ k'' =>
            intro ϕ hϕ
            have hk'' : 1 ≤ k'' + 1 := Nat.succ_pos k''
            have hbound := card_boundary_filter_old_collar_bound hn hk'' ϕ (ih hk'')
            have hpos : (0 : ℝ) < (chainHammingNorm ϕ : ℝ) :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt chainHammingNorm_eq_zero_iff.mp hϕ))
            exact (le_div_iff₀ hpos).mpr hbound
      refine le_boundaryCheeger_top (isSimplicialBall_familyX (m := q + 2) (k := k) hm1).1
        fun ϕ hϕ ↦ ?_
      exact_mod_cast hrec k hk ϕ hϕ

/-- **Proposition 2.10(1) spectral gap bound** (`arXiv:1209.5091`, line 514): for all $m \ge 2$ and
$k \ge 1$,
$$
  \frac{(m - 1)^2}{2(m + 1)} \le \lambda^{m - 1}(X_k).
$$
-/
theorem upSpectralGap_familyX_ge {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ((m - 1 : ℝ) ^ 2) / (2 * (m + 1 : ℝ)) ≤
      let _ := (isSimplicialBall_familyX (m := m) (k := k) (by omega)).1.finite_face
      upSpectralGap (familyX m k) (m - 1) := by
  have hm1 : 1 ≤ m := by omega
  have hball := isSimplicialBall_familyX (m := m) (k := k) hm1
  have hM := hball.1
  have _ : Finite (TauCeti.SetLike.Face (familyX m k)) := hM.finite_face
  have hnb := isNonBranching_familyX (m := m) (k := k) hm1
  have hdown_ge_cheeger : ((m - 1 : ℝ) ^ 2) / (2 * (m + 1 : ℝ)) ≤
      downSpectralGap (familyX m k) m := by
    have h1 := boundaryCheeger_familyX_ge hm1 hk
    have hnn : 0 ≤ (m - 1 : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    have hsq : (m - 1 : ℝ) ^ 2 ≤ (boundaryCheeger (familyX m k) m) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans h1)]; exact h1)
    exact (div_le_div_of_nonneg_right hsq (by positivity)).trans
      (boundaryCheeger_sq_div_le_downSpectralGap_top hM hm1 hnb)
  have hdown_ne : downSpectralGap (familyX m k) m ≠ 0 := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hpos : (0 : ℝ) < ((m - 1 : ℝ) ^ 2) / (2 * (m + 1 : ℝ)) := by positivity
    exact ne_of_gt (lt_of_lt_of_le hpos hdown_ge_cheeger)
  have hup_ne : upSpectralGap (familyX m k) (m - 1) ≠ 0 := by
    rw [ne_eq, upSpectralGap_pred_eq_zero_iff hm1 hM]
    have hsub : Subsingleton (SimplicialCohomology (familyX m k) ℝ (m - 1)) := by
      cases m with
      | zero => omega
      | succ n =>
        cases n with
        | zero => omega
        | succ q => exact hball.subsingleton_simplicialCohomology ℝ q
    exact not_nontrivial_iff_subsingleton.mpr hsub
  have heq : upSpectralGap (familyX m k) (m - 1) = downSpectralGap (familyX m k) m := by
    cases m with
    | zero => omega
    | succ n =>
      exact upSpectralGap_eq_downSpectralGap_succ hup_ne hdown_ne
  rw [heq]
  exact hdown_ge_cheeger

/-- **Proposition 2.10(1) asymptotic vanishing** (`arXiv:1209.5091`, lines 425–431, 514): for all
$m \ge 2$, $h^{m - 1}(X_k) \to 0$ as $k \to \infty$. -/
theorem tendsto_coboundaryCheeger_familyX {m : ℕ} (hm : 2 ≤ m) :
    Filter.Tendsto (fun k : ℕ ↦ coboundaryCheeger (familyX m (k + 1)) (m - 1))
      Filter.atTop (nhds 0) := by
  have hfn : (fun k : ℕ ↦ coboundaryCheeger (familyX m (k + 1)) (m - 1)) =
      fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    ext k
    exact coboundaryCheeger_familyX hm (Nat.succ_pos k)
  rw [hfn]
  simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat

end Lemma214AndProp210

end Papers.arxiv_1209_5091

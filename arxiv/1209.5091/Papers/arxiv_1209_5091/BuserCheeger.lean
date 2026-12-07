module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.BorderFacetCoarea

/-!
# Top-Dimensional Buser–Cheeger Inequalities and Orientable Corollaries

Theorem 2.7 and its orientable two-sided Cheeger corollaries from
`arXiv:1209.5091` (*A Cheeger-type inequality on simplicial complexes* by John Steenbergen,
Caroline Klivans, and Sayan Mukherjee):
1. the signed-indicator linear-programming relaxation and top-dimensional Buser inequality
   $\lambda_m(K) \le h_m(K)$ under orientational similarity,
2. the zero-division-free Cauchy–Schwarz sweep bound on `borderFacetExtension K m` and the
   top-dimensional Cheeger inequality $h_m(K)^2 / (2(m + 1)) \le \lambda_m(K)$ on non-branching
   simplicial $m$-complexes, and
3. the two-sided boundary Cheeger inequalities on non-branching orientable simplicial $m$-complexes
   and finite orientable weak $m$-pseudomanifolds.

## Main declarations

- **Top-dimensional Buser inequality** (`Papers.arxiv_1209_5091`):
  `exists_signedIndicator_hilbertChain_of_canSimilarlyOrient`,
  `downSpectralGap_top_le_quotient_of_canSimilarlyOrient`,
  `downSpectralGap_top_le_boundaryCheeger`,
  `downSpectralGap_top_le_boundaryCheeger_of_isOrientableMComplex`.
- **Top-dimensional Cheeger inequality** (`Papers.arxiv_1209_5091`):
  `sweepCheeger_sq_div_le_rayleigh`,
  `boundaryCheeger_sq_div_le_downSpectralGap_top`.
- **Two-sided Cheeger corollaries** (`Papers.arxiv_1209_5091`):
  `two_sided_cheeger_of_isOrientableMComplex`,
  `isSimplicialMComplex_of_isWeakPseudomanifold`,
  `two_sided_cheeger_of_isOrientablePseudomanifold`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 1.2 (lines 133–136) and Section 2.6 (line 332): two-sided top-dimensional boundary
    Cheeger inequality on orientable pseudomanifolds and orientable non-branching $m$-complexes.
  - Section 2.6, Theorem 2.7 (lines 317–333 and 356–419): top-dimensional
    Buser inequality (Part 1), Cauchy–Schwarz sweep estimate on $X'$, and top-dimensional Cheeger
    inequality (Part 2).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Signed-indicator LP relaxation and Theorem 2.7 Part (1) (Buser inequality) -/

section BuserInequality

private theorem lp_two_norm_sq_eq_sum {α : Type u} [Fintype α]
    (x : lp (fun _ : α ↦ ℝ) 2) :
    ‖x‖ ^ 2 = ∑ c : α, (x c) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [sq]

private theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  revert a
  decide

private theorem signed_boundaryCell_int_eq_or {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} {σ : K.RealizationCell (n + 1)} {s : ℤ}
    (hs : s = 1 ∨ s = -1) {ρ : K.RealizationCell n} (hρσ : ρ.1.1 ⊆ σ.1.1) :
    s * K.outBoundary ℤ (n + 1) (Finsupp.single σ 1) ρ = 1 ∨
      s * K.outBoundary ℤ (n + 1) (Finsupp.single σ 1) ρ = -1 := by
  rw [K.outBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single_one]
  obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset ρ).mpr hρσ
  rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  rcases hs with rfl | rfl <;> rcases neg_one_pow_eq_or ℤ (j : ℕ) with h | h <;> simp [h]

private theorem boundary_real_apply_eq_int_cast {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} (S : Finset (K.RealizationCell (n + 1)))
    (ε : K.RealizationCell (n + 1) → ℤ) (ρ : K.RealizationCell n) :
    TauCeti.OrderedSimplicialChain.boundary ℝ n
        (∑ σ ∈ S, (ε σ : ℝ) • Finsupp.single σ (1 : ℝ)) ρ =
      ((∑ σ ∈ S.filter (fun σ ↦ ρ.1.1 ⊆ σ.1.1),
        ε σ * K.outBoundary ℤ (n + 1) (Finsupp.single σ 1) ρ : ℤ) : ℝ) := by
  classical
  rw [map_sum, Finsupp.finsetSum_apply, Int.cast_sum]
  rw [← Finset.sum_filter_add_sum_filter_not S (fun σ ↦ ρ.1.1 ⊆ σ.1.1)]
  have hzero : ∑ σ ∈ S.filter (fun σ ↦ ¬ ρ.1.1 ⊆ σ.1.1),
      TauCeti.OrderedSimplicialChain.boundary ℝ n ((ε σ : ℝ) • Finsupp.single σ 1) ρ = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hnsub : ¬ ρ.1.1 ⊆ σ.1.1 := (Finset.mem_filter.mp hσ).2
    rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ σ ρ hnsub,
      smul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hsub : ρ.1.1 ⊆ σ.1.1 := (Finset.mem_filter.mp hσ).2
  obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset ρ).mpr hsub
  rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
    K.outBoundary_succ, TauCeti.OrderedSimplicialChain.boundary_single_one,
    TauCeti.OrderedSimplicialChain.boundaryCell_apply_face,
    TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  push_cast
  ring

private theorem boundary_zmod2_apply_eq_card_cast {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ}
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
        zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hτ)]
    · rw [Finset.sum_eq_zero fun η hη ↦
        Finsupp.single_eq_of_ne (fun heq : τ = η ↦ hτ (heq ▸ hη))]
      exact (Finsupp.notMem_support_iff.mp hτ).symm
  conv_lhs => rw [← hϕ_sum]
  rw [map_sum, Finsupp.finsetSum_apply,
    ← Finset.sum_filter_add_sum_filter_not ϕ.support (fun σ ↦ ρ.1.1 ⊆ σ.1.1)]
  have hzero : ∑ σ ∈ ϕ.support.filter (fun σ ↦ ¬ ρ.1.1 ⊆ σ.1.1),
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n (Finsupp.single σ 1) ρ = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have hnsub : ¬ ρ.1.1 ⊆ σ.1.1 := (Finset.mem_filter.mp hσ).2
    rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset (ZMod 2) σ ρ hnsub]
  have hone : ∀ σ ∈ ϕ.support.filter (fun σ ↦ ρ.1.1 ⊆ σ.1.1),
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n (Finsupp.single σ 1) ρ = 1 := by
    intro σ hσ
    obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset ρ).mpr (Finset.mem_filter.mp hσ).2
    rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
    have hneg : (-1 : ZMod 2) = 1 := by decide
    simp [hneg]
  rw [hzero, add_zero, Finset.sum_congr rfl hone, Finset.sum_const, nsmul_one]

variable {ι : Type u} [LinearOrder ι]

/-- Signed-indicator LP lift: if $1 \le m$ and the support of a nonzero chain
$\phi \in C_m(K; \mathbb{Z}_2)$ can be similarly oriented, there exists a nonzero Hilbert $m$-chain
$g \in \mathcal{H}_m(K)$ whose squared $\ell^2$ norm and outgoing boundary norm equal the Hamming
norms of $\phi$ and $\partial_m^{\mathrm{out}} \phi$. -/
theorem exists_signedIndicator_hilbertChain_of_canSimilarlyOrient
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hm : 1 ≤ m)
    {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) m} (hϕ : ϕ ≠ 0)
    (horient : CanSimilarlyOrient K (ϕ.support : Set (K.RealizationCell m))) :
    ∃ g : K.HilbertChain m,
      g ≠ 0 ∧
        ‖g‖ ^ 2 = (chainHammingNorm ϕ : ℝ) ∧
        ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m g‖ ^ 2 =
          (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) m ϕ) : ℝ) := by
  classical
  cases m with
  | zero => omega
  | succ n =>
    let _ := Fintype.ofFinite (K.RealizationCell (n + 1))
    let _ := Fintype.ofFinite (K.RealizationCell n)
    obtain ⟨ε, hε, hsim⟩ := horient
    let z : TauCeti.OrderedSimplicialChain K ℝ (n + 1) :=
      ∑ σ ∈ ϕ.support, (ε σ : ℝ) • Finsupp.single σ 1
    let g : K.HilbertChain (n + 1) := (hilbertToChainEquiv K (n + 1)).symm z
    have hg_apply : ∀ σ : K.RealizationCell (n + 1),
        g σ = if σ ∈ ϕ.support then (ε σ : ℝ) else 0 := by
      intro σ
      rw [hilbertToChainEquiv_symm_apply]
      dsimp only [z]
      rw [Finsupp.finsetSum_apply]
      by_cases hσ : σ ∈ ϕ.support
      · rw [Finset.sum_eq_single σ
          (fun τ _ hne ↦ by simp [Finsupp.single_eq_of_ne hne.symm])
          (fun h ↦ (h hσ).elim)]
        simp [hσ]
      · rw [Finset.sum_eq_zero fun τ hτ ↦ by
          have hne : τ ≠ σ := fun heq ↦ hσ (heq ▸ hτ)
          simp [Finsupp.single_eq_of_ne hne.symm]]
        simp [hσ]
    have hg_ne : g ≠ 0 := by
      obtain ⟨σ₀, hσ₀⟩ := Finsupp.support_nonempty_iff.mpr hϕ
      intro hg0
      have hval : g σ₀ = 0 := by rw [hg0]; rfl
      rw [hg_apply σ₀] at hval
      rcases hε σ₀ hσ₀ with h1 | hm1
      · simp [hσ₀, h1] at hval
      · simp [hσ₀, hm1] at hval
    have hg_norm : ‖g‖ ^ 2 = (chainHammingNorm ϕ : ℝ) := by
      rw [lp_two_norm_sq_eq_sum]
      have hsq : ∀ σ : K.RealizationCell (n + 1),
          (g σ) ^ 2 = if σ ∈ ϕ.support then (1 : ℝ) else 0 := by
        intro σ
        rw [hg_apply]
        by_cases hσ : σ ∈ ϕ.support
        · rcases hε σ hσ with h1 | hm1
          · simp [hσ, h1]
          · simp [hσ, hm1]
        · simp [hσ]
      simp_rw [hsq]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, chainHammingNorm_def]
    have hbdy_norm :
        ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight (n + 1) g‖ ^ 2 =
          (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) (n + 1) ϕ) : ℝ) := by
      change ‖K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n g‖ ^ 2 =
        (chainHammingNorm (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ) : ℝ)
      dsimp only [g]
      rw [weightedBoundary_hilbertToChainEquiv_symm, lp_two_norm_sq_eq_sum]
      have hterm : ∀ ρ : K.RealizationCell n,
          ((hilbertToChainEquiv K n).symm (TauCeti.OrderedSimplicialChain.boundary ℝ n z) ρ) ^ 2 =
            if ρ ∈ (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support then
              (1 : ℝ) else 0 := by
        intro ρ
        let I := ϕ.support.filter (fun σ ↦ ρ.1.1 ⊆ σ.1.1)
        have hmem_iff :
            ρ ∈ (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) n ϕ).support ↔
              ((I.card : ZMod 2) ≠ 0) := by
          rw [Finsupp.mem_support_iff, boundary_zmod2_apply_eq_card_cast]
        rw [hilbertToChainEquiv_symm_apply, boundary_real_apply_eq_int_cast]
        simp only [hmem_iff]
        have hI_le : I.card ≤ 2 := by
          have henc := encard_incident_le_two_of_pairwise_similarlyOriented hε hsim hm ρ
          have hset : {σ ∈ (ϕ.support : Set (K.RealizationCell (n + 1))) | ρ.1.1 ⊆ σ.1.1} =
              (I : Set (K.RealizationCell (n + 1))) := by
            ext σ
            simp [I]
          rw [hset, Set.encard_coe_eq_coe_finsetCard] at henc
          exact Nat.cast_le.mp henc
        interval_cases hcard : I.card
        · have hI0 : I = ∅ := Finset.card_eq_zero.mp hcard
          change (((∑ σ ∈ I, ε σ * K.outBoundary ℤ (n + 1) (Finsupp.single σ 1) ρ : ℤ) : ℝ)) ^ 2 =
            if ((0 : ℕ) : ZMod 2) ≠ 0 then 1 else 0
          simp [hI0]
        · obtain ⟨σ, hI1⟩ := Finset.card_eq_one.mp hcard
          have hσ_mem : σ ∈ I := hI1 ▸ Finset.mem_singleton_self σ
          obtain ⟨hσϕ, hρσ⟩ := Finset.mem_filter.mp hσ_mem
          change (((∑ τ ∈ I, ε τ * K.outBoundary ℤ (n + 1) (Finsupp.single τ 1) ρ : ℤ) : ℝ)) ^ 2 =
            if ((1 : ℕ) : ZMod 2) ≠ 0 then 1 else 0
          rw [hI1, Finset.sum_singleton]
          rcases signed_boundaryCell_int_eq_or (hε σ hσϕ) hρσ with h1 | hm1
          · rw [h1]; simp
          · rw [hm1]; simp
        · obtain ⟨σ, τ, hne, hI2⟩ := Finset.card_eq_two.mp hcard
          have hσ_mem : σ ∈ I := hI2 ▸ Finset.mem_insert_self σ {τ}
          have hτ_mem : τ ∈ I := hI2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self τ)
          obtain ⟨hσϕ, hρσ⟩ := Finset.mem_filter.mp hσ_mem
          obtain ⟨hτϕ, hρτ⟩ := Finset.mem_filter.mp hτ_mem
          have hadj : LowerAdjacent K σ τ :=
            ⟨hne, ρ.1.1, ρ.1.2, ρ.2, hρσ, hρτ⟩
          have hopp := (hsim σ hσϕ τ hτϕ hadj).2 ρ hρσ hρτ
          change (((∑ η ∈ I, ε η * K.outBoundary ℤ (n + 1) (Finsupp.single η 1) ρ : ℤ) : ℝ)) ^ 2 =
            if ((2 : ℕ) : ZMod 2) ≠ 0 then 1 else 0
          rw [hI2, Finset.sum_pair hne, hopp, neg_add_cancel]
          have h2eq : (2 : ZMod 2) = 0 := by decide
          rw [Nat.cast_ofNat, h2eq]
          simp
      simp_rw [hterm]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, chainHammingNorm_def]
    exact ⟨g, hg_ne, hg_norm, hbdy_norm⟩

/-- Top-dimensional Rayleigh bound from orientational similarity: if $K$ is a simplicial $m$-complex
($1 \le m$) and a nonzero chain $\phi \in C_m(K; \mathbb{Z}_2)$ has similarly orientable support,
then $\lambda_m(K) \le \lVert\partial_m^{\mathrm{out}} \phi\rVert / \lVert\phi\rVert$. -/
theorem downSpectralGap_top_le_quotient_of_canSimilarlyOrient
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m)
    {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) m} (hϕ : ϕ ≠ 0)
    (horient : CanSimilarlyOrient K (ϕ.support : Set (K.RealizationCell m))) :
    downSpectralGap K m ≤
      (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) m ϕ) : ℝ) /
        (chainHammingNorm ϕ : ℝ) := by
  obtain ⟨g, hg_ne, hg_norm, hbdy_norm⟩ :=
    exists_signedIndicator_hilbertChain_of_canSimilarlyOrient hm hϕ horient
  calc
    downSpectralGap K m ≤
        ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m g‖ ^ 2 /
          ‖g‖ ^ 2 :=
      downSpectralGap_top_le_rayleigh hK hg_ne
    _ = (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) m ϕ) : ℝ) /
          (chainHammingNorm ϕ : ℝ) := by
      rw [hbdy_norm, hg_norm]

/-- **Theorem 2.7(1)** (label: `Buser_Cheeger`, `Comb_Boundary_Cheeger_Inequality.tex`,
lines 317–327, top-dimensional Buser inequality): on a simplicial $m$-complex $K$ ($1 \le m$), if
$\phi \in C_m(K; \mathbb{Z}_2)$ attains $h_m(K)$ and all $m$-simplices in the support of $\phi$ can
be similarly oriented, then $\lambda_m(K) \le h_m(K)$. -/
theorem downSpectralGap_top_le_boundaryCheeger
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m)
    {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) m}
    (hatt : AttainsBoundaryCheeger K m ϕ)
    (horient : CanSimilarlyOrient K (ϕ.support : Set (K.RealizationCell m))) :
    downSpectralGap K m ≤ boundaryCheeger K m := by
  obtain ⟨hnot, -, hval⟩ := hatt
  have hϕ : ϕ ≠ 0 := fun h0 ↦ hnot (h0 ▸ Submodule.zero_mem _)
  rw [hval]
  exact downSpectralGap_top_le_quotient_of_canSimilarlyOrient hK hm hϕ horient

/-- Unconditional top-dimensional Buser inequality on any orientable simplicial $m$-complex
($1 \le m$): $\lambda_m(K) \le h_m(K)$. -/
theorem downSpectralGap_top_le_boundaryCheeger_of_isOrientableMComplex
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m) (horient : IsOrientableMComplex K m) :
    downSpectralGap K m ≤ boundaryCheeger K m := by
  obtain ⟨ϕ, hatt⟩ := exists_attainsBoundaryCheeger_top hK
  exact downSpectralGap_top_le_boundaryCheeger hK hm hatt (horient.canSimilarlyOrient _)

end BuserInequality

/-! ### 2. Zero-division-free Cauchy–Schwarz sweep bound and Theorem 2.7 Part (2) -/

section CheegerInequality

private def edgeSum {α : Type*} (g : α → ℝ) : Sym2 α → ℝ :=
  Sym2.lift ⟨fun u v ↦ g u + g v, fun u v ↦ add_comm (g u) (g v)⟩

private theorem edgeSum_mk {α : Type*} (g : α → ℝ) (u v : α) :
    edgeSum g s(u, v) = g u + g v :=
  rfl

private theorem abs_abs_sub_abs_le_abs_signed_add (a b s₁ s₂ : ℝ)
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    |(|a| - |b|)| ≤ |a * s₁ + b * s₂| := by
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · rw [mul_one, mul_one, ← sub_neg_eq_add]
    simpa only [abs_neg] using abs_abs_sub_abs_le_abs_sub a (-b)
  · rw [mul_one, mul_neg_one, ← sub_eq_add_neg]
    exact abs_abs_sub_abs_le_abs_sub a b
  · rw [mul_neg_one, mul_one, neg_add_eq_sub, abs_sub_comm]
    exact abs_abs_sub_abs_le_abs_sub b a
  · rw [mul_neg_one, mul_neg_one, ← neg_add, abs_neg, ← sub_neg_eq_add]
    simpa only [abs_neg] using abs_abs_sub_abs_le_abs_sub a (-b)

private theorem weightedBoundary_apply_eq_filter_sum {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {n : ℕ}
    [Fintype (K.RealizationCell (n + 1))] (f : K.HilbertChain (n + 1)) (r : K.RealizationCell n) :
    K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n f r =
      ∑ σ ∈ (Finset.univ : Finset (K.RealizationCell (n + 1))).filter (fun σ ↦ r.1.1 ⊆ σ.1.1),
        f σ * TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ 1) r := by
  classical
  have hz : hilbertToChainEquiv K (n + 1) f =
      ∑ σ : K.RealizationCell (n + 1), f σ • Finsupp.single σ (1 : ℝ) := by
    ext σ
    rw [hilbertToChainEquiv_apply, Finsupp.finsetSum_apply,
      Finset.sum_eq_single σ
        (fun τ _ hne ↦ by simp [Finsupp.single_eq_of_ne hne.symm])
        (fun h ↦ (h (Finset.mem_univ σ)).elim)]
    simp
  rw [← hilbertToChainEquiv_apply K n, hilbertToChainEquiv_weightedBoundary, hz,
    map_sum, Finsupp.finsetSum_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ ↦ r.1.1 ⊆ σ.1.1)]
  have hzero : ∑ σ ∈ Finset.univ.filter (fun σ : K.RealizationCell (n + 1) ↦ ¬ r.1.1 ⊆ σ.1.1),
      TauCeti.OrderedSimplicialChain.boundary ℝ n (f σ • Finsupp.single σ 1) r = 0 := by
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    rw [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply,
      TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ σ r
        (Finset.mem_filter.mp hσ).2, smul_zero]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem boundary_single_real_eq_or {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} {σ : K.RealizationCell (n + 1)}
    {r : K.RealizationCell n} (hrσ : r.1.1 ⊆ σ.1.1) :
    TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ 1) r = 1 ∨
      TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single σ 1) r = -1 := by
  obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset r).mpr hrσ
  rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
    TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  exact neg_one_pow_eq_or ℝ (j : ℕ)

private theorem card_subfaces_eq_succ {ι : Type u} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} {n : ℕ} [Fintype (K.RealizationCell n)]
    (σ : K.RealizationCell (n + 1)) :
    ((Finset.univ : Finset (K.RealizationCell n)).filter (fun r ↦ r.1.1 ⊆ σ.1.1)).card =
      n + 2 := by
  let F := (Finset.univ : Finset (K.RealizationCell n)).filter (fun r ↦ r.1.1 ⊆ σ.1.1)
  have hbij : F.card = (Finset.powersetCard (n + 1) σ.1.1).card := by
    refine Finset.card_bij (fun r _ ↦ r.1.1)
      (fun r hr ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hr).2, r.2⟩)
      (fun _ _ _ _ h ↦ RealizationCell.ext h)
      (fun t ht ↦ ?_)
    obtain ⟨htσ, htc⟩ := Finset.mem_powersetCard.mp ht
    have htne : t.Nonempty := Finset.card_pos.mp (by omega)
    have htK : t ∈ K := (K.isRelLowerSet_faces σ.1.2).2 htσ htne
    exact ⟨⟨⟨t, htK⟩, htc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htσ⟩, rfl⟩
  change F.card = n + 2
  rw [hbij, Finset.card_powersetCard, σ.2, Nat.choose_succ_self_right]

variable {ι : Type u} [LinearOrder ι]

/-- Zero-division-free Cauchy–Schwarz sweep bound (lines 389–419): for any nonzero Hilbert
$m$-chain $f$ on a non-branching simplicial $m$-complex $K$ ($1 \le m$),
$h[f]^2 / (2(m + 1)) \le \lVert \partial_m^{\mathrm{out}} f \rVert_2^2 / \lVert f \rVert_2^2$. -/
theorem sweepCheeger_sq_div_le_rayleigh
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m) (hnb : IsNonBranching K m)
    {f : K.HilbertChain m} (hf : f ≠ 0) :
    (sweepCheeger K hm f) ^ 2 / (2 * (m + 1 : ℝ)) ≤
      ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m f‖ ^ 2 /
        ‖f‖ ^ 2 := by
  classical
  cases m with
  | zero => omega
  | succ n =>
    let _ := Fintype.ofFinite (K.RealizationCell (n + 1))
    let _ := Fintype.ofFinite (K.RealizationCell n)
    have _ : Finite (TauCeti.SetLike.Face (borderFacetExtension K (n + 1))) :=
      (isSimplicialMComplex_borderFacetExtension hK hm).finite_face
    let _ := Fintype.ofFinite (LowerAdjEdge (borderFacetExtension K (n + 1)) (n + 1))
    let _ := Fintype.ofFinite (ActivePrevCell K (n + 1))
    let g := borderExtendAbs K hm f
    let df := K.weightedBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight n f
    let eqv := activeRidgeEdgeEquiv hK hm hnb
    have hpt : ∀ ρ : ActivePrevCell K (n + 1),
        edgeSqDiff g (eqv ρ).1 ≤ |df ρ.1| * edgeSum g (eqv ρ).1 ∧
          (edgeSum g (eqv ρ).1) ^ 2 ≤
            ∑ σ ∈ (Finset.univ : Finset (K.RealizationCell (n + 1))).filter
              (fun σ ↦ ρ.1.1.1 ⊆ σ.1.1), 2 * (f σ) ^ 2 := by
      intro ρ
      let I := (Finset.univ : Finset (K.RealizationCell (n + 1))).filter
        (fun σ ↦ ρ.1.1.1 ⊆ σ.1.1)
      have hI_set : {σ : K.RealizationCell (n + 1) | ρ.1.1.1 ⊆ σ.1.1} = (I : Set _) := by
        ext σ; simp [I]
      have hridge : K.toPreAbstractSimplicialComplex.IsRidge (n + 1) ρ.1.1.1 :=
        PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨ρ.1.1.2, ρ.1.2⟩
      have hI_le : I.card ≤ 2 := by
        have heq := cofaceCount_eq_ncard_incidentFacets K hm ρ.1
        rw [cofaceCount_def] at heq
        change {σ : K.RealizationCell (n + 1) | ρ.1.1.1 ⊆ σ.1.1}.ncard = _ at heq
        rw [hI_set, Set.ncard_coe_finset] at heq
        have henc := hnb hridge
        rw [← Set.Finite.cast_ncard_eq
          (PreAbstractSimplicialComplex.finite_incidentFacets_of_finite_faces
            hK.1 (n + 1) ρ.1.1.1), ← heq] at henc
        exact Nat.cast_le.mp henc
      obtain ⟨σ₀, hσ₀⟩ := ρ.2
      have hI_pos : 1 ≤ I.card :=
        Finset.card_pos.mpr ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀⟩⟩
      interval_cases hcard : I.card
      · obtain ⟨σ, hI1⟩ := Finset.card_eq_one.mp hcard
        have hσI : σ ∈ I := hI1 ▸ Finset.mem_singleton_self σ
        have hρσ : ρ.1.1.1 ⊆ σ.1.1 := (Finset.mem_filter.mp hσI).2
        have hb : IsBoundaryFace K (n + 1) ρ.1.1.1 := by
          rw [isBoundaryFace_iff, K.isBoundaryRidge_iff,
            PreAbstractSimplicialComplex.isBoundaryRidge_iff_ncard_of_finite hK.1]
          have heq := cofaceCount_eq_ncard_incidentFacets K hm ρ.1
          rw [cofaceCount_def] at heq
          change {τ : K.RealizationCell (n + 1) | ρ.1.1.1 ⊆ τ.1.1}.ncard = _ at heq
          rw [hI_set, Set.ncard_coe_finset, hcard] at heq
          exact ⟨hridge, heq.symm⟩
        let b : BorderVertex K (n + 1) := ⟨ρ.1, hb⟩
        have hedge_eq : (eqv ρ).1 =
            s(borderFacetCellEquiv K hm (Sum.inl σ), borderFacetCellEquiv K hm (Sum.inr b)) := by
          apply Sym2.ext
          intro w
          rw [mem_activeRidgeEdgeEquiv_iff hK hm hnb ρ w, Sym2.mem_iff]
          rcases hw : (borderFacetCellEquiv K hm).symm w with τ | b'
          · have hw' : w = borderFacetCellEquiv K hm (Sum.inl τ) := by
              rw [← hw, Equiv.apply_symm_apply]
            rw [hw', inlPrevCell_subset_borderFacetCellEquiv_iff hm ρ.1 (Sum.inl τ)]
            dsimp only
            refine ⟨fun hsub ↦ Or.inl (congrArg _ ?_), fun h ↦ ?_⟩
            · have hτI : τ ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
              rw [hI1, Finset.mem_singleton] at hτI
              exact congrArg Sum.inl hτI
            · rcases h with h | h
              · have hτ : τ = σ := Sum.inl.inj ((borderFacetCellEquiv K hm).injective h)
                exact hτ ▸ hρσ
              · cases (borderFacetCellEquiv K hm).injective h
          · have hw' : w = borderFacetCellEquiv K hm (Sum.inr b') := by
              rw [← hw, Equiv.apply_symm_apply]
            rw [hw', inlPrevCell_subset_borderFacetCellEquiv_iff hm ρ.1 (Sum.inr b')]
            dsimp only
            refine ⟨fun hsub ↦ Or.inr (congrArg _ (congrArg Sum.inr (Subtype.ext hsub))),
              fun h ↦ ?_⟩
            rcases h with h | h
            · cases (borderFacetCellEquiv K hm).injective h
            · exact congrArg Subtype.val (Sum.inr.inj ((borderFacetCellEquiv K hm).injective h))
        have hdf_abs : |df ρ.1| = |f σ| := by
          dsimp only [df]
          rw [weightedBoundary_apply_eq_filter_sum]
          change |∑ τ ∈ I, f τ *
            TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single τ 1) ρ.1| = |f σ|
          rw [hI1, Finset.sum_singleton, abs_mul]
          rcases boundary_single_real_eq_or (n := n) (r := ρ.1) hρσ with h1 | hm1
          · rw [h1]; simp
          · rw [hm1]; simp
        rw [hedge_eq, edgeSqDiff_mk, edgeSum_mk]
        dsimp only [g]
        rw [borderExtendAbs_inl, borderExtendAbs_inr, hdf_abs]
        change |(|f σ| ^ 2 - 0 ^ 2)| ≤ |f σ| * (|f σ| + 0) ∧
          (|f σ| + 0) ^ 2 ≤ ∑ τ ∈ I, 2 * (f τ) ^ 2
        rw [hI1, Finset.sum_singleton]
        constructor
        · rw [zero_pow (by decide), sub_zero, add_zero, abs_of_nonneg (sq_nonneg _), sq]
        · rw [add_zero, sq_abs]
          linarith [sq_nonneg (f σ)]
      · obtain ⟨σ, τ, hne, hI2⟩ := Finset.card_eq_two.mp hcard
        have hσI : σ ∈ I := hI2 ▸ Finset.mem_insert_self σ {τ}
        have hτI : τ ∈ I := hI2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self τ)
        have hρσ : ρ.1.1.1 ⊆ σ.1.1 := (Finset.mem_filter.mp hσI).2
        have hρτ : ρ.1.1.1 ⊆ τ.1.1 := (Finset.mem_filter.mp hτI).2
        have hnbdy : ¬ IsBoundaryFace K (n + 1) ρ.1.1.1 := by
          intro hb
          rw [isBoundaryFace_iff, K.isBoundaryRidge_iff,
            PreAbstractSimplicialComplex.isBoundaryRidge_iff_ncard_of_finite hK.1] at hb
          have heq := cofaceCount_eq_ncard_incidentFacets K hm ρ.1
          rw [cofaceCount_def] at heq
          change {η : K.RealizationCell (n + 1) | ρ.1.1.1 ⊆ η.1.1}.ncard = _ at heq
          rw [hI_set, Set.ncard_coe_finset, hcard, hb.2] at heq
          omega
        have hedge_eq : (eqv ρ).1 =
            s(borderFacetCellEquiv K hm (Sum.inl σ), borderFacetCellEquiv K hm (Sum.inl τ)) := by
          apply Sym2.ext
          intro w
          rw [mem_activeRidgeEdgeEquiv_iff hK hm hnb ρ w, Sym2.mem_iff]
          rcases hw : (borderFacetCellEquiv K hm).symm w with η | b'
          · have hw' : w = borderFacetCellEquiv K hm (Sum.inl η) := by
              rw [← hw, Equiv.apply_symm_apply]
            rw [hw', inlPrevCell_subset_borderFacetCellEquiv_iff hm ρ.1 (Sum.inl η)]
            dsimp only
            constructor
            · intro hsub
              have hηI : η ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
              rw [hI2, Finset.mem_insert, Finset.mem_singleton] at hηI
              exact hηI.imp (fun h ↦ by rw [h]) (fun h ↦ by rw [h])
            · rintro (h | h)
              · exact (Sum.inl.inj ((borderFacetCellEquiv K hm).injective h)) ▸ hρσ
              · exact (Sum.inl.inj ((borderFacetCellEquiv K hm).injective h)) ▸ hρτ
          · have hw' : w = borderFacetCellEquiv K hm (Sum.inr b') := by
              rw [← hw, Equiv.apply_symm_apply]
            rw [hw', inlPrevCell_subset_borderFacetCellEquiv_iff hm ρ.1 (Sum.inr b')]
            dsimp only
            refine ⟨fun hsub ↦ (hnbdy (hsub ▸ b'.2)).elim, fun h ↦ ?_⟩
            rcases h with h | h <;> cases (borderFacetCellEquiv K hm).injective h
        have hdf_ge : |(|f σ| - |f τ|)| ≤ |df ρ.1| := by
          dsimp only [df]
          rw [weightedBoundary_apply_eq_filter_sum]
          change |(|f σ| - |f τ|)| ≤ |∑ η ∈ I, f η *
            TauCeti.OrderedSimplicialChain.boundary ℝ n (Finsupp.single η 1) ρ.1|
          rw [hI2, Finset.sum_pair hne]
          exact abs_abs_sub_abs_le_abs_signed_add (f σ) (f τ) _ _
            (boundary_single_real_eq_or (n := n) (r := ρ.1) hρσ)
            (boundary_single_real_eq_or (n := n) (r := ρ.1) hρτ)
        rw [hedge_eq, edgeSqDiff_mk, edgeSum_mk]
        dsimp only [g]
        rw [borderExtendAbs_inl, borderExtendAbs_inl]
        change |(|f σ| ^ 2 - |f τ| ^ 2)| ≤ |df ρ.1| * (|f σ| + |f τ|) ∧
          (|f σ| + |f τ|) ^ 2 ≤ ∑ η ∈ I, 2 * (f η) ^ 2
        rw [hI2, Finset.sum_pair hne]
        constructor
        · have hfac : |(|f σ| ^ 2 - |f τ| ^ 2)| = |(|f σ| - |f τ|)| * (|f σ| + |f τ|) := by
            have hring : |f σ| ^ 2 - |f τ| ^ 2 = (|f σ| - |f τ|) * (|f σ| + |f τ|) := by ring
            rw [hring, abs_mul,
              abs_of_nonneg (a := |f σ| + |f τ|) (add_nonneg (abs_nonneg _) (abs_nonneg _))]
          rw [hfac]
          exact mul_le_mul_of_nonneg_right hdf_ge (add_nonneg (abs_nonneg _) (abs_nonneg _))
        · nlinarith [sq_abs (f σ), sq_abs (f τ), sq_nonneg (|f σ| - |f τ|)]
    have hcoarea_ge : sweepCheeger K hm f * ‖f‖ ^ 2 ≤
        ∑ e : LowerAdjEdge (borderFacetExtension K (n + 1)) (n + 1), edgeSqDiff g e.1 := by
      have hcoarea := coarea_borderFacetExtension hK hm f
      rw [finsum_eq_sum_of_fintype] at hcoarea
      rw [hcoarea, ← sum_sortedExtVal_diff_mul_sub (K := K) f, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hmono_i : sortedExtVal K f i.castSucc ≤ sortedExtVal K f i.succ :=
        monotone_sortedExtVal K f (Fin.castSucc_le_succ i)
      have hnn0 : 0 ≤ sortedExtVal K f i.castSucc := by
        have h0 := monotone_sortedExtVal K f (Fin.zero_le i.castSucc)
        simpa using h0
      have hdiff_nn : 0 ≤ sortedExtVal K f i.succ ^ 2 - sortedExtVal K f i.castSucc ^ 2 :=
        sub_nonneg.mpr (sq_le_sq.mpr (by
          rw [abs_of_nonneg hnn0, abs_of_nonneg (hnn0.trans hmono_i)]
          exact hmono_i))
      have hden_pos : (0 : ℝ) < ((Nat.card (K.RealizationCell (n + 1)) - (i : ℕ) : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt i.2
      have hcut_ge : sweepCheeger K hm f *
          ((Nat.card (K.RealizationCell (n + 1)) - (i : ℕ) : ℕ) : ℝ) ≤
          ((levelCut K hm f i).ncard : ℝ) :=
        (le_div_iff₀ hden_pos).mp (sweepCheeger_le_cut_div K hm f i)
      have hassoc : sweepCheeger K hm f *
          ((sortedExtVal K f i.succ ^ 2 - sortedExtVal K f i.castSucc ^ 2) *
            ((Nat.card (K.RealizationCell (n + 1)) - (i : ℕ) : ℕ) : ℝ)) =
          (sortedExtVal K f i.succ ^ 2 - sortedExtVal K f i.castSucc ^ 2) *
            (sweepCheeger K hm f *
              ((Nat.card (K.RealizationCell (n + 1)) - (i : ℕ) : ℕ) : ℝ)) := by ring
      rw [hassoc]
      exact mul_le_mul_of_nonneg_left hcut_ge hdiff_nn
    let emb : ActivePrevCell K (n + 1) ↪ K.RealizationCell n := ⟨fun ρ ↦ ρ.1, Subtype.val_injective⟩
    have hsum_df : (∑ ρ : ActivePrevCell K (n + 1), |df ρ.1| ^ 2) ≤ ‖df‖ ^ 2 := by
      rw [lp_two_norm_sq_eq_sum]
      have hsq : (∑ ρ : ActivePrevCell K (n + 1), |df ρ.1| ^ 2) =
          ∑ r ∈ (Finset.univ : Finset (ActivePrevCell K (n + 1))).map emb, (df r) ^ 2 := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun ρ _ ↦ sq_abs (df ρ.1)
      rw [hsq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
    have hsum_edge : (∑ ρ : ActivePrevCell K (n + 1), (edgeSum g (eqv ρ).1) ^ 2) ≤
        2 * ((n + 1 : ℝ) + 1) * ‖f‖ ^ 2 := by
      have hstep1 : (∑ ρ : ActivePrevCell K (n + 1), (edgeSum g (eqv ρ).1) ^ 2) ≤
          ∑ r : K.RealizationCell n,
            ∑ σ ∈ (Finset.univ : Finset (K.RealizationCell (n + 1))).filter
              (fun σ ↦ r.1.1 ⊆ σ.1.1), 2 * (f σ) ^ 2 := by
        calc
          (∑ ρ : ActivePrevCell K (n + 1), (edgeSum g (eqv ρ).1) ^ 2) ≤
              ∑ ρ : ActivePrevCell K (n + 1),
                ∑ σ ∈ (Finset.univ : Finset (K.RealizationCell (n + 1))).filter
                  (fun σ ↦ ρ.1.1.1 ⊆ σ.1.1), 2 * (f σ) ^ 2 :=
            Finset.sum_le_sum fun ρ _ ↦ (hpt ρ).2
          _ = ∑ r ∈ (Finset.univ : Finset (ActivePrevCell K (n + 1))).map emb,
                ∑ σ ∈ (Finset.univ : Finset (K.RealizationCell (n + 1))).filter
                  (fun σ ↦ r.1.1 ⊆ σ.1.1), 2 * (f σ) ^ 2 := by
            rw [Finset.sum_map]; rfl
          _ ≤ ∑ r : K.RealizationCell n,
                ∑ σ ∈ (Finset.univ : Finset (K.RealizationCell (n + 1))).filter
                  (fun σ ↦ r.1.1 ⊆ σ.1.1), 2 * (f σ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
      have hstep2 : (∑ r : K.RealizationCell n,
            ∑ σ ∈ (Finset.univ : Finset (K.RealizationCell (n + 1))).filter
              (fun σ ↦ r.1.1 ⊆ σ.1.1), 2 * (f σ) ^ 2) =
          2 * ((n + 1 : ℝ) + 1) * ‖f‖ ^ 2 := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        have hinner : ∀ σ : K.RealizationCell (n + 1),
            (∑ r : K.RealizationCell n, if r.1.1 ⊆ σ.1.1 then 2 * (f σ) ^ 2 else 0) =
              2 * ((n + 1 : ℝ) + 1) * (f σ) ^ 2 := by
          intro σ
          rw [← Finset.sum_filter, Finset.sum_const, card_subfaces_eq_succ σ, nsmul_eq_mul]
          push_cast
          ring
        simp_rw [hinner]
        rw [← Finset.mul_sum, lp_two_norm_sq_eq_sum]
      exact hstep1.trans_eq hstep2
    have hcs : (sweepCheeger K hm f) ^ 2 * (‖f‖ ^ 2) ^ 2 ≤
        ‖df‖ ^ 2 * (2 * ((n + 1 : ℝ) + 1) * ‖f‖ ^ 2) := by
      have h1 : sweepCheeger K hm f * ‖f‖ ^ 2 ≤
          ∑ ρ : ActivePrevCell K (n + 1), |df ρ.1| * edgeSum g (eqv ρ).1 := by
        calc
          sweepCheeger K hm f * ‖f‖ ^ 2 ≤
              ∑ e : LowerAdjEdge (borderFacetExtension K (n + 1)) (n + 1), edgeSqDiff g e.1 :=
            hcoarea_ge
          _ = ∑ ρ : ActivePrevCell K (n + 1), edgeSqDiff g (eqv ρ).1 := by
            rw [← eqv.sum_comp]
          _ ≤ ∑ ρ : ActivePrevCell K (n + 1), |df ρ.1| * edgeSum g (eqv ρ).1 :=
            Finset.sum_le_sum fun ρ _ ↦ (hpt ρ).1
      have hnn_lhs : 0 ≤ sweepCheeger K hm f * ‖f‖ ^ 2 :=
        mul_nonneg (sweepCheeger_nonneg K hm f) (sq_nonneg _)
      calc
        (sweepCheeger K hm f) ^ 2 * (‖f‖ ^ 2) ^ 2 =
            (sweepCheeger K hm f * ‖f‖ ^ 2) ^ 2 := by ring
        _ ≤ (∑ ρ : ActivePrevCell K (n + 1), |df ρ.1| * edgeSum g (eqv ρ).1) ^ 2 :=
          sq_le_sq.mpr (by
            rw [abs_of_nonneg hnn_lhs, abs_of_nonneg (hnn_lhs.trans h1)]
            exact h1)
        _ ≤ (∑ ρ : ActivePrevCell K (n + 1), |df ρ.1| ^ 2) *
              (∑ ρ : ActivePrevCell K (n + 1), (edgeSum g (eqv ρ).1) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ ‖df‖ ^ 2 * (2 * ((n + 1 : ℝ) + 1) * ‖f‖ ^ 2) :=
          mul_le_mul hsum_df hsum_edge
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)
    have hnorm_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    have hmul_le : (sweepCheeger K hm f) ^ 2 * ‖f‖ ^ 2 ≤
        ‖df‖ ^ 2 * (2 * ((n + 1 : ℝ) + 1)) := by
      refine le_of_mul_le_mul_right ?_ hnorm_pos
      calc
        (sweepCheeger K hm f) ^ 2 * ‖f‖ ^ 2 * ‖f‖ ^ 2 =
            (sweepCheeger K hm f) ^ 2 * (‖f‖ ^ 2) ^ 2 := by ring
        _ ≤ ‖df‖ ^ 2 * (2 * ((n + 1 : ℝ) + 1) * ‖f‖ ^ 2) := hcs
        _ = ‖df‖ ^ 2 * (2 * ((n + 1 : ℝ) + 1)) * ‖f‖ ^ 2 := by ring
    change (sweepCheeger K hm f) ^ 2 / (2 * (((n + 1 : ℕ) : ℝ) + 1)) ≤ ‖df‖ ^ 2 / ‖f‖ ^ 2
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_le_div_iff₀ (by positivity) hnorm_pos).mpr hmul_le

/-- **Theorem 2.7(2)** (label: `Buser_Cheeger`, `Comb_Boundary_Cheeger_Inequality.tex`,
lines 317–327, top-dimensional Cheeger inequality): on any non-branching simplicial $m$-complex
$K$ ($1 \le m$), $h_m(K)^2 / (2(m + 1)) \le \lambda_m(K)$. -/
theorem boundaryCheeger_sq_div_le_downSpectralGap_top
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m) (hnb : IsNonBranching K m) :
    (boundaryCheeger K m) ^ 2 / (2 * (m + 1 : ℝ)) ≤ downSpectralGap K m := by
  obtain ⟨f, -, hf0, -, hray⟩ := exists_eigenvector_downSpectralGap_top hK
  have hle : boundaryCheeger K m ≤ sweepCheeger K hm f :=
    boundaryCheeger_le_sweepCheeger hK hm hnb f
  have hnn : 0 ≤ boundaryCheeger K m := boundaryCheeger_nonneg K m
  have hsq : (boundaryCheeger K m) ^ 2 ≤ (sweepCheeger K hm f) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hle)]; exact hle)
  calc
    (boundaryCheeger K m) ^ 2 / (2 * (m + 1 : ℝ)) ≤
        (sweepCheeger K hm f) ^ 2 / (2 * (m + 1 : ℝ)) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    _ ≤ ‖K.weightedOutBoundary K.isPositiveSimplicialWeight_unitSimplicialWeight m f‖ ^ 2 /
          ‖f‖ ^ 2 :=
      sweepCheeger_sq_div_le_rayleigh hK hm hnb hf0
    _ = downSpectralGap K m := hray

end CheegerInequality

/-! ### 3. Two-sided boundary Cheeger corollaries on orientable complexes and pseudomanifolds -/

section OrientableCorollaries

/-- Two-sided top-dimensional boundary Cheeger inequality on any non-branching orientable simplicial
$m$-complex $K$ ($1 \le m$, Section 2.6 line 332):
$h_m(K)^2 / (2(m + 1)) \le \lambda_m(K) \le h_m(K)$. -/
theorem two_sided_cheeger_of_isOrientableMComplex {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hK : IsSimplicialMComplex K m) (hm : 1 ≤ m) (hnb : IsNonBranching K m)
    (horient : IsOrientableMComplex K m) :
    (boundaryCheeger K m) ^ 2 / (2 * (m + 1 : ℝ)) ≤ downSpectralGap K m ∧
      downSpectralGap K m ≤ boundaryCheeger K m :=
  ⟨boundaryCheeger_sq_div_le_downSpectralGap_top hK hm hnb,
    downSpectralGap_top_le_boundaryCheeger_of_isOrientableMComplex hK hm horient⟩

/-- Every finite weak $m$-pseudomanifold on a nonempty vertex type is a simplicial $m$-complex. -/
theorem isSimplicialMComplex_of_isWeakPseudomanifold {ι : Type u} [Nonempty ι]
    {K : AbstractSimplicialComplex ι} {m : ℕ} (hK : K.IsWeakPseudomanifold m)
    (hfin : K.faces.Finite) :
    IsSimplicialMComplex K m := by
  have hpure : K.toPreAbstractSimplicialComplex.IsPure m :=
    ((PreAbstractSimplicialComplex.isWeakPseudomanifold_def _ m).mp
      (AbstractSimplicialComplex.isWeakPseudomanifold_iff.mp hK)).1
  obtain ⟨v₀⟩ := ‹Nonempty ι›
  obtain ⟨σ, hσK, -, hσcard⟩ := hpure.exists_coface (K.singleton_mem v₀)
  exact ⟨hfin, ⟨⟨⟨σ, hσK⟩, hσcard⟩⟩,
    AbstractSimplicialComplex.isEmpty_realizationCell_succ_of_isPure hpure⟩

/-- Two-sided top-dimensional boundary Cheeger inequality on any orientable weak $m$-pseudomanifold
$K$ ($1 \le m$, Section 1.2 lines 134–136 and Section 2.6 line 332):
$h_m(K)^2 / (2(m + 1)) \le \lambda_m(K) \le h_m(K)$. -/
theorem two_sided_cheeger_of_isOrientablePseudomanifold {ι : Type u} [LinearOrder ι] [Nonempty ι]
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hm : 1 ≤ m) (horient : K.IsOrientablePseudomanifold m) :
    (boundaryCheeger K m) ^ 2 / (2 * (m + 1 : ℝ)) ≤ downSpectralGap K m ∧
      downSpectralGap K m ≤ boundaryCheeger K m := by
  obtain ⟨hwpm, hfin, -⟩ := K.isOrientablePseudomanifold_iff.mp horient
  have hM : IsSimplicialMComplex K m := isSimplicialMComplex_of_isWeakPseudomanifold hwpm hfin
  have hnb : IsNonBranching K m := isNonBranching_of_isWeakPseudomanifold hwpm
  have horM : IsOrientableMComplex K m :=
    (isOrientableMComplex_iff_isOrientablePseudomanifold hm hwpm hfin).mpr horient
  exact two_sided_cheeger_of_isOrientableMComplex hM hm hnb horM

end OrientableCorollaries

end Papers.arxiv_1209_5091

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.Cochain

/-!
# Simplicial Hamming Norms and Coboundary/Boundary Cheeger Numbers

Hamming norms on $\mathbb{Z}_2$-valued simplicial chains and cochains, coset distances to incoming
boundaries and coboundaries, the $k$-th coboundary and boundary Cheeger numbers $h^k(K)$ and
$h_k(K)$, nonnegativity and quotient comparison bounds, top-dimensional simplifications, and
proper-submodule non-emptiness guards on simplicial $m$-complexes.

## Main declarations

- **Hamming norms on $\mathbb{Z}_2$ chains and cochains** (`Papers.arxiv_1209_5091`):
  `chainHammingNorm`, `chainHammingNorm_add_le`, `chainHammingNorm_add_eq`,
  `prevChainHammingNorm`, `cochainHammingNorm`, `cochainHammingNorm_add_le`,
  `cochainHammingNorm_add_eq`.
- **Coset distances and Cheeger numbers** (`Papers.arxiv_1209_5091`):
  `cochainCosetDist`, `cochainCosetDist_pos_iff`, `coboundaryCheeger`, `chainCosetDist`,
  `chainCosetDist_pos_iff`, `boundaryCheeger`.
- **Bounds, top-dimension formulas, and non-emptiness guards** (`Papers.arxiv_1209_5091`):
  `coboundaryCheeger_nonneg`, `boundaryCheeger_nonneg`, `coboundaryCheeger_le_quotient`,
  `boundaryCheeger_le_quotient`, `le_coboundaryCheeger`, `le_boundaryCheeger`,
  `chainCosetDist_top_eq`, `boundaryCheeger_top_eq`, `boundaryCheeger_top_le_div`,
  `le_boundaryCheeger_top`, `range_boundary_top_ne_top_of_isSimplicialMComplex`,
  `range_inCoboundaryMap_pred_ne_top_of_isSimplicialMComplex`,
  `range_boundary_one_ne_top_of_isSimplicialMComplex`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`),
  *A Cheeger-type inequality on simplicial complexes* by John Steenbergen, Caroline Klivans, and
  Sayan Mukherjee:
  - Section 2.4 (lines 207–222): Hamming norms on $C^k(K; \mathbb{Z}_2)$ and $C_k(K; \mathbb{Z}_2)$,
    and the coboundary and boundary Cheeger numbers $h^k$ and $h_k$.

## Formalization Notes

None.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 1. Hamming norms on $\mathbb{Z}_2$ chains and cochains -/

section ZMod2Helpers

private theorem zmod2_add_ne_zero_iff :
    ∀ a b : ZMod 2, a + b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) := by
  decide

private theorem exists_notMem_of_ne_top {R : Type*} [Semiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] {S : Submodule R M} (h : S ≠ ⊤) : ∃ x : M, x ∉ S := by
  by_contra! hall
  exact h (eq_top_iff.mpr fun x _ ↦ hall x)

end ZMod2Helpers

section ChainHammingNorm

variable {ι : Type u} {K : AbstractSimplicialComplex ι}

/-- Hamming norm $\lVert\phi\rVert$ of an ordered $k$-chain $\phi \in C_k(K; \mathbb{Z}_2)$, equal
to the cardinality of its support in $\mathcal{C}_k(K)$. -/
@[expose] def chainHammingNorm {k : ℕ} (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) : ℕ :=
  ϕ.support.card

/-- Definitional equation for `chainHammingNorm`. -/
theorem chainHammingNorm_def {k : ℕ} (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) :
    chainHammingNorm ϕ = ϕ.support.card :=
  rfl

@[simp, grind =]
theorem chainHammingNorm_zero {k : ℕ} :
    chainHammingNorm (0 : TauCeti.OrderedSimplicialChain K (ZMod 2) k) = 0 := by
  simp [chainHammingNorm_def]

@[simp, grind =]
theorem chainHammingNorm_eq_zero_iff {k : ℕ}
    {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k} :
    chainHammingNorm ϕ = 0 ↔ ϕ = 0 := by
  simp [chainHammingNorm_def]

@[simp, grind =]
theorem chainHammingNorm_neg {k : ℕ} (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) :
    chainHammingNorm (-ϕ) = chainHammingNorm ϕ := by
  simp [chainHammingNorm_def]

/-- A basis $k$-chain supported on a single $k$-cell with coefficient $1 \in \mathbb{Z}_2$ has
Hamming norm $1$. -/
@[simp, grind =]
theorem chainHammingNorm_single_one {k : ℕ} (σ : K.RealizationCell k) :
    chainHammingNorm (Finsupp.single σ (1 : ZMod 2)) = 1 := by
  classical
  rw [chainHammingNorm_def, Finsupp.support_single σ one_ne_zero, Finset.card_singleton]

/-- Subadditivity (triangle inequality) of `chainHammingNorm` on $C_k(K; \mathbb{Z}_2)$. -/
theorem chainHammingNorm_add_le {k : ℕ}
    (ϕ ψ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) :
    chainHammingNorm (ϕ + ψ) ≤ chainHammingNorm ϕ + chainHammingNorm ψ := by
  classical
  exact (Finset.card_le_card Finsupp.support_add).trans (Finset.card_union_le _ _)

/-- Exact symmetric-difference identity for `chainHammingNorm` over $\mathbb{Z}_2$:
$\lVert\phi + \psi\rVert + 2 \lvert\mathrm{supp}(\phi) \cap \mathrm{supp}(\psi)\rvert =
\lVert\phi\rVert + \lVert\psi\rVert$. -/
theorem chainHammingNorm_add_eq [DecidableEq ι] {k : ℕ}
    (ϕ ψ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) :
    chainHammingNorm (ϕ + ψ) + 2 * (ϕ.support ∩ ψ.support).card =
      chainHammingNorm ϕ + chainHammingNorm ψ := by
  have hsupp : (ϕ + ψ).support = (ϕ.support ∪ ψ.support) \ (ϕ.support ∩ ψ.support) := by
    ext σ
    simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_inter, zmod2_add_ne_zero_iff]
    tauto
  have hsub : ϕ.support ∩ ψ.support ⊆ ϕ.support ∪ ψ.support :=
    Finset.inter_subset_left.trans Finset.subset_union_left
  have hsdiff : ((ϕ.support ∪ ψ.support) \ (ϕ.support ∩ ψ.support)).card +
      (ϕ.support ∩ ψ.support).card = (ϕ.support ∪ ψ.support).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hunion := Finset.card_union_add_card_inter ϕ.support ψ.support
  rw [chainHammingNorm_def, chainHammingNorm_def, chainHammingNorm_def, hsupp]
  omega

/-- Additivity of `chainHammingNorm` on $\mathbb{Z}_2$ chains with disjoint supports. -/
theorem chainHammingNorm_add_of_disjoint {k : ℕ}
    {ϕ ψ : TauCeti.OrderedSimplicialChain K (ZMod 2) k}
    (h : Disjoint ϕ.support ψ.support) :
    chainHammingNorm (ϕ + ψ) = chainHammingNorm ϕ + chainHammingNorm ψ := by
  classical
  have hinter : (ϕ.support ∩ ψ.support).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp h)
  have heq := chainHammingNorm_add_eq ϕ ψ
  omega

/-- Finite-sum triangle inequality for `chainHammingNorm` on $C_k(K; \mathbb{Z}_2)$. -/
theorem chainHammingNorm_sum_le {α : Type*} {k : ℕ} (s : Finset α)
    (f : α → TauCeti.OrderedSimplicialChain K (ZMod 2) k) :
    chainHammingNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, chainHammingNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (chainHammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Hamming norm on the predecessor chain carrier `K.OrderedPrevChain (ZMod 2) k`, equal to the
support cardinality ($0$ in degree $0$ and `chainHammingNorm` in degree $n + 1$). -/
@[expose] def prevChainHammingNorm {k : ℕ} (ϕ : K.OrderedPrevChain (ZMod 2) k) : ℕ :=
  ϕ.support.card

/-- Definitional equation for `prevChainHammingNorm`. -/
theorem prevChainHammingNorm_def {k : ℕ} (ϕ : K.OrderedPrevChain (ZMod 2) k) :
    prevChainHammingNorm ϕ = ϕ.support.card :=
  rfl

@[simp, grind =]
theorem prevChainHammingNorm_zero {k : ℕ} :
    prevChainHammingNorm (0 : K.OrderedPrevChain (ZMod 2) k) = 0 := by
  simp [prevChainHammingNorm_def]

@[simp, grind =]
theorem prevChainHammingNorm_eq_zero_iff {k : ℕ} {ϕ : K.OrderedPrevChain (ZMod 2) k} :
    prevChainHammingNorm ϕ = 0 ↔ ϕ = 0 := by
  simp [prevChainHammingNorm_def]

@[simp]
theorem prevChainHammingNorm_zero_deg (ϕ : K.OrderedPrevChain (ZMod 2) 0) :
    prevChainHammingNorm (k := 0) ϕ = 0 := by
  have h0 : ϕ = 0 := Finsupp.ext fun x ↦ x.elim
  simp [h0]

@[simp]
theorem prevChainHammingNorm_succ {n : ℕ} (ϕ : K.OrderedPrevChain (ZMod 2) (n + 1)) :
    prevChainHammingNorm (k := n + 1) ϕ = chainHammingNorm ϕ :=
  rfl

end ChainHammingNorm

section CochainHammingNorm

variable {ι : Type u} {K : AbstractSimplicialComplex ι}

/-- Hamming norm $\lVert\phi\rVert$ of a $k$-cochain $\phi \in C^k(K; \mathbb{Z}_2)$ on a finite
simplicial complex, defined as `(Function.support ϕ).ncard`. -/
@[expose] def cochainHammingNorm [Finite (TauCeti.SetLike.Face K)] {k : ℕ}
    (ϕ : SimplicialCochain K (ZMod 2) k) : ℕ :=
  (Set.toFinite (Function.support ϕ)).toFinset.card

variable [Finite (TauCeti.SetLike.Face K)]

/-- Definitional equation for `cochainHammingNorm`. -/
theorem cochainHammingNorm_def {k : ℕ} (ϕ : SimplicialCochain K (ZMod 2) k) :
    cochainHammingNorm ϕ = (Function.support ϕ).ncard :=
  (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm

@[simp, grind =]
theorem cochainHammingNorm_zero {k : ℕ} :
    cochainHammingNorm (0 : SimplicialCochain K (ZMod 2) k) = 0 := by
  simp [cochainHammingNorm_def]

@[simp, grind =]
theorem cochainHammingNorm_neg {k : ℕ} (ϕ : SimplicialCochain K (ZMod 2) k) :
    cochainHammingNorm (-ϕ) = cochainHammingNorm ϕ := by
  simp [cochainHammingNorm_def]

@[simp]
theorem cochainHammingNorm_eq_zero_iff {k : ℕ} {ϕ : SimplicialCochain K (ZMod 2) k} :
    cochainHammingNorm ϕ = 0 ↔ ϕ = 0 := by
  rw [cochainHammingNorm_def, Set.ncard_eq_zero (s := Function.support ϕ) (Set.toFinite _),
    Function.support_eq_empty_iff]

/-- Subadditivity (triangle inequality) of `cochainHammingNorm` on a simplicial complex with
finitely many faces. -/
theorem cochainHammingNorm_add_le {k : ℕ} (ϕ ψ : SimplicialCochain K (ZMod 2) k) :
    cochainHammingNorm (ϕ + ψ) ≤ cochainHammingNorm ϕ + cochainHammingNorm ψ := by
  rw [cochainHammingNorm_def, cochainHammingNorm_def, cochainHammingNorm_def]
  exact (Set.ncard_le_ncard (Function.support_add ϕ ψ) (Set.toFinite _)).trans
    (Set.ncard_union_le _ _)

/-- Exact symmetric-difference identity for `cochainHammingNorm` over $\mathbb{Z}_2$ on a finite
simplicial complex: $\lVert\phi + \psi\rVert + 2 \lvert\mathrm{supp}(\phi) \cap
\mathrm{supp}(\psi)\rvert = \lVert\phi\rVert + \lVert\psi\rVert$. -/
theorem cochainHammingNorm_add_eq {k : ℕ} (ϕ ψ : SimplicialCochain K (ZMod 2) k) :
    cochainHammingNorm (ϕ + ψ) + 2 * (Function.support ϕ ∩ Function.support ψ).ncard =
      cochainHammingNorm ϕ + cochainHammingNorm ψ := by
  have hsupp : Function.support (ϕ + ψ) =
      (Function.support ϕ ∪ Function.support ψ) \ (Function.support ϕ ∩ Function.support ψ) := by
    ext σ
    simp only [Function.mem_support, Pi.add_apply, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff,
      zmod2_add_ne_zero_iff]
    tauto
  have hsub : Function.support ϕ ∩ Function.support ψ ⊆ Function.support ϕ ∪ Function.support ψ :=
    Set.inter_subset_left.trans Set.subset_union_left
  have hsdiff := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
  have hunion :=
    Set.ncard_union_add_ncard_inter (Function.support ϕ) (Function.support ψ)
      (Set.toFinite _) (Set.toFinite _)
  rw [cochainHammingNorm_def, cochainHammingNorm_def, cochainHammingNorm_def, hsupp]
  omega

/-- Additivity of `cochainHammingNorm` on $\mathbb{Z}_2$ cochains with disjoint supports on a
finite simplicial complex. -/
theorem cochainHammingNorm_add_of_disjoint {k : ℕ}
    {ϕ ψ : SimplicialCochain K (ZMod 2) k}
    (h : Disjoint (Function.support ϕ) (Function.support ψ)) :
    cochainHammingNorm (ϕ + ψ) = cochainHammingNorm ϕ + cochainHammingNorm ψ := by
  have hinter : (Function.support ϕ ∩ Function.support ψ).ncard = 0 := by
    rw [Set.disjoint_iff_inter_eq_empty.mp h, Set.ncard_empty]
  have heq := cochainHammingNorm_add_eq ϕ ψ
  omega

/-- Finite-sum triangle inequality for `cochainHammingNorm` on a finite simplicial complex. -/
theorem cochainHammingNorm_sum_le {α : Type*} {k : ℕ} (s : Finset α)
    (f : α → SimplicialCochain K (ZMod 2) k) :
    cochainHammingNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cochainHammingNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (cochainHammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

end CochainHammingNorm

/-! ### 2. Coboundary and boundary Cheeger numbers -/

section CheegerDefs

variable {ι : Type u} [LinearOrder ι]

/-- Coset Hamming distance $\min_{\psi \in \mathrm{im}\,\delta^{\mathrm{in}}_k} \lVert\phi +
\psi\rVert$ from a $k$-cochain $\phi \in C^k(K; \mathbb{Z}_2)$ to the submodule of incoming
$k$-coboundaries on a finite simplicial complex. -/
@[expose] def cochainCosetDist (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (k : ℕ) (ϕ : SimplicialCochain K (ZMod 2) k) : ℕ :=
  sInf ((fun ψ ↦ cochainHammingNorm (ϕ + ψ)) '' Set.range (inCoboundaryMap K (ZMod 2) k))

/-- Definitional equation for `cochainCosetDist`. -/
theorem cochainCosetDist_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (k : ℕ) (ϕ : SimplicialCochain K (ZMod 2) k) :
    cochainCosetDist K k ϕ =
      sInf ((fun ψ ↦ cochainHammingNorm (ϕ + ψ)) '' Set.range (inCoboundaryMap K (ZMod 2) k)) :=
  rfl

/-- `cochainCosetDist K k ϕ` is bounded above by `cochainHammingNorm (ϕ + ψ)` for every incoming
$k$-coboundary $\psi$. -/
theorem cochainCosetDist_le_add_of_mem {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ} (ϕ : SimplicialCochain K (ZMod 2) k)
    {ψ : SimplicialCochain K (ZMod 2) k}
    (hψ : ψ ∈ LinearMap.range (inCoboundaryMap K (ZMod 2) k)) :
    cochainCosetDist K k ϕ ≤ cochainHammingNorm (ϕ + ψ) :=
  Nat.sInf_le ⟨ψ, hψ, rfl⟩

/-- `cochainCosetDist K k ϕ` does not exceed the Hamming norm of $\phi$ itself. -/
theorem cochainCosetDist_le_self (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (k : ℕ) (ϕ : SimplicialCochain K (ZMod 2) k) :
    cochainCosetDist K k ϕ ≤ cochainHammingNorm ϕ := by
  simpa using cochainCosetDist_le_add_of_mem ϕ (Submodule.zero_mem _)

/-- Invariance of `cochainCosetDist` under translation by an incoming coboundary. -/
@[simp, grind =]
theorem cochainCosetDist_add_inCoboundaryMap (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) (ϕ : SimplicialCochain K (ZMod 2) k)
    (χ : PrevSimplicialCochain K (ZMod 2) k) :
    cochainCosetDist K k (ϕ + inCoboundaryMap K (ZMod 2) k χ) = cochainCosetDist K k ϕ := by
  rw [cochainCosetDist_def, cochainCosetDist_def]
  congr 1
  ext n
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine ⟨fun ⟨η, hη⟩ ↦ ⟨χ + η, by rw [map_add, ← add_assoc, hη]⟩,
    fun ⟨η, hη⟩ ↦ ⟨-χ + η, by rw [map_add, map_neg, ← add_assoc, add_neg_cancel_right, hη]⟩⟩

/-- On a finite simplicial complex, `cochainCosetDist K k ϕ` is strictly positive if and only if
$\phi$ is not an incoming $k$-coboundary. -/
theorem cochainCosetDist_pos_iff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) (ϕ : SimplicialCochain K (ZMod 2) k) :
    0 < cochainCosetDist K k ϕ ↔ ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) k) := by
  let S : Set ℕ :=
    (fun ψ ↦ cochainHammingNorm (ϕ + ψ)) '' Set.range (inCoboundaryMap K (ZMod 2) k)
  have hne : S.Nonempty := ⟨cochainHammingNorm (ϕ + 0), 0, ⟨0, map_zero _⟩, rfl⟩
  rw [cochainCosetDist_def, Nat.pos_iff_ne_zero]
  refine ⟨fun h0 hmem ↦ h0 ?_, fun hnot h0 ↦ ?_⟩
  · obtain ⟨χ, rfl⟩ := LinearMap.mem_range.mp hmem
    refine Nat.le_zero.mp (Nat.sInf_le ⟨inCoboundaryMap K (ZMod 2) k (-χ), ⟨-χ, rfl⟩, ?_⟩)
    dsimp only
    rw [map_neg, add_neg_cancel, cochainHammingNorm_zero]
  · have hmem0 : 0 ∈ S := h0 ▸ Nat.sInf_mem hne
    obtain ⟨ψ, ⟨χ, rfl⟩, hnorm⟩ := hmem0
    have heq : ϕ + inCoboundaryMap K (ZMod 2) k χ = 0 := cochainHammingNorm_eq_zero_iff.mp hnorm
    exact hnot ⟨-χ, by rw [map_neg, eq_neg_of_add_eq_zero_left heq]⟩

/-- When $H^k(K; \mathbb{Z}_2)$ vanishes, `cochainCosetDist K k ϕ` equals the minimum Hamming norm
over all $k$-cochains having the same coboundary as $\phi$. -/
theorem cochainCosetDist_eq_sInf_coboundaryMap_eq {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ}
    (hH : Subsingleton (SimplicialCohomology K (ZMod 2) k))
    (ϕ : SimplicialCochain K (ZMod 2) k) :
    cochainCosetDist K k ϕ =
      sInf (cochainHammingNorm ''
        {ψ : SimplicialCochain K (ZMod 2) k |
          coboundaryMap K (ZMod 2) k ψ = coboundaryMap K (ZMod 2) k ϕ}) := by
  have hker := (subsingleton_simplicialCohomology_iff K (ZMod 2) k).mp hH
  rw [cochainCosetDist_def]
  congr 1
  ext n
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨η, hη, hn⟩ ↦ ⟨ϕ + η, ?_, hn⟩, fun ⟨ψ, hψ, hn⟩ ↦ ⟨ψ - ϕ, ?_, ?_⟩⟩
  · have hmem : η ∈ LinearMap.ker (coboundaryMap K (ZMod 2) k) := by
      rw [hker]
      exact hη
    rw [map_add, LinearMap.mem_ker.mp hmem, add_zero]
  · have hmem : ψ - ϕ ∈ LinearMap.ker (coboundaryMap K (ZMod 2) k) := by
      rw [LinearMap.mem_ker, map_sub, hψ, sub_self]
    rw [hker] at hmem
    exact hmem
  · rw [add_sub_cancel, hn]

/-- **Definition 2.1** (`Comb_Boundary_Cheeger_Inequality.tex`, lines 210–213): the $k$-th
coboundary Cheeger number $h^k(K) = \inf_{\phi \notin \mathrm{im}\,\delta^{\mathrm{in}}_k}
\lVert\delta^k \phi\rVert / \min_{\psi \in \mathrm{im}\,\delta^{\mathrm{in}}_k}
\lVert\phi + \psi\rVert$ of a finite simplicial complex $K$ over $\mathbb{Z}_2$. -/
@[expose] def coboundaryCheeger (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) : ℝ :=
  sInf ((fun ϕ : SimplicialCochain K (ZMod 2) k ↦
    (cochainHammingNorm (coboundaryMap K (ZMod 2) k ϕ) : ℝ) / (cochainCosetDist K k ϕ : ℝ)) ''
    {ϕ | ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) k)})

/-- Definitional equation for `coboundaryCheeger`. -/
theorem coboundaryCheeger_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    coboundaryCheeger K k =
      sInf ((fun ϕ : SimplicialCochain K (ZMod 2) k ↦
        (cochainHammingNorm (coboundaryMap K (ZMod 2) k ϕ) : ℝ) / (cochainCosetDist K k ϕ : ℝ)) ''
        {ϕ | ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) k)}) :=
  rfl

/-- Coset Hamming distance $\min_{\psi \in \mathrm{im}\,\partial_k} \lVert\phi + \psi\rVert$ from an
ordered $k$-chain $\phi \in C_k(K; \mathbb{Z}_2)$ to the submodule of $k$-boundaries. -/
@[expose] def chainCosetDist (K : AbstractSimplicialComplex ι) (k : ℕ)
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) : ℕ :=
  sInf ((fun ψ ↦ chainHammingNorm (ϕ + ψ)) ''
    Set.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k))

/-- Definitional equation for `chainCosetDist`. -/
theorem chainCosetDist_def (K : AbstractSimplicialComplex ι) (k : ℕ)
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) :
    chainCosetDist K k ϕ =
      sInf ((fun ψ ↦ chainHammingNorm (ϕ + ψ)) ''
        Set.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k)) :=
  rfl

/-- `chainCosetDist K k ϕ` is bounded above by `chainHammingNorm (ϕ + ψ)` for every $k$-boundary
$\psi$. -/
theorem chainCosetDist_le_add_of_mem {K : AbstractSimplicialComplex ι} {k : ℕ}
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k)
    {ψ : TauCeti.OrderedSimplicialChain K (ZMod 2) k}
    (hψ : ψ ∈ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k)) :
    chainCosetDist K k ϕ ≤ chainHammingNorm (ϕ + ψ) :=
  Nat.sInf_le ⟨ψ, hψ, rfl⟩

/-- `chainCosetDist K k ϕ` does not exceed the Hamming norm of $\phi$ itself. -/
theorem chainCosetDist_le_self (K : AbstractSimplicialComplex ι) (k : ℕ)
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) :
    chainCosetDist K k ϕ ≤ chainHammingNorm ϕ := by
  simpa using chainCosetDist_le_add_of_mem ϕ (Submodule.zero_mem _)

/-- Invariance of `chainCosetDist` under translation by a $k$-boundary. -/
@[simp, grind =]
theorem chainCosetDist_add_boundary (K : AbstractSimplicialComplex ι) (k : ℕ)
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k)
    (χ : TauCeti.OrderedSimplicialChain K (ZMod 2) (k + 1)) :
    chainCosetDist K k (ϕ + TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k χ) =
      chainCosetDist K k ϕ := by
  rw [chainCosetDist_def, chainCosetDist_def]
  congr 1
  ext n
  simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
  refine ⟨fun ⟨η, hη⟩ ↦ ⟨χ + η, by rw [map_add, ← add_assoc, hη]⟩,
    fun ⟨η, hη⟩ ↦ ⟨-χ + η, by rw [map_add, map_neg, ← add_assoc, add_neg_cancel_right, hη]⟩⟩

/-- `chainCosetDist K k ϕ` is strictly positive if and only if $\phi$ is not a $k$-boundary. -/
theorem chainCosetDist_pos_iff (K : AbstractSimplicialComplex ι) (k : ℕ)
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) :
    0 < chainCosetDist K k ϕ ↔
      ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k) := by
  let S : Set ℕ :=
    (fun ψ ↦ chainHammingNorm (ϕ + ψ)) ''
      Set.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k)
  have hne : S.Nonempty := ⟨chainHammingNorm (ϕ + 0), 0, ⟨0, map_zero _⟩, rfl⟩
  rw [chainCosetDist_def, Nat.pos_iff_ne_zero]
  refine ⟨fun h0 hmem ↦ h0 ?_, fun hnot h0 ↦ ?_⟩
  · obtain ⟨χ, rfl⟩ := LinearMap.mem_range.mp hmem
    refine Nat.le_zero.mp
      (Nat.sInf_le ⟨TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k (-χ), ⟨-χ, rfl⟩, ?_⟩)
    dsimp only
    rw [map_neg, add_neg_cancel, chainHammingNorm_zero]
  · have hmem0 : 0 ∈ S := h0 ▸ Nat.sInf_mem hne
    obtain ⟨ψ, ⟨χ, rfl⟩, hnorm⟩ := hmem0
    have heq : ϕ + TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k χ = 0 :=
      chainHammingNorm_eq_zero_iff.mp hnorm
    exact hnot ⟨-χ, by rw [map_neg, eq_neg_of_add_eq_zero_left heq]⟩

/-- When $H_k(K; \mathbb{Z}_2)$ vanishes, `chainCosetDist K k ϕ` equals the minimum Hamming norm
over all $k$-chains having the same outgoing boundary as $\phi$. -/
theorem chainCosetDist_eq_sInf_orderedOutBoundary_eq {K : AbstractSimplicialComplex ι} {k : ℕ}
    (hH : Subsingleton (K.SimplicialHomology (ZMod 2) k))
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) :
    chainCosetDist K k ϕ =
      sInf (chainHammingNorm ''
        {ψ : TauCeti.OrderedSimplicialChain K (ZMod 2) k |
          K.orderedOutBoundary (ZMod 2) k ψ = K.orderedOutBoundary (ZMod 2) k ϕ}) := by
  have hker := (subsingleton_simplicialHomology_iff K (ZMod 2) k).mp hH
  rw [chainCosetDist_def]
  congr 1
  ext n
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨η, hη, hn⟩ ↦ ⟨ϕ + η, ?_, hn⟩, fun ⟨ψ, hψ, hn⟩ ↦ ⟨ψ - ϕ, ?_, ?_⟩⟩
  · have hmem : η ∈ LinearMap.ker (K.orderedOutBoundary (ZMod 2) k) := by
      rw [hker]
      exact hη
    rw [map_add, LinearMap.mem_ker.mp hmem, add_zero]
  · have hmem : ψ - ϕ ∈ LinearMap.ker (K.orderedOutBoundary (ZMod 2) k) := by
      rw [LinearMap.mem_ker, map_sub, hψ, sub_self]
    rw [hker] at hmem
    exact hmem
  · rw [add_sub_cancel, hn]

/-- **Definition 2.2** (`Comb_Boundary_Cheeger_Inequality.tex`, lines 216–222): the $k$-th
boundary Cheeger number $h_k(K) = \inf_{\phi \notin \mathrm{im}\,\partial_k}
\lVert\partial^{\mathrm{out}}_k \phi\rVert / \min_{\psi \in \mathrm{im}\,\partial_k}
\lVert\phi + \psi\rVert$ of $K$ over $\mathbb{Z}_2$. -/
@[expose] def boundaryCheeger (K : AbstractSimplicialComplex ι) (k : ℕ) : ℝ :=
  sInf ((fun ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k ↦
    (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) k ϕ) : ℝ) / (chainCosetDist K k ϕ : ℝ)) ''
    {ϕ | ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k)})

/-- Definitional equation for `boundaryCheeger`. -/
theorem boundaryCheeger_def (K : AbstractSimplicialComplex ι) (k : ℕ) :
    boundaryCheeger K k =
      sInf ((fun ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k ↦
        (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) k ϕ) : ℝ) /
          (chainCosetDist K k ϕ : ℝ)) ''
        {ϕ | ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k)}) :=
  rfl

end CheegerDefs

/-! ### 3. Bounds, top-dimension formulas, and non-emptiness guards -/

section BoundsAndTopDim

variable {ι : Type u} [LinearOrder ι]

/-- Nonnegativity of the coboundary Cheeger number `coboundaryCheeger K k`. -/
theorem coboundaryCheeger_nonneg (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    0 ≤ coboundaryCheeger K k := by
  rw [coboundaryCheeger_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ϕ, _, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Nonnegativity of the boundary Cheeger number `boundaryCheeger K k`. -/
theorem boundaryCheeger_nonneg (K : AbstractSimplicialComplex ι) (k : ℕ) :
    0 ≤ boundaryCheeger K k := by
  rw [boundaryCheeger_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨ϕ, _, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every $k$-cochain $\phi \notin \mathrm{im}\,\delta^{\mathrm{in}}_k$ gives an upper bound on
`coboundaryCheeger K k` via its coboundary-to-coset-distance ratio. -/
theorem coboundaryCheeger_le_quotient {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ} {ϕ : SimplicialCochain K (ZMod 2) k}
    (hϕ : ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) k)) :
    coboundaryCheeger K k ≤
      (cochainHammingNorm (coboundaryMap K (ZMod 2) k ϕ) : ℝ) / (cochainCosetDist K k ϕ : ℝ) := by
  rw [coboundaryCheeger_def]
  refine csInf_le ⟨0, ?_⟩ ⟨ϕ, hϕ, rfl⟩
  rintro _ ⟨_, _, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Every ordered $k$-chain $\phi \notin \mathrm{im}\,\partial_k$ gives an upper bound on
`boundaryCheeger K k` via its boundary-to-coset-distance ratio. -/
theorem boundaryCheeger_le_quotient {K : AbstractSimplicialComplex ι} {k : ℕ}
    {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k}
    (hϕ : ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k)) :
    boundaryCheeger K k ≤
      (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) k ϕ) : ℝ) /
        (chainCosetDist K k ϕ : ℝ) := by
  rw [boundaryCheeger_def]
  refine csInf_le ⟨0, ?_⟩ ⟨ϕ, hϕ, rfl⟩
  rintro _ ⟨_, _, rfl⟩
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Lower-bound criterion for `coboundaryCheeger K k` when
$\mathrm{im}\,\delta^{\mathrm{in}}_k \neq C^k(K; \mathbb{Z}_2)$. -/
theorem le_coboundaryCheeger {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)]
    {k : ℕ} (hne : LinearMap.range (inCoboundaryMap K (ZMod 2) k) ≠ ⊤) {c : ℝ}
    (hc : ∀ ϕ : SimplicialCochain K (ZMod 2) k,
      ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) k) →
        c ≤ (cochainHammingNorm (coboundaryMap K (ZMod 2) k ϕ) : ℝ) /
          (cochainCosetDist K k ϕ : ℝ)) :
    c ≤ coboundaryCheeger K k := by
  obtain ⟨ϕ₀, hϕ₀⟩ := exists_notMem_of_ne_top hne
  rw [coboundaryCheeger_def]
  refine le_csInf ⟨_, ϕ₀, hϕ₀, rfl⟩ ?_
  rintro _ ⟨ϕ, hϕ, rfl⟩
  exact hc ϕ hϕ

/-- Lower-bound criterion for `boundaryCheeger K k` when
$\mathrm{im}\,\partial_k \neq C_k(K; \mathbb{Z}_2)$. -/
theorem le_boundaryCheeger {K : AbstractSimplicialComplex ι} {k : ℕ}
    (hne : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) k) ≠ ⊤)
    {c : ℝ}
    (hc : ∀ ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k,
      ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k) →
        c ≤ (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) k ϕ) : ℝ) /
          (chainCosetDist K k ϕ : ℝ)) :
    c ≤ boundaryCheeger K k := by
  obtain ⟨ϕ₀, hϕ₀⟩ := exists_notMem_of_ne_top hne
  rw [boundaryCheeger_def]
  refine le_csInf ⟨_, ϕ₀, hϕ₀, rfl⟩ ?_
  rintro _ ⟨ϕ, hϕ, rfl⟩
  exact hc ϕ hϕ

private theorem range_boundary_top_eq_bot {K : AbstractSimplicialComplex ι} {m : ℕ}
    (F : Type v) [Ring F] (hK : IsSimplicialMComplex K m) :
    LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) F m) = ⊥ := by
  rw [LinearMap.range_eq_bot]
  ext τ
  exact (hK.2.2.false τ).elim

/-- On a simplicial $m$-complex $K$, there are no $(m + 1)$-cells, so the top-dimensional chain
coset distance `chainCosetDist K m ϕ` equals `chainHammingNorm ϕ`. -/
theorem chainCosetDist_top_eq {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hK : IsSimplicialMComplex K m) (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) m) :
    chainCosetDist K m ϕ = chainHammingNorm ϕ := by
  have hb0 : TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) m = 0 :=
    LinearMap.range_eq_bot.mp (range_boundary_top_eq_bot (ZMod 2) hK)
  have hrange : Set.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) m) = {0} := by
    ext ψ
    simp [hb0, eq_comm]
  rw [chainCosetDist_def, hrange, Set.image_singleton, add_zero, csInf_singleton]

/-- On a simplicial $m$-complex $K$, the top-dimensional boundary Cheeger number $h_m(K)$ simplifies
to $\inf_{\phi \neq 0} \lVert\partial^{\mathrm{out}}_m \phi\rVert / \lVert\phi\rVert$. -/
theorem boundaryCheeger_top_eq {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hK : IsSimplicialMComplex K m) :
    boundaryCheeger K m =
      sInf ((fun ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) m ↦
        (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) m ϕ) : ℝ) /
          (chainHammingNorm ϕ : ℝ)) '' {ϕ | ϕ ≠ 0}) := by
  rw [boundaryCheeger_def]
  congr 1
  ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq, range_boundary_top_eq_bot (ZMod 2) hK,
    Submodule.mem_bot, chainCosetDist_top_eq hK]

/-- On a simplicial $m$-complex $K$, every nonzero $m$-chain $\phi$ gives an upper bound
$h_m(K) \le \lVert\partial^{\mathrm{out}}_m \phi\rVert / \lVert\phi\rVert$. -/
theorem boundaryCheeger_top_le_div {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hK : IsSimplicialMComplex K m) {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) m}
    (hϕ : ϕ ≠ 0) :
    boundaryCheeger K m ≤
      (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) m ϕ) : ℝ) /
        (chainHammingNorm ϕ : ℝ) := by
  have hnot : ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) m) := by
    rwa [range_boundary_top_eq_bot (ZMod 2) hK, Submodule.mem_bot]
  simpa [chainCosetDist_top_eq hK ϕ] using boundaryCheeger_le_quotient hnot

/-- Over any nontrivial ring $F$, the incoming top-dimensional boundary submodule
$\mathrm{im}\,\partial_m \subseteq C_m(K; F)$ on a simplicial $m$-complex $K$ is a proper
submodule. -/
theorem range_boundary_top_ne_top_of_isSimplicialMComplex {K : AbstractSimplicialComplex ι}
    {m : ℕ} (F : Type v) [Ring F] [Nontrivial F] (hK : IsSimplicialMComplex K m) :
    LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) F m) ≠ ⊤ := by
  obtain ⟨σ⟩ := hK.2.1
  intro htop
  have hmem : (Finsupp.single σ (1 : F) : TauCeti.OrderedSimplicialChain K F m) ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) F m) :=
    htop ▸ Submodule.mem_top
  rw [range_boundary_top_eq_bot F hK, Submodule.mem_bot, Finsupp.single_eq_zero] at hmem
  exact one_ne_zero hmem

/-- Over any nontrivial ring $F$ and $1 \le m$, the incoming $(m - 1)$-coboundary submodule
$\mathrm{im}\,\delta^{\mathrm{in}}_{m - 1} \subseteq C^{m - 1}(K; F)$ on a simplicial $m$-complex
$K$ is a proper submodule. -/
theorem range_inCoboundaryMap_pred_ne_top_of_isSimplicialMComplex
    {K : AbstractSimplicialComplex ι} {m : ℕ} (F : Type v) [Ring F] [Nontrivial F]
    (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m) :
    LinearMap.range (inCoboundaryMap K F (m - 1)) ≠ ⊤ := by
  classical
  cases m with
  | zero => omega
  | succ k =>
    obtain ⟨σ⟩ := hK.2.1
    rw [Nat.add_sub_cancel]
    let ϕ : SimplicialCochain K F k := fun ρ ↦ if ρ = σ.face 0 then 1 else 0
    intro htop
    have hmem : ϕ ∈ LinearMap.range (inCoboundaryMap K F k) := htop ▸ Submodule.mem_top
    have hker : coboundaryMap K F k ϕ = 0 :=
      LinearMap.mem_ker.mp (range_inCoboundaryMap_le_ker_coboundaryMap K F k hmem)
    have heval : coboundaryMap K F k ϕ σ = 1 := by
      rw [coboundaryMap_apply, Finset.sum_eq_single (0 : Fin (k + 2))]
      · simp [ϕ]
      · intro j _ hj0
        have hne : σ.face j ≠ σ.face 0 := fun h ↦ hj0 (σ.face_injective h)
        simp [ϕ, hne]
      · simp
    have h01 : (1 : F) = 0 := by rw [← heval, hker, Pi.zero_apply]
    exact one_ne_zero h01

/-- Over any nontrivial ring $F$ and $1 \le m$, the $1$-boundary submodule
$\mathrm{im}\,\partial_1 \subseteq C_1(K; F)$ on a simplicial $m$-complex $K$ is a proper
submodule. -/
theorem range_boundary_one_ne_top_of_isSimplicialMComplex
    {K : AbstractSimplicialComplex ι} {m : ℕ} (F : Type v) [Ring F] [Nontrivial F]
    (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m) :
    LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) F 1) ≠ ⊤ := by
  obtain ⟨σ⟩ := hK.2.1
  obtain ⟨s, hsσ, hscard⟩ := Finset.exists_subset_card_eq (s := σ.1.1) (n := 2)
    (by have := σ.2; omega)
  have hsK : s ∈ K := (K.isRelLowerSet_faces σ.1.2).2 hsσ (Finset.card_pos.mp (by omega))
  let e : K.RealizationCell 1 := ⟨⟨s, hsK⟩, hscard⟩
  intro htop
  have hmem : (Finsupp.single e (1 : F) : TauCeti.OrderedSimplicialChain K F 1) ∈
      LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) F 1) :=
    htop ▸ Submodule.mem_top
  have hker : K.orderedOutBoundary F 1 (Finsupp.single e 1) = 0 :=
    LinearMap.mem_ker.mp (K.boundary_le_ker_orderedOutBoundary F 1 hmem)
  have hker' : TauCeti.OrderedSimplicialChain.boundary F 0 (Finsupp.single e 1) = 0 := hker
  rw [TauCeti.OrderedSimplicialChain.boundary_single_one] at hker'
  have heval : TauCeti.OrderedSimplicialChain.boundaryCell F e (e.face 0) = 1 := by simp
  have h01 : (1 : F) = 0 := by rw [← heval, hker', Finsupp.zero_apply]
  exact one_ne_zero h01

/-- Lower-bound criterion for the top-dimensional boundary Cheeger number `boundaryCheeger K m` on a
simplicial $m$-complex $K$. -/
theorem le_boundaryCheeger_top {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hK : IsSimplicialMComplex K m) {c : ℝ}
    (hc : ∀ ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) m, ϕ ≠ 0 →
      c ≤ (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) m ϕ) : ℝ) /
        (chainHammingNorm ϕ : ℝ)) :
    c ≤ boundaryCheeger K m := by
  refine le_boundaryCheeger (range_boundary_top_ne_top_of_isSimplicialMComplex (ZMod 2) hK)
    fun ϕ hϕ ↦ ?_
  have hne0 : ϕ ≠ 0 := by
    rwa [range_boundary_top_eq_bot (ZMod 2) hK, Submodule.mem_bot] at hϕ
  rw [chainCosetDist_top_eq hK ϕ]
  exact hc ϕ hne0

end BoundsAndTopDim

end Papers.arxiv_1209_5091

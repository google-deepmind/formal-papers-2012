module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Steenbergen, Caroline Klivans, Sayan
   Mukherjee, "A Cheeger-Type Inequality on Simplicial Complexes", arXiv:1209.5091,
   https://arxiv.org/abs/1209.5091. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1209_5091.CheegerNumber

/-!
# Cheeger Minimizer Attainment, Homological Vanishing, and Reduced Graph Cut Identity

Minimizer attainment for coboundary and boundary Cheeger numbers on finite simplicial complexes,
homological and cohomological vanishing characterizations ($h_k = 0 \Leftrightarrow H_k(K;
\mathbb{Z}_2) \neq 0$ and $h^k = 0 \Leftrightarrow H^k(K; \mathbb{Z}_2) \neq 0$), reduced degree-$0$
Cheeger numbers, and the identification of the reduced $0$-th coboundary Cheeger number with the
classical graph edge-expansion cut constant.

## Main declarations

- **Cheeger minimizer attainment** (`Papers.arxiv_1209_5091`):
  `AttainsCoboundaryCheeger`, `AttainsBoundaryCheeger`, `exists_attainsCoboundaryCheeger`,
  `exists_attainsBoundaryCheeger`, `exists_attainsBoundaryCheeger_top`.
- **Homology/cohomology vanishing criteria** (`Papers.arxiv_1209_5091`):
  `boundaryCheeger_eq_zero_iff`, `boundaryCheeger_top_eq_zero_iff`,
  `coboundaryCheeger_eq_zero_iff`, `coboundaryCheeger_pred_eq_zero_iff`.
- **Reduced Cheeger numbers and classical graph cut identity** (`Papers.arxiv_1209_5091`):
  `reducedCoboundaryCheeger`, `reducedBoundaryCheeger`,
  `reducedCoboundaryCheeger_zero_eq_zero_iff`, `reducedBoundaryCheeger_zero_eq_zero_iff`,
  `reducedCoboundaryCheeger_zero_eq_graphCut`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`):
  - Section 1.1 (lines 112–116) and Section 2.4 (lines 224–236): Cheeger attainment, equivalences
    $h_k = 0 \Leftrightarrow H_k(K; \mathbb{Z}_2) \neq 0$ and $h^k = 0 \Leftrightarrow H^k(K;
    \mathbb{Z}_2) \neq 0$, reduced degree-$0$ analogues, and classical graph edge-cut identity.

## Formalization Notes

None.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

section Helpers

private theorem zmod2_add_ne_zero_iff :
    ∀ a b : ZMod 2, a + b ≠ 0 ↔ (a ≠ 0 ∧ b = 0) ∨ (a = 0 ∧ b ≠ 0) := by
  decide

private theorem zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
  decide

private theorem exists_notMem_of_ne_top {R : Type*} [Semiring R] {M : Type*}
    [AddCommMonoid M] [Module R M] {S : Submodule R M} (h : S ≠ ⊤) : ∃ x : M, x ∉ S := by
  by_contra! hall
  exact h (eq_top_iff.mpr fun x _ ↦ hall x)

end Helpers

/-! ### 1. Minimizer attainment on finite simplicial complexes -/

section Attainment

variable {ι : Type u} [LinearOrder ι]

/-- Predicate that a $k$-cochain $\phi \in C^k(K; \mathbb{Z}_2)$ attains the $k$-th coboundary
Cheeger number $h^k(K)$: $\phi$ lies outside $\mathrm{im}\,\delta^{\mathrm{in}}_k$, has minimal
Hamming norm in its coset modulo $\mathrm{im}\,\delta^{\mathrm{in}}_k$, and satisfies
$h^k(K) = \lVert\delta^k \phi\rVert / \lVert\phi\rVert$. -/
@[expose] def AttainsCoboundaryCheeger (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) (ϕ : SimplicialCochain K (ZMod 2) k) : Prop :=
  ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) k) ∧
    cochainHammingNorm ϕ = cochainCosetDist K k ϕ ∧
    coboundaryCheeger K k =
      (cochainHammingNorm (coboundaryMap K (ZMod 2) k ϕ) : ℝ) / (cochainHammingNorm ϕ : ℝ)

/-- Definitional characterization of `AttainsCoboundaryCheeger`. -/
theorem attainsCoboundaryCheeger_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) (ϕ : SimplicialCochain K (ZMod 2) k) :
    AttainsCoboundaryCheeger K k ϕ ↔
      ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) k) ∧
        cochainHammingNorm ϕ = cochainCosetDist K k ϕ ∧
        coboundaryCheeger K k =
          (cochainHammingNorm (coboundaryMap K (ZMod 2) k ϕ) : ℝ) / (cochainHammingNorm ϕ : ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem attainsCoboundaryCheeger_iff {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ} {ϕ : SimplicialCochain K (ZMod 2) k} :
    AttainsCoboundaryCheeger K k ϕ ↔
      ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) k) ∧
        cochainHammingNorm ϕ = cochainCosetDist K k ϕ ∧
        coboundaryCheeger K k =
          (cochainHammingNorm (coboundaryMap K (ZMod 2) k ϕ) : ℝ) / (cochainHammingNorm ϕ : ℝ) :=
  Iff.rfl

/-- Predicate that an ordered $k$-chain $\phi \in C_k(K; \mathbb{Z}_2)$ attains the $k$-th boundary
Cheeger number $h_k(K)$: $\phi$ lies outside $\mathrm{im}\,\partial_k$, has minimal Hamming norm in
its coset modulo $\mathrm{im}\,\partial_k$, and satisfies
$h_k(K) = \lVert\partial^{\mathrm{out}}_k \phi\rVert / \lVert\phi\rVert$. -/
@[expose] def AttainsBoundaryCheeger (K : AbstractSimplicialComplex ι) (k : ℕ)
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) : Prop :=
  ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k) ∧
    chainHammingNorm ϕ = chainCosetDist K k ϕ ∧
    boundaryCheeger K k =
      (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) k ϕ) : ℝ) / (chainHammingNorm ϕ : ℝ)

/-- Definitional characterization of `AttainsBoundaryCheeger`. -/
theorem attainsBoundaryCheeger_def (K : AbstractSimplicialComplex ι) (k : ℕ)
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k) :
    AttainsBoundaryCheeger K k ϕ ↔
      ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k) ∧
        chainHammingNorm ϕ = chainCosetDist K k ϕ ∧
        boundaryCheeger K k =
          (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) k ϕ) : ℝ) /
            (chainHammingNorm ϕ : ℝ) :=
  Iff.rfl

@[simp, grind =]
theorem attainsBoundaryCheeger_iff {K : AbstractSimplicialComplex ι} {k : ℕ}
    {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k} :
    AttainsBoundaryCheeger K k ϕ ↔
      ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k) ∧
        chainHammingNorm ϕ = chainCosetDist K k ϕ ∧
        boundaryCheeger K k =
          (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) k ϕ) : ℝ) /
            (chainHammingNorm ϕ : ℝ) :=
  Iff.rfl

/-- On a finite simplicial complex with $\mathrm{im}\,\delta^{\mathrm{in}}_k \neq
C^k(K; \mathbb{Z}_2)$, there exists a $k$-cochain attaining $h^k(K)$. -/
theorem exists_attainsCoboundaryCheeger {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ}
    (hne : LinearMap.range (inCoboundaryMap K (ZMod 2) k) ≠ ⊤) :
    ∃ ϕ : SimplicialCochain K (ZMod 2) k, AttainsCoboundaryCheeger K k ϕ := by
  obtain ⟨ϕ₀, hϕ₀⟩ := exists_notMem_of_ne_top hne
  let q : SimplicialCochain K (ZMod 2) k → ℝ := fun ϕ ↦
    (cochainHammingNorm (coboundaryMap K (ZMod 2) k ϕ) : ℝ) / (cochainCosetDist K k ϕ : ℝ)
  let A : Set (SimplicialCochain K (ZMod 2) k) :=
    {ϕ | ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) k)}
  have hAne : (q '' A).Nonempty := ⟨q ϕ₀, ϕ₀, hϕ₀, rfl⟩
  have hAfin : (q '' A).Finite := (Set.toFinite A).image q
  have hmem : sInf (q '' A) ∈ q '' A := Set.Nonempty.csInf_mem hAne hAfin
  obtain ⟨ϕ₁, hϕ₁A, hq₁⟩ := hmem
  have hd_mem : cochainCosetDist K k ϕ₁ ∈
      (fun ψ ↦ cochainHammingNorm (ϕ₁ + ψ)) '' Set.range (inCoboundaryMap K (ZMod 2) k) :=
    Nat.sInf_mem ⟨cochainHammingNorm (ϕ₁ + 0), 0, ⟨0, map_zero _⟩, rfl⟩
  obtain ⟨_, ⟨χ, rfl⟩, hnorm⟩ := hd_mem
  let ϕ := ϕ₁ + inCoboundaryMap K (ZMod 2) k χ
  have hϕ_not : ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) k) := fun hmem_range ↦
    hϕ₁A (by
      have hsub := Submodule.sub_mem _ hmem_range ⟨χ, rfl⟩
      rwa [add_sub_cancel_right] at hsub)
  have hcoset : cochainCosetDist K k ϕ = cochainCosetDist K k ϕ₁ :=
    cochainCosetDist_add_inCoboundaryMap K k ϕ₁ χ
  have hδ : coboundaryMap K (ZMod 2) k ϕ = coboundaryMap K (ZMod 2) k ϕ₁ := by
    rw [map_add, ← LinearMap.comp_apply, coboundaryMap_comp_inCoboundaryMap,
      LinearMap.zero_apply, add_zero]
  refine ⟨ϕ, hϕ_not, hnorm.trans hcoset.symm, ?_⟩
  rw [coboundaryCheeger_def]
  change sInf (q '' A) = _
  dsimp only at hnorm
  rw [← hq₁]
  dsimp only [q]
  rw [← hδ, hnorm]

/-- On a finite simplicial complex with $\mathrm{im}\,\partial_k \neq C_k(K; \mathbb{Z}_2)$, there
exists an ordered $k$-chain attaining $h_k(K)$. -/
theorem exists_attainsBoundaryCheeger {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ}
    (hne : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) k) ≠ ⊤) :
    ∃ ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) k, AttainsBoundaryCheeger K k ϕ := by
  let _ := Fintype.ofFinite (K.RealizationCell k)
  have _ : Finite (TauCeti.OrderedSimplicialChain K (ZMod 2) k) :=
    Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  obtain ⟨ϕ₀, hϕ₀⟩ := exists_notMem_of_ne_top hne
  let q : TauCeti.OrderedSimplicialChain K (ZMod 2) k → ℝ := fun ϕ ↦
    (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) k ϕ) : ℝ) / (chainCosetDist K k ϕ : ℝ)
  let A : Set (TauCeti.OrderedSimplicialChain K (ZMod 2) k) :=
    {ϕ | ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k)}
  have hAne : (q '' A).Nonempty := ⟨q ϕ₀, ϕ₀, hϕ₀, rfl⟩
  have hAfin : (q '' A).Finite := (Set.toFinite A).image q
  have hmem : sInf (q '' A) ∈ q '' A := Set.Nonempty.csInf_mem hAne hAfin
  obtain ⟨ϕ₁, hϕ₁A, hq₁⟩ := hmem
  have hd_mem : chainCosetDist K k ϕ₁ ∈
      (fun ψ ↦ chainHammingNorm (ϕ₁ + ψ)) ''
        Set.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k) :=
    Nat.sInf_mem ⟨chainHammingNorm (ϕ₁ + 0), 0, ⟨0, map_zero _⟩, rfl⟩
  obtain ⟨_, ⟨χ, rfl⟩, hnorm⟩ := hd_mem
  let ϕ := ϕ₁ + TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k χ
  have hϕ_not : ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) k) :=
    fun hmem_range ↦ hϕ₁A (by
      have hsub := Submodule.sub_mem _ hmem_range ⟨χ, rfl⟩
      rwa [add_sub_cancel_right] at hsub)
  have hcoset : chainCosetDist K k ϕ = chainCosetDist K k ϕ₁ :=
    chainCosetDist_add_boundary K k ϕ₁ χ
  have hbdy : K.orderedOutBoundary (ZMod 2) k ϕ = K.orderedOutBoundary (ZMod 2) k ϕ₁ := by
    rw [map_add, ← LinearMap.comp_apply, K.orderedOutBoundary_comp_boundary,
      LinearMap.zero_apply, add_zero]
  refine ⟨ϕ, hϕ_not, hnorm.trans hcoset.symm, ?_⟩
  rw [boundaryCheeger_def]
  change sInf (q '' A) = _
  dsimp only at hnorm
  rw [← hq₁]
  dsimp only [q]
  rw [← hbdy, hnorm]

/-- Every simplicial $m$-complex $K$ admits an ordered $m$-chain attaining its top-dimensional
boundary Cheeger number $h_m(K)$. -/
theorem exists_attainsBoundaryCheeger_top {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hK : IsSimplicialMComplex K m) :
    ∃ ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) m, AttainsBoundaryCheeger K m ϕ := by
  have _ : Finite (TauCeti.SetLike.Face K) := hK.finite_face
  exact exists_attainsBoundaryCheeger
    (range_boundary_top_ne_top_of_isSimplicialMComplex (ZMod 2) hK)

end Attainment

/-! ### 2. Homology/cohomology vanishing and reduced Cheeger numbers -/

section HomologyVanishing

variable {ι : Type u} [LinearOrder ι]

/-- On a finite simplicial complex with $\mathrm{im}\,\partial_k \neq C_k(K; \mathbb{Z}_2)$, the
$k$-th boundary Cheeger number vanishes if and only if $H_k(K; \mathbb{Z}_2)$ is nontrivial. -/
theorem boundaryCheeger_eq_zero_iff {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ}
    (hne : LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := K) (ZMod 2) k) ≠ ⊤) :
    boundaryCheeger K k = 0 ↔ Nontrivial (K.SimplicialHomology (ZMod 2) k) := by
  rw [nontrivial_simplicialHomology_iff]
  constructor
  · intro h0
    obtain ⟨ϕ, hϕ_not, hnorm_eq, hval⟩ := exists_attainsBoundaryCheeger hne
    have hpos : 0 < chainHammingNorm ϕ := by
      rw [hnorm_eq]
      exact (chainCosetDist_pos_iff K k ϕ).mpr hϕ_not
    have hden : (chainHammingNorm ϕ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [h0, eq_comm, div_eq_zero_iff] at hval
    have hnum : prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) k ϕ) = 0 :=
      Nat.cast_eq_zero.mp (hval.resolve_right hden)
    exact ⟨ϕ, prevChainHammingNorm_eq_zero_iff.mp hnum, hϕ_not⟩
  · rintro ⟨ϕ, hbdy, hϕ_not⟩
    refine le_antisymm ?_ (boundaryCheeger_nonneg K k)
    have hle := boundaryCheeger_le_quotient hϕ_not
    rwa [hbdy, prevChainHammingNorm_zero, Nat.cast_zero, zero_div] at hle

/-- On a simplicial $m$-complex $K$, the top-dimensional boundary Cheeger number $h_m(K)$ vanishes
if and only if $H_m(K; \mathbb{Z}_2)$ is nontrivial. -/
theorem boundaryCheeger_top_eq_zero_iff {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hK : IsSimplicialMComplex K m) :
    boundaryCheeger K m = 0 ↔ Nontrivial (K.SimplicialHomology (ZMod 2) m) := by
  have _ : Finite (TauCeti.SetLike.Face K) := hK.finite_face
  exact boundaryCheeger_eq_zero_iff
    (range_boundary_top_ne_top_of_isSimplicialMComplex (ZMod 2) hK)

/-- On a finite simplicial complex with $\mathrm{im}\,\delta^{\mathrm{in}}_k \neq
C^k(K; \mathbb{Z}_2)$, the $k$-th coboundary Cheeger number vanishes if and only if
$H^k(K; \mathbb{Z}_2)$ is nontrivial. -/
theorem coboundaryCheeger_eq_zero_iff {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ}
    (hne : LinearMap.range (inCoboundaryMap K (ZMod 2) k) ≠ ⊤) :
    coboundaryCheeger K k = 0 ↔ Nontrivial (SimplicialCohomology K (ZMod 2) k) := by
  rw [nontrivial_simplicialCohomology_iff]
  constructor
  · intro h0
    obtain ⟨ϕ, hϕ_not, hnorm_eq, hval⟩ := exists_attainsCoboundaryCheeger hne
    have hpos : 0 < cochainHammingNorm ϕ := by
      rw [hnorm_eq]
      exact (cochainCosetDist_pos_iff K k ϕ).mpr hϕ_not
    have hden : (cochainHammingNorm ϕ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    rw [h0, eq_comm, div_eq_zero_iff] at hval
    have hnum : cochainHammingNorm (coboundaryMap K (ZMod 2) k ϕ) = 0 :=
      Nat.cast_eq_zero.mp (hval.resolve_right hden)
    exact ⟨ϕ, cochainHammingNorm_eq_zero_iff.mp hnum, hϕ_not⟩
  · rintro ⟨ϕ, hδ, hϕ_not⟩
    refine le_antisymm ?_ (coboundaryCheeger_nonneg K k)
    have hle := coboundaryCheeger_le_quotient hϕ_not
    rwa [hδ, cochainHammingNorm_zero, Nat.cast_zero, zero_div] at hle

/-- On a simplicial $m$-complex $K$ with $1 \le m$, the $(m - 1)$-th coboundary Cheeger number
$h^{m - 1}(K)$ vanishes if and only if $H^{m - 1}(K; \mathbb{Z}_2)$ is nontrivial. -/
theorem coboundaryCheeger_pred_eq_zero_iff {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m) :
    coboundaryCheeger K (m - 1) = 0 ↔ Nontrivial (SimplicialCohomology K (ZMod 2) (m - 1)) := by
  exact coboundaryCheeger_eq_zero_iff
    (range_inCoboundaryMap_pred_ne_top_of_isSimplicialMComplex (ZMod 2) hm hK)

end HomologyVanishing

section ReducedCheeger

variable {ι : Type u} [LinearOrder ι]

/-- Reduced $k$-th coboundary Cheeger number $\widetilde{h}^k(K)$ over $\mathbb{Z}_2$: in degree $0$
it quotients $C^0(K; \mathbb{Z}_2)$ by constant cochains, and in positive degrees $n + 1$ it agrees
definitionally with `coboundaryCheeger K (n + 1)`. -/
@[expose] def reducedCoboundaryCheeger (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] : ℕ → ℝ
  | 0 =>
    sInf ((fun ϕ : SimplicialCochain K (ZMod 2) 0 ↦
      (cochainHammingNorm (coboundaryMap K (ZMod 2) 0 ϕ) : ℝ) /
        ((sInf ((fun ψ ↦ cochainHammingNorm (ϕ + ψ)) ''
          Set.range (constantCochainMap K (ZMod 2))) : ℕ) : ℝ)) ''
      {ϕ | ϕ ∉ LinearMap.range (constantCochainMap K (ZMod 2))})
  | n + 1 => coboundaryCheeger K (n + 1)

/-- Definitional equation for `reducedCoboundaryCheeger`. -/
theorem reducedCoboundaryCheeger_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (k : ℕ) :
    reducedCoboundaryCheeger K k =
      match k with
      | 0 =>
        sInf ((fun ϕ : SimplicialCochain K (ZMod 2) 0 ↦
          (cochainHammingNorm (coboundaryMap K (ZMod 2) 0 ϕ) : ℝ) /
            ((sInf ((fun ψ ↦ cochainHammingNorm (ϕ + ψ)) ''
              Set.range (constantCochainMap K (ZMod 2))) : ℕ) : ℝ)) ''
          {ϕ | ϕ ∉ LinearMap.range (constantCochainMap K (ZMod 2))})
      | n + 1 => coboundaryCheeger K (n + 1) := by
  cases k <;> rfl

/-- Degree-$0$ formula for `reducedCoboundaryCheeger K 0`. -/
theorem reducedCoboundaryCheeger_zero (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    reducedCoboundaryCheeger K 0 =
      sInf ((fun ϕ : SimplicialCochain K (ZMod 2) 0 ↦
        (cochainHammingNorm (coboundaryMap K (ZMod 2) 0 ϕ) : ℝ) /
          ((sInf ((fun ψ ↦ cochainHammingNorm (ϕ + ψ)) ''
            Set.range (constantCochainMap K (ZMod 2))) : ℕ) : ℝ)) ''
        {ϕ | ϕ ∉ LinearMap.range (constantCochainMap K (ZMod 2))}) :=
  rfl

@[simp, grind =]
theorem reducedCoboundaryCheeger_succ (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (n : ℕ) :
    reducedCoboundaryCheeger K (n + 1) = coboundaryCheeger K (n + 1) :=
  rfl

/-- Nonnegativity of `reducedCoboundaryCheeger K k` in every degree $k$. -/
theorem reducedCoboundaryCheeger_nonneg (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] :
    (k : ℕ) → 0 ≤ reducedCoboundaryCheeger K k
  | 0 => by
    rw [reducedCoboundaryCheeger_zero]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨_, _, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | n + 1 => coboundaryCheeger_nonneg K (n + 1)

/-- Reduced $k$-th boundary Cheeger number $\widetilde{h}_k(K)$ over $\mathbb{Z}_2$: in degree $0$
it replaces the outgoing boundary norm by the Hamming norm ($0$ or $1$) of `augmentationMap K
(ZMod 2) ϕ`, and in positive degrees $n + 1$ it agrees definitionally with
`boundaryCheeger K (n + 1)`. -/
@[expose] def reducedBoundaryCheeger (K : AbstractSimplicialComplex ι) : ℕ → ℝ
  | 0 =>
    sInf ((fun ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 0 ↦
      ((if augmentationMap K (ZMod 2) ϕ = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) /
        (chainCosetDist K 0 ϕ : ℝ)) ''
      {ϕ | ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0)})
  | n + 1 => boundaryCheeger K (n + 1)

/-- Definitional equation for `reducedBoundaryCheeger`. -/
theorem reducedBoundaryCheeger_def (K : AbstractSimplicialComplex ι) (k : ℕ) :
    reducedBoundaryCheeger K k =
      match k with
      | 0 =>
        sInf ((fun ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 0 ↦
          ((if augmentationMap K (ZMod 2) ϕ = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) /
            (chainCosetDist K 0 ϕ : ℝ)) ''
          {ϕ | ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0)})
      | n + 1 => boundaryCheeger K (n + 1) := by
  cases k <;> rfl

/-- Degree-$0$ formula for `reducedBoundaryCheeger K 0`. -/
theorem reducedBoundaryCheeger_zero (K : AbstractSimplicialComplex ι) :
    reducedBoundaryCheeger K 0 =
      sInf ((fun ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 0 ↦
        ((if augmentationMap K (ZMod 2) ϕ = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) /
          (chainCosetDist K 0 ϕ : ℝ)) ''
        {ϕ | ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0)}) :=
  rfl

@[simp, grind =]
theorem reducedBoundaryCheeger_succ (K : AbstractSimplicialComplex ι) (n : ℕ) :
    reducedBoundaryCheeger K (n + 1) = boundaryCheeger K (n + 1) :=
  rfl

/-- Nonnegativity of `reducedBoundaryCheeger K k` in every degree $k$. -/
theorem reducedBoundaryCheeger_nonneg (K : AbstractSimplicialComplex ι) :
    (k : ℕ) → 0 ≤ reducedBoundaryCheeger K k
  | 0 => by
    rw [reducedBoundaryCheeger_zero]
    refine Real.sInf_nonneg ?_
    rintro _ ⟨_, _, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | n + 1 => boundaryCheeger_nonneg K (n + 1)

private theorem sInf_nat_div_eq_zero_iff {α : Type*} {A : Set α} (hfin : A.Finite)
    (hne : A.Nonempty) (num den : α → ℕ) (hden : ∀ x ∈ A, 0 < den x) :
    sInf ((fun x ↦ (num x : ℝ) / (den x : ℝ)) '' A) = 0 ↔ ∃ x ∈ A, num x = 0 := by
  let q : α → ℝ := fun x ↦ (num x : ℝ) / (den x : ℝ)
  have hnonneg : ∀ r ∈ q '' A, 0 ≤ r := by
    rintro _ ⟨_, _, rfl⟩
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  constructor
  · intro h0
    obtain ⟨x, hxA, hqx⟩ := Set.Nonempty.csInf_mem (hne.image q) (hfin.image q)
    dsimp only [q] at hqx
    rw [h0, div_eq_zero_iff] at hqx
    exact ⟨x, hxA, Nat.cast_eq_zero.mp (hqx.resolve_right (Nat.cast_ne_zero.mpr (hden x hxA).ne'))⟩
  · rintro ⟨x, hxA, hnx⟩
    refine le_antisymm ?_ (Real.sInf_nonneg hnonneg)
    simpa [q, hnx] using csInf_le ⟨0, hnonneg⟩ ⟨x, hxA, rfl⟩

/-- On a finite simplicial complex over a nontrivial vertex type $\iota$, the reduced $0$-th
coboundary Cheeger number vanishes if and only if $\widetilde{H}^0(K; \mathbb{Z}_2)$ is nontrivial.
-/
theorem reducedCoboundaryCheeger_zero_eq_zero_iff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] [Nontrivial ι] :
    reducedCoboundaryCheeger K 0 = 0 ↔ Nontrivial (ReducedCohomologyZero K (ZMod 2)) := by
  classical
  rw [nontrivial_reducedCohomologyZero_iff, reducedCoboundaryCheeger_zero]
  let d : SimplicialCochain K (ZMod 2) 0 → ℕ := fun ϕ ↦
    sInf ((fun ψ ↦ cochainHammingNorm (ϕ + ψ)) '' Set.range (constantCochainMap K (ZMod 2)))
  let A : Set (SimplicialCochain K (ZMod 2) 0) :=
    {ϕ | ϕ ∉ LinearMap.range (constantCochainMap K (ZMod 2))}
  obtain ⟨u, v, huv⟩ := ‹Nontrivial ι›
  have hAne : A.Nonempty := by
    refine ⟨fun c ↦ if c = RealizationCell.vertex K u then 1 else 0, ?_⟩
    rintro ⟨a, ha⟩
    have hu := congrFun ha (RealizationCell.vertex K u)
    have hv := congrFun ha (RealizationCell.vertex K v)
    have hv_ne : RealizationCell.vertex K v ≠ RealizationCell.vertex K u := fun h ↦ by
      have hvu := congrArg (fun x ↦ x.vertexEmbedding 0) h
      simp only [RealizationCell.vertexEmbedding_vertex] at hvu
      exact huv hvu.symm
    simp only [constantCochainMap_apply, ↓reduceIte, hv_ne] at hu hv
    exact one_ne_zero (hu.symm.trans hv)
  have hd_pos : ∀ ϕ ∈ A, 0 < d ϕ := fun ϕ hϕ ↦ by
    refine Nat.pos_iff_ne_zero.mpr fun hd0 ↦ ?_
    have hmem0 : d ϕ ∈
        (fun ψ ↦ cochainHammingNorm (ϕ + ψ)) '' Set.range (constantCochainMap K (ZMod 2)) :=
      Nat.sInf_mem ⟨cochainHammingNorm (ϕ + 0), 0, ⟨0, map_zero _⟩, rfl⟩
    rw [hd0] at hmem0
    obtain ⟨_, ⟨a, rfl⟩, hnorm⟩ := hmem0
    have heq := cochainHammingNorm_eq_zero_iff.mp hnorm
    exact hϕ ⟨-a, by rw [map_neg, eq_neg_of_add_eq_zero_left heq]⟩
  rw [sInf_nat_div_eq_zero_iff (Set.toFinite A) hAne
    (fun ϕ ↦ cochainHammingNorm (coboundaryMap K (ZMod 2) 0 ϕ)) d hd_pos]
  exact ⟨fun ⟨ϕ, hϕA, h0⟩ ↦ ⟨ϕ, cochainHammingNorm_eq_zero_iff.mp h0, hϕA⟩,
    fun ⟨ϕ, h0, hϕA⟩ ↦ ⟨ϕ, hϕA, cochainHammingNorm_eq_zero_iff.mpr h0⟩⟩

/-- On a finite simplicial complex over a nonempty vertex type $\iota$, the reduced $0$-th boundary
Cheeger number vanishes if and only if $\widetilde{H}_0(K; \mathbb{Z}_2)$ is nontrivial. -/
theorem reducedBoundaryCheeger_zero_eq_zero_iff (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] [Nonempty ι] :
    reducedBoundaryCheeger K 0 = 0 ↔ Nontrivial (ReducedHomologyZero K (ZMod 2)) := by
  let _ := Fintype.ofFinite (K.RealizationCell 0)
  have _ : Finite (TauCeti.OrderedSimplicialChain K (ZMod 2) 0) :=
    Finite.of_equiv _ Finsupp.equivFunOnFinite.symm
  rw [nontrivial_reducedHomologyZero_iff, reducedBoundaryCheeger_zero]
  let A : Set (TauCeti.OrderedSimplicialChain K (ZMod 2) 0) :=
    {ϕ | ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0)}
  obtain ⟨v⟩ := ‹Nonempty ι›
  have hAne : A.Nonempty := by
    refine ⟨Finsupp.single (RealizationCell.vertex K v) 1, fun hmem ↦ ?_⟩
    have hker :=
      LinearMap.mem_ker.mp (range_boundary_zero_le_ker_augmentationMap K (ZMod 2) hmem)
    rw [augmentationMap_single] at hker
    exact one_ne_zero hker
  rw [sInf_nat_div_eq_zero_iff (Set.toFinite A) hAne
    (fun ϕ ↦ if augmentationMap K (ZMod 2) ϕ = 0 then 0 else 1) (chainCosetDist K 0)
    (fun ϕ hϕ ↦ (chainCosetDist_pos_iff K 0 ϕ).mpr hϕ)]
  refine ⟨fun ⟨ϕ, hϕA, h0⟩ ↦ ?_, fun ⟨ϕ, h0, hϕA⟩ ↦ ⟨ϕ, hϕA, by simp [h0]⟩⟩
  split_ifs at h0 with haug
  exact ⟨ϕ, haug, hϕA⟩

end ReducedCheeger

section GraphCut

variable {ι : Type u} [LinearOrder ι]

private def vertexZeroCellEquiv (K : AbstractSimplicialComplex ι) :
    ι ≃ K.RealizationCell 0 where
  toFun := RealizationCell.vertex K
  invFun c := c.vertexEmbedding 0
  left_inv v := RealizationCell.vertexEmbedding_vertex v 0
  right_inv c := (RealizationCell.eq_vertex c).symm

private theorem card_inter_edge_eq_one_iff {K : AbstractSimplicialComplex ι}
    (e : K.RealizationCell 1) (S : Finset ι) :
    (e.1.1 ∩ S).card = 1 ↔
      ((e.vertexEmbedding 1 ∈ S ∧ e.vertexEmbedding 0 ∉ S) ∨
        (e.vertexEmbedding 1 ∉ S ∧ e.vertexEmbedding 0 ∈ S)) := by
  set u := e.vertexEmbedding 0
  set v := e.vertexEmbedding 1
  have huv : u ≠ v := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (e.vertexEmbedding.injective h)
  have heval : e.1.1 = {u, v} := by
    rw [← e.image_vertexEmbedding]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm
  rw [heval]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · rw [Finset.insert_inter_of_mem hu, Finset.singleton_inter_of_mem hv, Finset.card_pair huv]
    simp [hu, hv]
  · rw [Finset.insert_inter_of_mem hu, Finset.singleton_inter_of_notMem hv]
    simp [hu, hv]
  · rw [Finset.insert_inter_of_notMem hu, Finset.singleton_inter_of_mem hv, Finset.card_singleton]
    simp [hu, hv]
  · rw [Finset.insert_inter_of_notMem hu, Finset.singleton_inter_of_notMem hv, Finset.card_empty]
    simp [hu, hv]

/-- Classical graph Cheeger cut identity: on a finite vertex set $\iota$, the reduced $0$-th
coboundary Cheeger number $\widetilde{h}^0(K)$ equals the minimum edge-boundary cut ratio
$\min_{\emptyset \subsetneq S \subsetneq V} \lvert\delta S\rvert /
\min\{\lvert S\rvert, \lvert V \setminus S\rvert\}$. -/
theorem reducedCoboundaryCheeger_zero_eq_graphCut (K : AbstractSimplicialComplex ι) [Fintype ι] :
    reducedCoboundaryCheeger K 0 =
      sInf ((fun S : Finset ι ↦
        ({e : K.RealizationCell 1 | (e.1.1 ∩ S).card = 1}.ncard : ℝ) /
          (min S.card (Fintype.card ι - S.card) : ℝ)) ''
        {S : Finset ι | S.Nonempty ∧ S ≠ Finset.univ}) := by
  let ofFinset : Finset ι → SimplicialCochain K (ZMod 2) 0 :=
    fun S c ↦ if c.vertexEmbedding 0 ∈ S then 1 else 0
  let toFinset : SimplicialCochain K (ZMod 2) 0 → Finset ι :=
    fun ϕ ↦ Finset.univ.filter fun v ↦ ϕ (RealizationCell.vertex K v) = 1
  have hleft : ∀ S : Finset ι, toFinset (ofFinset S) = S := fun S ↦ by
    ext v; simp [toFinset, ofFinset]
  have hright : ∀ ϕ : SimplicialCochain K (ZMod 2) 0, ofFinset (toFinset ϕ) = ϕ := fun ϕ ↦ by
    ext c
    have hc := c.eq_vertex
    rcases zmod2_eq_zero_or_one (ϕ c) with h0 | h1
    · simp only [ofFinset, toFinset, Finset.mem_filter, Finset.mem_univ, true_and, ← hc, h0]
      decide
    · simp only [ofFinset, toFinset, Finset.mem_filter, Finset.mem_univ, true_and, ← hc, h1,
        ↓reduceIte]
  have hmem_iff : ∀ S : Finset ι,
      ofFinset S ∉ LinearMap.range (constantCochainMap K (ZMod 2)) ↔
        S.Nonempty ∧ S ≠ Finset.univ := fun S ↦ by
    rw [Finset.nonempty_iff_ne_empty]
    have hrange : ofFinset S ∈ LinearMap.range (constantCochainMap K (ZMod 2)) ↔
        S = ∅ ∨ S = Finset.univ := by
      rw [LinearMap.mem_range]
      refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ h.elim
        (fun h0 ↦ ⟨0, funext fun c ↦ by simp [ofFinset, h0]⟩)
        (fun h1 ↦ ⟨1, funext fun c ↦ by simp [ofFinset, h1]⟩)⟩
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · left
        rw [← hleft S]; ext v
        have hv := congrFun ha (RealizationCell.vertex K v)
        simp only [constantCochainMap_apply] at hv; simp [toFinset, ← hv]
      · right
        rw [← hleft S]; ext v
        have hv := congrFun ha (RealizationCell.vertex K v)
        simp only [constantCochainMap_apply] at hv; simp [toFinset, ← hv]
    rw [hrange]; tauto
  have hnum : ∀ S : Finset ι,
      cochainHammingNorm (coboundaryMap K (ZMod 2) 0 (ofFinset S)) =
        {e : K.RealizationCell 1 | (e.1.1 ∩ S).card = 1}.ncard := fun S ↦ by
    rw [cochainHammingNorm_def]
    congr 1; ext e
    rw [Function.mem_support, Set.mem_ofPred_eq, coboundaryMap_zmod2_apply, Fin.sum_univ_two,
      zmod2_add_ne_zero_iff, card_inter_edge_eq_one_iff]
    have hf0 : (e.face 0).vertexEmbedding 0 = e.vertexEmbedding 1 := by simp
    have hf1 : (e.face 1).vertexEmbedding 0 = e.vertexEmbedding 0 := by simp
    simp only [ofFinset, hf0, hf1]
    by_cases h1 : e.vertexEmbedding 1 ∈ S <;> by_cases h0 : e.vertexEmbedding 0 ∈ S <;>
      simp [h1, h0]
  have hden : ∀ S : Finset ι,
      sInf ((fun ψ ↦ cochainHammingNorm (ofFinset S + ψ)) ''
        Set.range (constantCochainMap K (ZMod 2))) =
      min S.card (Fintype.card ι - S.card) := fun S ↦ by
    have hset : (fun ψ ↦ cochainHammingNorm (ofFinset S + ψ)) ''
        Set.range (constantCochainMap K (ZMod 2)) =
        {cochainHammingNorm (ofFinset S + constantCochainMap K (ZMod 2) 0),
          cochainHammingNorm (ofFinset S + constantCochainMap K (ZMod 2) 1)} := by
      ext n
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun h ↦ h.elim (fun h0 ↦ ⟨0, h0.symm⟩) (fun h1 ↦ ⟨1, h1.symm⟩)⟩
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · exact Or.inl ha.symm
      · exact Or.inr ha.symm
    have hc0 : cochainHammingNorm (ofFinset S + constantCochainMap K (ZMod 2) 0) = S.card := by
      rw [map_zero, add_zero, cochainHammingNorm_def]
      have hsupp : Function.support (ofFinset S) =
          (vertexZeroCellEquiv K) '' (S : Set ι) := by
        ext c
        simp only [Function.mem_support, ofFinset, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
          not_not, Set.mem_image, Finset.mem_coe]
        exact ⟨fun hcS ↦ ⟨c.vertexEmbedding 0, hcS, (vertexZeroCellEquiv K).right_inv c⟩,
          fun ⟨v, hvS, hvc⟩ ↦ hvc ▸ by simpa [vertexZeroCellEquiv] using hvS⟩
      rw [hsupp, Set.ncard_image_of_injective _ (vertexZeroCellEquiv K).injective,
        Set.ncard_coe_finset]
    have hc1 : cochainHammingNorm (ofFinset S + constantCochainMap K (ZMod 2) 1) =
        Fintype.card ι - S.card := by
      rw [cochainHammingNorm_def, ← Finset.card_compl]
      have hsupp : Function.support (ofFinset S + constantCochainMap K (ZMod 2) 1) =
          (vertexZeroCellEquiv K) '' ((Sᶜ : Finset ι) : Set ι) := by
        ext c
        have hval : (ofFinset S + constantCochainMap K (ZMod 2) 1) c ≠ 0 ↔
            c.vertexEmbedding 0 ∉ S := by
          simp only [Pi.add_apply, ofFinset, constantCochainMap_apply]
          by_cases hcS : c.vertexEmbedding 0 ∈ S
          · simp only [hcS, ↓reduceIte, not_true_eq_false, iff_false, not_not]
            decide
          · simp only [hcS, ↓reduceIte, not_false_eq_true, iff_true]
            decide
        rw [Function.mem_support, hval]
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_compl]
        exact ⟨fun hcS ↦ ⟨c.vertexEmbedding 0, hcS, (vertexZeroCellEquiv K).right_inv c⟩,
          fun ⟨v, hvS, hvc⟩ ↦ hvc ▸ by simpa [vertexZeroCellEquiv] using hvS⟩
      rw [hsupp, Set.ncard_image_of_injective _ (vertexZeroCellEquiv K).injective,
        Set.ncard_coe_finset]
    rw [hset, hc0, hc1, csInf_pair]
  have hden_real : ∀ S : Finset ι,
      ((sInf ((fun ψ ↦ cochainHammingNorm (ofFinset S + ψ)) ''
        Set.range (constantCochainMap K (ZMod 2))) : ℕ) : ℝ) =
      (min S.card (Fintype.card ι - S.card) : ℝ) := fun S ↦ by
    rw [hden S, Nat.cast_min, Nat.cast_sub (Finset.card_le_univ S)]
  rw [reducedCoboundaryCheeger_zero]
  congr 1; ext r
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨ϕ, hϕ, rfl⟩
    exact ⟨toFinset ϕ, by rwa [← hmem_iff, hright],
      by rw [← hnum (toFinset ϕ), ← hden_real (toFinset ϕ), hright]⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨ofFinset S, (hmem_iff S).mpr hS, by rw [hnum S, hden_real S]⟩

end GraphCut

end Papers.arxiv_1209_5091

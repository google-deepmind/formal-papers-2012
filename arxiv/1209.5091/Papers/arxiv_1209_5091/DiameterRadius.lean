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
import Mathlib.Algebra.Field.ZMod

/-!
# Simplicial Diameter, Radius, and Depth-Attaining Cochains

Simplicial vertex distance, geodesics, and complex diameter; exact characterization of the first
boundary Cheeger number $h_1(K) = 2 / \mathrm{diam}(K)$ under $H_1(K; \mathbb{Z}_2) = 0$; simplex
stars, top-simplex depth, depth-attaining cochains, and complex radius; linear non-intersecting
structure of depth-attaining cochains on non-branching complexes; and exact characterization of the
codimension-one coboundary Cheeger number $h^{m - 1}(K) = 1 / \mathrm{rad}(K)$.

## Main declarations

- **Simplicial distance, geodesics, diameter, and $h_1$ formula** (`Papers.arxiv_1209_5091`):
  `simplicialDist`, `IsGeodesic`, `boundaryCheeger_one_le_two_div_of_isGeodesic`, `simplicialDiam`,
  `even_chainHammingNorm_boundary_zero`, `exists_geodesic_attainsBoundaryCheeger_one`,
  `boundaryCheeger_one_eq_two_div_simplicialDiam`.
- **Simplex stars, depth, depth-attaining cochains, and radius** (`Papers.arxiv_1209_5091`):
  `simplexStar`, `simplexDepth`, `IsDepthAttainingCochain`,
  `coboundaryCheeger_le_one_div_of_isDepthAttainingCochain`,
  `coboundaryCheeger_pred_le_one_div_of_isDepthAttainingCochain`, `exists_isDepthAttainingCochain`,
  `simplicialRadius`.
- **Structure of depth-attaining cochains and $h^{m - 1}$ radius formula**
  (`Papers.arxiv_1209_5091`):
  `exists_chain_of_isDepthAttainingCochain`, `exists_chain_of_isDepthAttainingCochain_of_one_le`,
  `exists_depthAttaining_attainsCoboundaryCheeger_succ`,
  `exists_depthAttaining_attainsCoboundaryCheeger`,
  `coboundaryCheeger_eq_one_div_simplicialRadius_succ`,
  `coboundaryCheeger_pred_eq_one_div_simplicialRadius`.

## Source correspondence

- `Comb_Boundary_Cheeger_Inequality.tex` (`arXiv:1209.5091`),
  *A Cheeger-type inequality on simplicial complexes* by John Steenbergen, Caroline Klivans, and
  Sayan Mukherjee:
  - Section 2.5 (lines 237–262): simplicial distance $\mathrm{dist}(v_1, v_2)$, geodesics,
    $\mathrm{diam}(X)$, and Lemma 2.3 ($h_1 = 2 / \mathrm{diam}(X)$).
  - Section 2.5 (lines 264–299): simplex star $\mathrm{st}(s)$, $\mathrm{depth}(\sigma)$,
    depth-attaining cochains, $\mathrm{rad}(X)$, Lemma 2.4, and Lemma 2.5
    ($h^{m - 1} = 1 / \mathrm{rad}(X)$).

## Formalization Notes

None.
-/

public section

noncomputable section

universe u

namespace Papers.arxiv_1209_5091

open AbstractSimplicialComplex

/-! ### 0. Internal algebraic and mediant helpers -/

section Helpers

private theorem zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
private theorem zmod2_add_self : ∀ a : ZMod 2, a + a = 0 := by decide
private theorem zmod2_ne_zero_iff : ∀ a : ZMod 2, a ≠ 0 ↔ a = 1 := by decide
private theorem zmod2_eq_of_add_eq_zero : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
private theorem zmod2_cancel_double : ∀ a b c : ZMod 2, a + b + c = a + b + (a + c) + a := by
  decide

private theorem zmod2_fun_ext_support {α : Type*} {f g : α → ZMod 2}
    (h : Function.support f = Function.support g) : f = g := by
  ext x
  have hx := Set.ext_iff.mp h x
  simp only [Function.mem_support, zmod2_ne_zero_iff] at hx
  rcases zmod2_eq_zero_or_one (f x) with hf | hf <;>
    rcases zmod2_eq_zero_or_one (g x) with hg | hg
  · exact hf.trans hg.symm
  · exact (zero_ne_one (hf.symm.trans (hx.mpr hg))).elim
  · exact (zero_ne_one (hg.symm.trans (hx.mp hf))).elim
  · exact hf.trans hg.symm

private theorem zmod2_fun_eq_sum_filter {α : Type*} [Fintype α] [DecidableEq α] (ψ : α → ZMod 2) :
    ψ = ∑ s ∈ Finset.univ.filter (fun s ↦ ψ s ≠ 0), (Pi.single s (1 : ZMod 2) : α → ZMod 2) := by
  ext s; rw [Finset.sum_apply]
  rcases zmod2_eq_zero_or_one (ψ s) with h0 | h1
  · rw [h0]; symm
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    have hts : t ≠ s := fun h ↦ (Finset.mem_filter.mp ht).2 (h ▸ h0)
    simp [hts.symm]
  · have hs : s ∈ Finset.univ.filter (fun t ↦ ψ t ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ s, h1 ▸ one_ne_zero⟩
    rw [h1, Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [hts.symm]
    · intro hnot; exact (hnot hs).elim

private theorem exists_div_le_sum_div_sum {α : Type*} {s : Finset α} (hs : s.Nonempty)
    (a b : α → ℝ) (hb : ∀ i ∈ s, 0 < b i) :
    ∃ i ∈ s, a i / b i ≤ (∑ j ∈ s, a j) / (∑ j ∈ s, b j) := by
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image s (fun i ↦ a i / b i) hs
  refine ⟨i₀, hi₀, ?_⟩
  rw [le_div_iff₀ (Finset.sum_pos hb hs), Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj ↦ (le_div_iff₀ (hb j hj)).mp (hmin j hj)

private theorem finsupp_single_pair_support {α : Type*} [DecidableEq α] {u w : α} (hne : u ≠ w) :
    (Finsupp.single u (1 : ZMod 2) + Finsupp.single w 1).support = {u, w} := by
  ext x
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert,
    Finset.mem_singleton]
  by_cases hxu : u = x <;> by_cases hxw : w = x
  · exact (hne (hxu.trans hxw.symm)).elim
  · subst hxu; simp [hxw]
  · subst hxw; simp [hxu]
  · simp [hxu, hxw, ne_comm]

private theorem chainHammingNorm_single_pair {ι : Type u} {K : AbstractSimplicialComplex ι}
    {k : ℕ} {u w : K.RealizationCell k} (hne : u ≠ w) :
    chainHammingNorm (Finsupp.single u (1 : ZMod 2) + Finsupp.single w 1) = 2 := by
  classical
  rw [chainHammingNorm_def, finsupp_single_pair_support hne]
  exact Finset.card_pair hne

private theorem boundary_zero_single_one {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (e : K.RealizationCell 1) :
    TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 (Finsupp.single e 1) =
      Finsupp.single (e.face 0) 1 + Finsupp.single (e.face 1) 1 := by
  rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two]
  have hneg : (-1 : ZMod 2) = 1 := by decide
  simp [hneg]

private theorem prevChainHammingNorm_orderedOutBoundary_one {ι : Type u} [LinearOrder ι]
    {K : AbstractSimplicialComplex ι} (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1) :
    prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) 1 ϕ) =
      chainHammingNorm (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ) :=
  rfl

private theorem injective_snoc {α : Type*} {k : ℕ} {f : Fin k → α} {x : α}
    (hf : Function.Injective f) (hx : ∀ i : Fin k, x ≠ f i) :
    Function.Injective (Fin.snoc f x) := by
  intro i j
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j <;>
    intro hij
  · rfl
  · rw [Fin.snoc_last, Fin.snoc_castSucc] at hij; exact (hx j₀ hij).elim
  · rw [Fin.snoc_castSucc, Fin.snoc_last] at hij; exact (hx i₀ hij.symm).elim
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij; exact congrArg Fin.castSucc (hf hij)

end Helpers

/-! ### 1. Simplicial vertex distance, geodesics, and complex diameter -/

section DistanceAndDiameter

variable {ι : Type u} [LinearOrder ι]

/-- Simplicial distance $\mathrm{dist}(v_1, v_2)$ between two $0$-cells of $K$, defined as the
minimum Hamming norm among $1$-chains $\phi \in C_1(K; \mathbb{Z}_2)$ satisfying
$\partial_0 \phi = v_1 + v_2$ (taking value $0$ when $v_1 = v_2$ or when $v_1, v_2$ lie in
distinct connected components). -/
def simplicialDist (K : AbstractSimplicialComplex ι) (v₁ v₂ : K.RealizationCell 0) : ℕ :=
  sInf (chainHammingNorm '' {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1 |
    TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
      Finsupp.single v₁ 1 + Finsupp.single v₂ 1})

/-- Definitional equation for `simplicialDist`. -/
theorem simplicialDist_def (K : AbstractSimplicialComplex ι) (v₁ v₂ : K.RealizationCell 0) :
    simplicialDist K v₁ v₂ =
      sInf (chainHammingNorm '' {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1 |
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
          Finsupp.single v₁ 1 + Finsupp.single v₂ 1}) := by
  rfl

/-- Upper bound on `simplicialDist K v₁ v₂` from any $1$-chain whose boundary is $v_1 + v_2$. -/
theorem simplicialDist_le_of_boundary_eq {K : AbstractSimplicialComplex ι}
    {v₁ v₂ : K.RealizationCell 0} {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1}
    (hϕ : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
      Finsupp.single v₁ 1 + Finsupp.single v₂ 1) :
    simplicialDist K v₁ v₂ ≤ chainHammingNorm ϕ :=
  Nat.sInf_le ⟨ϕ, hϕ, rfl⟩

/-- The simplicial distance from any vertex to itself vanishes. -/
@[simp, grind =]
theorem simplicialDist_self (K : AbstractSimplicialComplex ι) (v : K.RealizationCell 0) :
    simplicialDist K v v = 0 := by
  refine Nat.le_zero.mp ?_
  have h0 : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0
      (0 : TauCeti.OrderedSimplicialChain K (ZMod 2) 1) =
      Finsupp.single v 1 + Finsupp.single v 1 := by
    rw [map_zero, ← Finsupp.single_add, zmod2_add_self, Finsupp.single_zero]
  simpa using simplicialDist_le_of_boundary_eq h0

/-- Symmetry of `simplicialDist`. -/
theorem simplicialDist_comm (K : AbstractSimplicialComplex ι) (v₁ v₂ : K.RealizationCell 0) :
    simplicialDist K v₁ v₂ = simplicialDist K v₂ v₁ := by
  simp only [simplicialDist_def, add_comm (Finsupp.single v₁ (1 : ZMod 2))]

/-- When no $1$-chain has boundary $v_1 + v_2$, `simplicialDist K v₁ v₂ = 0`. -/
theorem simplicialDist_eq_zero_of_not_exists {K : AbstractSimplicialComplex ι}
    {v₁ v₂ : K.RealizationCell 0}
    (h : ¬ ∃ ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1,
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
        Finsupp.single v₁ 1 + Finsupp.single v₂ 1) :
    simplicialDist K v₁ v₂ = 0 := by
  rw [simplicialDist_def]
  have hemp : (chainHammingNorm '' {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1 |
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
        Finsupp.single v₁ 1 + Finsupp.single v₂ 1}) = ∅ := by
    ext n; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨ϕ, hϕ, -⟩; exact h ⟨ϕ, hϕ⟩
  rw [hemp, Nat.sInf_empty]

/-- Strict positivity criterion for `simplicialDist`: `0 < simplicialDist K v₁ v₂` if and only if
$v_1 \neq v_2$ and $v_1, v_2$ are connected by a $1$-chain in $K$. -/
theorem simplicialDist_pos_iff {K : AbstractSimplicialComplex ι}
    {v₁ v₂ : K.RealizationCell 0} :
    0 < simplicialDist K v₁ v₂ ↔
      v₁ ≠ v₂ ∧ ∃ ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1,
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
          Finsupp.single v₁ 1 + Finsupp.single v₂ 1 := by
  constructor
  · intro hpos
    refine ⟨fun heq ↦ by simp [heq] at hpos, ?_⟩
    by_contra hne; rw [simplicialDist_eq_zero_of_not_exists hne] at hpos; exact lt_irrefl 0 hpos
  · rintro ⟨hv, ϕ₀, hϕ₀⟩
    rw [simplicialDist_def]
    obtain ⟨ϕ, hϕ, heq⟩ := Nat.sInf_mem (s := chainHammingNorm ''
      {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1 |
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
          Finsupp.single v₁ 1 + Finsupp.single v₂ 1}) ⟨chainHammingNorm ϕ₀, ϕ₀, hϕ₀, rfl⟩
    rw [Set.mem_ofPred_eq] at hϕ; rw [← heq]
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [chainHammingNorm_eq_zero_iff.mp h0, map_zero] at hϕ
    have hval := congrArg (fun c ↦ c v₁) hϕ; simp [hv] at hval

/-- Zero criterion for `simplicialDist`: `simplicialDist K v₁ v₂ = 0` if and only if $v_1 = v_2$ or
no $1$-chain in $K$ has boundary $v_1 + v_2$. -/
theorem simplicialDist_eq_zero_iff {K : AbstractSimplicialComplex ι}
    {v₁ v₂ : K.RealizationCell 0} :
    simplicialDist K v₁ v₂ = 0 ↔
      v₁ = v₂ ∨ ¬ ∃ ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1,
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
          Finsupp.single v₁ 1 + Finsupp.single v₂ 1 := by
  have hiff := not_congr (simplicialDist_pos_iff (K := K) (v₁ := v₁) (v₂ := v₂))
  rw [Nat.pos_iff_ne_zero, not_not] at hiff; rw [hiff]; tauto

/-- Predicate that a $1$-chain $\phi \in C_1(K; \mathbb{Z}_2)$ is a geodesic between distinct
$0$-cells $v_1 \neq v_2$: $\partial_0 \phi = v_1 + v_2$ and $\lVert\phi\rVert =
\mathrm{dist}(v_1, v_2)$. -/
def IsGeodesic (K : AbstractSimplicialComplex ι) (v₁ v₂ : K.RealizationCell 0)
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1) : Prop :=
  v₁ ≠ v₂ ∧
    TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
      Finsupp.single v₁ 1 + Finsupp.single v₂ 1 ∧
    chainHammingNorm ϕ = simplicialDist K v₁ v₂

/-- Definitional characterization of `IsGeodesic`. -/
theorem isGeodesic_def (K : AbstractSimplicialComplex ι) (v₁ v₂ : K.RealizationCell 0)
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1) :
    IsGeodesic K v₁ v₂ ϕ ↔
      v₁ ≠ v₂ ∧
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
          Finsupp.single v₁ 1 + Finsupp.single v₂ 1 ∧
        chainHammingNorm ϕ = simplicialDist K v₁ v₂ := by rfl

@[simp, grind =]
theorem isGeodesic_iff {K : AbstractSimplicialComplex ι} {v₁ v₂ : K.RealizationCell 0}
    {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1} :
    IsGeodesic K v₁ v₂ ϕ ↔
      v₁ ≠ v₂ ∧
        TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
          Finsupp.single v₁ 1 + Finsupp.single v₂ 1 ∧
        chainHammingNorm ϕ = simplicialDist K v₁ v₂ := by rfl

/-- Symmetry of `IsGeodesic` in its endpoint vertices. -/
theorem IsGeodesic.symm {K : AbstractSimplicialComplex ι} {v₁ v₂ : K.RealizationCell 0}
    {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1} (h : IsGeodesic K v₁ v₂ ϕ) :
    IsGeodesic K v₂ v₁ ϕ := by
  obtain ⟨hne, hb, hn⟩ := isGeodesic_iff.mp h
  exact isGeodesic_iff.mpr ⟨hne.symm, hb.trans (add_comm _ _), hn.trans (simplicialDist_comm _ _ _)⟩

/-- Every geodesic has strictly positive Hamming norm. -/
theorem IsGeodesic.chainHammingNorm_pos {K : AbstractSimplicialComplex ι}
    {v₁ v₂ : K.RealizationCell 0} {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1}
    (h : IsGeodesic K v₁ v₂ ϕ) : 0 < chainHammingNorm ϕ := by
  obtain ⟨hne, hb, hn⟩ := isGeodesic_iff.mp h; rw [hn]
  exact simplicialDist_pos_iff.mpr ⟨hne, ϕ, hb⟩

/-- Every geodesic lies outside the submodule of $1$-boundaries. -/
theorem IsGeodesic.notMem_range_boundary {K : AbstractSimplicialComplex ι}
    {v₁ v₂ : K.RealizationCell 0} {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1}
    (h : IsGeodesic K v₁ v₂ ϕ) :
    ϕ ∉ LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 1) := by
  obtain ⟨hne, hb, -⟩ := isGeodesic_iff.mp h
  intro hmem
  have hker : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ = 0 :=
    LinearMap.mem_ker.mp (K.boundary_le_ker_orderedOutBoundary (ZMod 2) 1 hmem)
  rw [hb] at hker; have hval := congrArg (fun c ↦ c v₁) hker; simp [hne] at hval

/-- Every geodesic minimizes Hamming norm across its entire $1$-boundary coset. -/
theorem IsGeodesic.chainCosetDist_eq {K : AbstractSimplicialComplex ι}
    {v₁ v₂ : K.RealizationCell 0} {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1}
    (h : IsGeodesic K v₁ v₂ ϕ) : chainCosetDist K 1 ϕ = chainHammingNorm ϕ := by
  obtain ⟨-, hb, hn⟩ := isGeodesic_iff.mp h
  refine le_antisymm (chainCosetDist_le_self K 1 ϕ) ?_
  rw [hn, chainCosetDist_def]
  refine le_csInf ⟨chainHammingNorm (ϕ + 0), 0, ⟨0, map_zero _⟩, rfl⟩ ?_
  rintro _ ⟨_, ⟨χ, rfl⟩, rfl⟩
  refine simplicialDist_le_of_boundary_eq ?_
  have hb0 : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0
      (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 1 χ) = 0 :=
    LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_boundary (ZMod 2) 0) χ
  rw [map_add, hb0, add_zero, hb]

/-- Whenever two distinct vertices $v_1 \neq v_2$ are connected by a $1$-chain, there exists a
geodesic between them. -/
theorem exists_isGeodesic_of_boundary_eq {K : AbstractSimplicialComplex ι}
    {v₁ v₂ : K.RealizationCell 0} (hv : v₁ ≠ v₂)
    (hex : ∃ ψ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1,
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ψ =
        Finsupp.single v₁ 1 + Finsupp.single v₂ 1) :
    ∃ ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1, IsGeodesic K v₁ v₂ ϕ := by
  obtain ⟨ψ₀, hψ₀⟩ := hex
  obtain ⟨ϕ, hϕ, hnorm⟩ := Nat.sInf_mem (s := chainHammingNorm ''
    {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1 |
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ =
        Finsupp.single v₁ 1 + Finsupp.single v₂ 1}) ⟨chainHammingNorm ψ₀, ψ₀, hψ₀, rfl⟩
  exact ⟨ϕ, isGeodesic_iff.mpr ⟨hv, hϕ, hnorm⟩⟩

/-- For any geodesic $\phi$ between distinct vertices in $K$, the first boundary Cheeger number
satisfies $h_1(K) \le 2 / \lVert\phi\rVert$. -/
theorem boundaryCheeger_one_le_two_div_of_isGeodesic {K : AbstractSimplicialComplex ι}
    {v₁ v₂ : K.RealizationCell 0} {ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1}
    (h : IsGeodesic K v₁ v₂ ϕ) :
    boundaryCheeger K 1 ≤ 2 / (chainHammingNorm ϕ : ℝ) := by
  have hle := boundaryCheeger_le_quotient h.notMem_range_boundary
  obtain ⟨hne, hb, -⟩ := isGeodesic_iff.mp h
  rw [prevChainHammingNorm_orderedOutBoundary_one, hb, chainHammingNorm_single_pair hne,
    h.chainCosetDist_eq] at hle
  simpa using hle

/-- Diameter $\mathrm{diam}(K) = \sup_{v_1, v_2 \in \mathcal{C}_0(K)} \mathrm{dist}(v_1, v_2)$ of an
abstract simplicial complex $K$. -/
def simplicialDiam (K : AbstractSimplicialComplex ι) : ℕ :=
  sSup (Set.range fun p : K.RealizationCell 0 × K.RealizationCell 0 ↦ simplicialDist K p.1 p.2)

/-- Definitional equation for `simplicialDiam`. -/
theorem simplicialDiam_def (K : AbstractSimplicialComplex ι) :
    simplicialDiam K =
      sSup (Set.range fun p : K.RealizationCell 0 × K.RealizationCell 0 ↦
        simplicialDist K p.1 p.2) := by rfl

/-- On a simplicial complex with finitely many faces, every pairwise vertex distance is bounded
above by `simplicialDiam K`. -/
theorem simplicialDist_le_simplicialDiam {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] (v₁ v₂ : K.RealizationCell 0) :
    simplicialDist K v₁ v₂ ≤ simplicialDiam K := by
  rw [simplicialDiam_def]; exact le_csSup (Set.toFinite _).bddAbove ⟨(v₁, v₂), rfl⟩

/-- Every simplicial $m$-complex with $1 \le m$ has strictly positive diameter, and its diameter is
attained by a geodesic. -/
theorem exists_isGeodesic_chainHammingNorm_eq_simplicialDiam {K : AbstractSimplicialComplex ι}
    {m : ℕ} (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m) :
    ∃ (v₁ v₂ : K.RealizationCell 0) (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1),
      IsGeodesic K v₁ v₂ ϕ ∧ chainHammingNorm ϕ = simplicialDiam K := by
  have _ : Finite (TauCeti.SetLike.Face K) := hK.finite_face
  obtain ⟨σ⟩ := hK.2.1
  obtain ⟨s, hsσ, hscard⟩ := Finset.exists_subset_card_eq (s := σ.1.1) (n := 2)
    (by have := σ.2; omega)
  have hsK : s ∈ K := (K.isRelLowerSet_faces σ.1.2).2 hsσ (Finset.card_pos.mp (by omega))
  let e : K.RealizationCell 1 := ⟨⟨s, hsK⟩, hscard⟩
  have hface_ne : e.face 0 ≠ e.face 1 := fun h ↦
    (by decide : (0 : Fin 2) ≠ 1) (e.face_injective h)
  have hpos_edge : 0 < simplicialDist K (e.face 0) (e.face 1) :=
    simplicialDist_pos_iff.mpr ⟨hface_ne, Finsupp.single e 1, boundary_zero_single_one e⟩
  let R := Set.range fun p : K.RealizationCell 0 × K.RealizationCell 0 ↦ simplicialDist K p.1 p.2
  obtain ⟨⟨v₁, v₂⟩, hv⟩ :=
    Set.Nonempty.csSup_mem (s := R) ⟨_, (e.face 0, e.face 1), rfl⟩ (Set.toFinite R)
  dsimp only at hv
  have hpos_diam : 0 < simplicialDist K v₁ v₂ :=
    lt_of_lt_of_le hpos_edge (hv ▸ simplicialDist_le_simplicialDiam (e.face 0) (e.face 1))
  obtain ⟨hv_ne, hex⟩ := simplicialDist_pos_iff.mp hpos_diam
  obtain ⟨ϕ, hgeo⟩ := exists_isGeodesic_of_boundary_eq hv_ne hex
  exact ⟨v₁, v₂, ϕ, hgeo, (isGeodesic_iff.mp hgeo).2.2.trans hv⟩

/-- Every simplicial $m$-complex with $1 \le m$ has strictly positive simplicial diameter. -/
theorem simplicialDiam_pos_of_isSimplicialMComplex {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m) :
    0 < simplicialDiam K := by
  obtain ⟨_, _, ϕ, hgeo, heq⟩ := exists_isGeodesic_chainHammingNorm_eq_simplicialDiam hm hK
  exact heq ▸ hgeo.chainHammingNorm_pos

end DistanceAndDiameter

/-! ### 2. Geodesic attainment of $h_1$ and diameter formula -/

section DiameterCheeger

variable {ι : Type u} [LinearOrder ι]

private def ReachableRel (K : AbstractSimplicialComplex ι) (u w : K.RealizationCell 0) : Prop :=
  ∃ γ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1,
    TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 γ =
      Finsupp.single u 1 + Finsupp.single w 1

private theorem ReachableRel.refl {K : AbstractSimplicialComplex ι} (u : K.RealizationCell 0) :
    ReachableRel K u u :=
  ⟨0, by rw [map_zero, ← Finsupp.single_add, zmod2_add_self, Finsupp.single_zero]⟩

private theorem ReachableRel.symm {K : AbstractSimplicialComplex ι}
    {u w : K.RealizationCell 0} (h : ReachableRel K u w) : ReachableRel K w u := by
  obtain ⟨γ, hγ⟩ := h; exact ⟨γ, hγ.trans (add_comm _ _)⟩

private theorem ReachableRel.trans {K : AbstractSimplicialComplex ι}
    {u x w : K.RealizationCell 0} (h₁ : ReachableRel K u x) (h₂ : ReachableRel K x w) :
    ReachableRel K u w := by
  obtain ⟨γ₁, hγ₁⟩ := h₁; obtain ⟨γ₂, hγ₂⟩ := h₂
  refine ⟨γ₁ + γ₂, ?_⟩
  rw [map_add, hγ₁, hγ₂]
  ext v; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> decide

private theorem even_card_filter_reachableRel_boundary_zero {K : AbstractSimplicialComplex ι}
    (u₀ : K.RealizationCell 0) [DecidablePred (ReachableRel K u₀)]
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1) :
    Even (((TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ).support.filter
      (ReachableRel K u₀)).card) := by
  let aug : TauCeti.OrderedSimplicialChain K (ZMod 2) 0 →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) fun v ↦ if ReachableRel K u₀ v then (1 : ZMod 2) else 0
  have haug_zero : ∀ ψ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1,
      aug (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ψ) = 0 := fun ψ ↦ by
    induction ψ using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single e a =>
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · simp
      · rw [boundary_zero_single_one, map_add]
        have he : ReachableRel K (e.face 0) (e.face 1) :=
          ⟨Finsupp.single e 1, boundary_zero_single_one e⟩
        have hiff : ReachableRel K u₀ (e.face 0) ↔ ReachableRel K u₀ (e.face 1) :=
          ⟨fun h ↦ h.trans he, fun h ↦ h.trans he.symm⟩
        simp only [aug, Finsupp.linearCombination_single, one_smul]
        split_ifs with h0 h1 h2
        · exact zmod2_add_self 1
        · exact (h1 (hiff.mp h0)).elim
        · exact (h0 (hiff.mpr h2)).elim
        · rfl
  have haug_card : ∀ c : TauCeti.OrderedSimplicialChain K (ZMod 2) 0,
      aug c = ((c.support.filter (ReachableRel K u₀)).card : ZMod 2) := fun c ↦ by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    have hcongr : (∑ v ∈ c.support, c v • (if ReachableRel K u₀ v then (1 : ZMod 2) else 0)) =
        ∑ v ∈ c.support, (if ReachableRel K u₀ v then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun v hv ↦ by
        rw [(zmod2_ne_zero_iff _).mp (Finsupp.mem_support_iff.mp hv), one_smul]
    rw [hcongr, Finset.sum_boole]
  rw [← ZMod.natCast_eq_zero_iff_even, ← haug_card, haug_zero]

private theorem exists_pairing_of_even_classes {K : AbstractSimplicialComplex ι}
    [∀ u, DecidablePred (ReachableRel K u)] (S : Finset (K.RealizationCell 0))
    (heven : ∀ u₀, Even ((S.filter (ReachableRel K u₀)).card)) :
    ∃ (q : ℕ) (u w : Fin q → K.RealizationCell 0),
      S.card = 2 * q ∧ (∀ i, u i ≠ w i ∧ ReachableRel K (u i) (w i)) ∧
      (∑ i : Fin q, (Finsupp.single (u i) (1 : ZMod 2) + Finsupp.single (w i) 1)) =
        ∑ v ∈ S, Finsupp.single v 1 := by
  generalize hn : S.card = n
  induction n using Nat.strongRecOn generalizing S with
  | ind n ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨a, ha⟩ := hS
      have haC : a ∈ S.filter (ReachableRel K a) := Finset.mem_filter.mpr ⟨ha, ReachableRel.refl a⟩
      have hpos : 0 < (S.filter (ReachableRel K a)).card := Finset.card_pos.mpr ⟨a, haC⟩
      have h1lt : 1 < (S.filter (ReachableRel K a)).card := by
        obtain ⟨k, hk⟩ := heven a; rw [hk] at hpos ⊢; omega
      obtain ⟨b, hbC, hba⟩ := Finset.exists_mem_ne h1lt a
      obtain ⟨hbS, hab⟩ := Finset.mem_filter.mp hbC
      let S' := (S.erase b).erase a
      have ha_erase : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hba.symm, ha⟩
      have hcard_S' : S'.card + 2 = n := by
        dsimp [S']; rw [Finset.card_erase_of_mem ha_erase, Finset.card_erase_of_mem hbS]
        have hsub : {a, b} ⊆ S := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hxb
          · exact ha
          · exact (Finset.mem_singleton.mp hxb) ▸ hbS
        have h2 := (Finset.card_pair hba.symm).symm.trans_le (Finset.card_le_card hsub)
        omega
      have heven' : ∀ u₀, Even ((S'.filter (ReachableRel K u₀)).card) := fun u₀ ↦ by
        by_cases hu₀ : ReachableRel K u₀ a
        · have hbu₀ : ReachableRel K u₀ b := hu₀.trans hab
          have hf_eq : S'.filter (ReachableRel K u₀) =
              ((S.filter (ReachableRel K u₀)).erase b).erase a := by
            ext x; simp [S', Finset.mem_erase, Finset.mem_filter]; tauto
          have haF : a ∈ (S.filter (ReachableRel K u₀)).erase b :=
            Finset.mem_erase.mpr ⟨hba.symm, Finset.mem_filter.mpr ⟨ha, hu₀⟩⟩
          have hbF : b ∈ S.filter (ReachableRel K u₀) := Finset.mem_filter.mpr ⟨hbS, hbu₀⟩
          rw [hf_eq, Finset.card_erase_of_mem haF, Finset.card_erase_of_mem hbF]
          obtain ⟨k, hk⟩ := heven u₀
          have hsub : {a, b} ⊆ S.filter (ReachableRel K u₀) := fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | hxb
            · exact Finset.mem_filter.mpr ⟨ha, hu₀⟩
            · exact (Finset.mem_singleton.mp hxb) ▸ hbF
          have h2 := (Finset.card_pair hba.symm).symm.trans_le (Finset.card_le_card hsub)
          exact ⟨k - 1, by omega⟩
        · have hbu₀ : ¬ ReachableRel K u₀ b := fun h ↦ hu₀ (h.trans hab.symm)
          have hf_eq : S'.filter (ReachableRel K u₀) = S.filter (ReachableRel K u₀) := by
            ext x; simp only [S', Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, _, hxS⟩, hrel⟩ ↦ ⟨hxS, hrel⟩,
              fun ⟨hxS, hrel⟩ ↦ ⟨⟨fun hxa ↦ hu₀ (hxa ▸ hrel),
                fun hxb ↦ hbu₀ (hxb ▸ hrel), hxS⟩, hrel⟩⟩
          rw [hf_eq]; exact heven u₀
      obtain ⟨q', u', w', hcard', hrel', hsum'⟩ := ih S'.card (by omega) S' heven' rfl
      refine ⟨q' + 1, Fin.cons a u', Fin.cons b w', by omega, Fin.cases ⟨hba.symm, hab⟩ hrel', ?_⟩
      rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hsum']
      have h1 : ∑ v ∈ S.erase b, Finsupp.single v (1 : ZMod 2) =
          Finsupp.single a 1 + ∑ v ∈ S', Finsupp.single v 1 :=
        (Finset.add_sum_erase (S.erase b) (fun v ↦ Finsupp.single v (1 : ZMod 2)) ha_erase).symm
      have h2 : ∑ v ∈ S, Finsupp.single v (1 : ZMod 2) =
          Finsupp.single b 1 + ∑ v ∈ S.erase b, Finsupp.single v 1 :=
        (Finset.add_sum_erase S (fun v ↦ Finsupp.single v (1 : ZMod 2)) hbS).symm
      rw [h2, h1]; abel
    · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
      simp only [Finset.card_empty] at hn; subst hn
      exact ⟨0, Fin.elim0, Fin.elim0, rfl, fun i ↦ i.elim0, by simp⟩

private theorem sum_support_single_zmod2 {α : Type*} (c : α →₀ ZMod 2) :
    ∑ v ∈ c.support, Finsupp.single v (1 : ZMod 2) = c := by
  classical
  ext v; rw [Finsupp.finsetSum_apply]
  rcases zmod2_eq_zero_or_one (c v) with h0 | h1
  · rw [h0]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxv : x ≠ v := fun h ↦ (Finsupp.mem_support_iff.mp hx) (h ▸ h0)
    simp [hxv]
  · rw [h1, Finset.sum_eq_single v]
    · simp
    · intro x _ hxv; simp [hxv]
    · intro hv; exact (hv (Finsupp.mem_support_iff.mpr (by simp [h1]))).elim

/-- Over $\mathbb{Z}_2$, the boundary $\partial_0 \phi$ of every ordered $1$-chain $\phi$ has even
Hamming norm. -/
theorem even_chainHammingNorm_boundary_zero {K : AbstractSimplicialComplex ι}
    (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1) :
    Even (chainHammingNorm (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ)) := by
  classical
  obtain ⟨q, -, -, hcard, -, -⟩ := exists_pairing_of_even_classes
    (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ).support
    (fun u₀ ↦ even_card_filter_reachableRel_boundary_zero u₀ ϕ)
  rw [chainHammingNorm_def, hcard]
  exact ⟨q, by omega⟩

/-- On a simplicial $m$-complex $K$ with $1 \le m$ and $H_1(K; \mathbb{Z}_2) = 0$, the first
boundary Cheeger number $h_1(K)$ is attained by a geodesic. -/
theorem exists_geodesic_attainsBoundaryCheeger_one {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m)
    (hH : Subsingleton (K.SimplicialHomology (ZMod 2) 1)) :
    ∃ (v₁ v₂ : K.RealizationCell 0) (ϕ : TauCeti.OrderedSimplicialChain K (ZMod 2) 1),
      IsGeodesic K v₁ v₂ ϕ ∧ AttainsBoundaryCheeger K 1 ϕ := by
  have _ : Finite (TauCeti.SetLike.Face K) := hK.finite_face
  obtain ⟨ϕ, hϕ_not, hϕ_coset, hϕ_val⟩ := exists_attainsBoundaryCheeger
    (range_boundary_one_ne_top_of_isSimplicialMComplex (ZMod 2) hm hK)
  obtain ⟨q, u, w, hcard, hrel, hsum⟩ := by
    classical
    exact exists_pairing_of_even_classes
      (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ).support
      (fun u₀ ↦ even_card_filter_reachableRel_boundary_zero u₀ ϕ)
  rw [sum_support_single_zmod2] at hsum
  have hq_pos : 0 < q := by
    refine Nat.pos_of_ne_zero fun hq0 ↦ ?_
    have hb0 : K.orderedOutBoundary (ZMod 2) 1 ϕ = 0 := by
      change TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ = 0
      rw [← chainHammingNorm_eq_zero_iff, chainHammingNorm_def, hcard, hq0, mul_zero]
    have hker := (subsingleton_simplicialHomology_iff K (ZMod 2) 1).mp hH
    exact hϕ_not (hker ▸ LinearMap.mem_ker.mpr hb0)
  choose ψ hψ using fun i : Fin q ↦ exists_isGeodesic_of_boundary_eq (hrel i).1 (hrel i).2
  have hbdy_sum : TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 (∑ i : Fin q, ψ i) =
      TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 ϕ := by
    rw [map_sum, ← hsum]
    exact Finset.sum_congr rfl fun i _ ↦ (isGeodesic_iff.mp (hψ i)).2.1
  have hnorm_le : chainHammingNorm ϕ ≤ ∑ i : Fin q, chainHammingNorm (ψ i) := by
    have hcoset_eq := chainCosetDist_eq_sInf_orderedOutBoundary_eq hH ϕ
    have hle1 : chainHammingNorm ϕ ≤ chainHammingNorm (∑ i : Fin q, ψ i) := by
      rw [hϕ_coset, hcoset_eq]
      exact Nat.sInf_le ⟨∑ i : Fin q, ψ i, hbdy_sum, rfl⟩
    exact hle1.trans (chainHammingNorm_sum_le Finset.univ ψ)
  have hϕ_pos : 0 < chainHammingNorm ϕ := by
    rw [hϕ_coset]
    exact (chainCosetDist_pos_iff K 1 ϕ).mpr hϕ_not
  have huniv_ne : (Finset.univ : Finset (Fin q)).Nonempty :=
    let _ : Nonempty (Fin q) := ⟨⟨0, hq_pos⟩⟩
    Finset.univ_nonempty
  obtain ⟨i₀, -, hmed⟩ := exists_div_le_sum_div_sum huniv_ne (fun _ ↦ (2 : ℝ))
    (fun i ↦ (chainHammingNorm (ψ i) : ℝ))
    (fun i _ ↦ Nat.cast_pos.mpr (hψ i).chainHammingNorm_pos)
  have hmed' : 2 / (chainHammingNorm (ψ i₀) : ℝ) ≤ boundaryCheeger K 1 := by
    refine hmed.trans ?_
    have hnum_eq : (∑ _ : Fin q, (2 : ℝ)) =
        (prevChainHammingNorm (K.orderedOutBoundary (ZMod 2) 1 ϕ) : ℝ) := by
      rw [prevChainHammingNorm_orderedOutBoundary_one, chainHammingNorm_def, hcard]
      simp [mul_comm]
    rw [hnum_eq, hϕ_val]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hϕ_pos)
      (by exact_mod_cast hnorm_le)
  have heq_cheeger : boundaryCheeger K 1 = 2 / (chainHammingNorm (ψ i₀) : ℝ) :=
    le_antisymm (boundaryCheeger_one_le_two_div_of_isGeodesic (hψ i₀)) hmed'
  refine ⟨u i₀, w i₀, ψ i₀, hψ i₀,
    attainsBoundaryCheeger_iff.mpr ⟨(hψ i₀).notMem_range_boundary,
      (hψ i₀).chainCosetDist_eq.symm, ?_⟩⟩
  obtain ⟨hne0, hb0, -⟩ := isGeodesic_iff.mp (hψ i₀)
  rw [prevChainHammingNorm_orderedOutBoundary_one, hb0, chainHammingNorm_single_pair hne0]
  simpa using heq_cheeger

/-- **Lemma 2.3** (label: `diam`, `Comb_Boundary_Cheeger_Inequality.tex`, lines 246–249): on a
simplicial $m$-complex $K$ with $1 \le m$ and $H_1(K; \mathbb{Z}_2) = 0$, the first boundary Cheeger
number equals $2 / \mathrm{diam}(K)$. -/
theorem boundaryCheeger_one_eq_two_div_simplicialDiam {K : AbstractSimplicialComplex ι} {m : ℕ}
    (hm : 1 ≤ m) (hK : IsSimplicialMComplex K m)
    (hH : Subsingleton (K.SimplicialHomology (ZMod 2) 1)) :
    boundaryCheeger K 1 = 2 / (simplicialDiam K : ℝ) := by
  have _ : Finite (TauCeti.SetLike.Face K) := hK.finite_face
  obtain ⟨_, _, ψmax, hgeomax, hmax_eq⟩ :=
    exists_isGeodesic_chainHammingNorm_eq_simplicialDiam hm hK
  have hupper : boundaryCheeger K 1 ≤ 2 / (simplicialDiam K : ℝ) := by
    rw [← hmax_eq]
    exact boundaryCheeger_one_le_two_div_of_isGeodesic hgeomax
  obtain ⟨v₁, v₂, ϕ, hgeo, hatt⟩ := exists_geodesic_attainsBoundaryCheeger_one hm hK hH
  obtain ⟨hne, hb, hn⟩ := isGeodesic_iff.mp hgeo
  have hatt' := (attainsBoundaryCheeger_iff.mp hatt).2.2
  rw [prevChainHammingNorm_orderedOutBoundary_one, hb, chainHammingNorm_single_pair hne] at hatt'
  have hle_diam : chainHammingNorm ϕ ≤ simplicialDiam K := by
    rw [hn]
    exact simplicialDist_le_simplicialDiam v₁ v₂
  have hlower : 2 / (simplicialDiam K : ℝ) ≤ boundaryCheeger K 1 := by
    rw [hatt']
    exact div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.mpr hgeo.chainHammingNorm_pos) (by exact_mod_cast hle_diam)
  exact le_antisymm hupper hlower

end DiameterCheeger

/-! ### 3. Simplex star, depth, depth-attaining cochains, and radius -/

section DepthAndRadius

variable {ι : Type u}

/-- Coface star $\mathrm{st}(s)$ of a $k$-cell $s$ in $K$: the set of $(k + 1)$-cells of $K$
containing $s$ as a codimension-one face. -/
def simplexStar (K : AbstractSimplicialComplex ι) {k : ℕ} (s : K.RealizationCell k) :
    Set (K.RealizationCell (k + 1)) :=
  {σ | s.1.1 ⊆ σ.1.1}

/-- Definitional equation for `simplexStar`. -/
theorem simplexStar_def (K : AbstractSimplicialComplex ι) {k : ℕ} (s : K.RealizationCell k) :
    simplexStar K s = {σ | s.1.1 ⊆ σ.1.1} := by rfl

@[simp, grind =]
theorem mem_simplexStar_iff {K : AbstractSimplicialComplex ι} {k : ℕ}
    {s : K.RealizationCell k} {σ : K.RealizationCell (k + 1)} :
    σ ∈ simplexStar K s ↔ s.1.1 ⊆ σ.1.1 := by rfl

/-- Cardinality of `simplexStar K s` equals `cofaceCount K s`. -/
theorem ncard_simplexStar_eq_cofaceCount (K : AbstractSimplicialComplex ι) {k : ℕ}
    (s : K.RealizationCell k) : (simplexStar K s).ncard = cofaceCount K s := by
  rw [simplexStar_def, cofaceCount_def]

variable [LinearOrder ι]

/-- On an ordered vertex set, $\sigma \in \mathrm{st}(s)$ if and only if $s = \partial_j \sigma$ for
some face index $j$. -/
theorem mem_simplexStar_iff_exists_face {K : AbstractSimplicialComplex ι} {k : ℕ}
    {s : K.RealizationCell k} {σ : K.RealizationCell (k + 1)} :
    σ ∈ simplexStar K s ↔ ∃ j : Fin (k + 2), σ.face j = s :=
  (σ.exists_face_eq_iff_subset s).symm

/-- Depth $\mathrm{depth}(\sigma)$ of an $m$-cell $\sigma$ in $K$: for $m = q + 1$, the minimum
Hamming norm among $q$-cochains $\phi \in C^q(K; \mathbb{Z}_2)$ satisfying
$\delta^q \phi = \mathbf{1}_{\{\sigma\}}$ (and $0$ in degree $0$ or when no such cochain exists). -/
def simplexDepth (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] :
    (m : ℕ) → K.RealizationCell m → ℕ
  | 0, _ => 0
  | q + 1, σ =>
    sInf (cochainHammingNorm '' {ϕ : SimplicialCochain K (ZMod 2) q |
      coboundaryMap K (ZMod 2) q ϕ = Pi.single σ 1})

/-- Definitional equation for `simplexDepth`. -/
theorem simplexDepth_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (m : ℕ) (σ : K.RealizationCell m) :
    simplexDepth K m σ =
      match m, σ with
      | 0, _ => 0
      | q + 1, σ =>
        sInf (cochainHammingNorm '' {ϕ : SimplicialCochain K (ZMod 2) q |
          coboundaryMap K (ZMod 2) q ϕ = Pi.single σ 1}) := by cases m <;> rfl

@[simp, grind =]
theorem simplexDepth_zero (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (σ : K.RealizationCell 0) :
    simplexDepth K 0 σ = 0 := by rfl

/-- Explicit formula for `simplexDepth` in positive degree $q + 1$. -/
theorem simplexDepth_succ (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (q : ℕ) (σ : K.RealizationCell (q + 1)) :
    simplexDepth K (q + 1) σ =
      sInf (cochainHammingNorm '' {ϕ : SimplicialCochain K (ZMod 2) q |
        coboundaryMap K (ZMod 2) q ϕ = Pi.single σ 1}) := by rfl

/-- Upper bound on `simplexDepth K (q + 1) σ` from any $q$-cochain whose coboundary is
`Pi.single σ 1`. -/
theorem simplexDepth_le_of_coboundaryMap_eq {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {ϕ : SimplicialCochain K (ZMod 2) q}
    (hϕ : coboundaryMap K (ZMod 2) q ϕ = Pi.single σ 1) :
    simplexDepth K (q + 1) σ ≤ cochainHammingNorm ϕ :=
  Nat.sInf_le ⟨ϕ, hϕ, rfl⟩

/-- Predicate that an $(m - 1)$-cochain $\phi \in C^{m - 1}(K; \mathbb{Z}_2)$ is a depth-attaining
cochain for an $m$-cell $\sigma$: in positive degree $m = q + 1$,
$\delta^q \phi = \mathbf{1}_{\{\sigma\}}$ and $\lVert\phi\rVert = \mathrm{depth}(\sigma)$ (and
`False` in degree $0$). -/
def IsDepthAttainingCochain (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] :
    (m : ℕ) → K.RealizationCell m → SimplicialCochain K (ZMod 2) (m - 1) → Prop
  | 0, _, _ => False
  | q + 1, σ, ϕ =>
    coboundaryMap K (ZMod 2) q ϕ = Pi.single σ 1 ∧
      cochainHammingNorm ϕ = simplexDepth K (q + 1) σ

/-- Definitional characterization of `IsDepthAttainingCochain`. -/
theorem isDepthAttainingCochain_def (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (m : ℕ)
    (σ : K.RealizationCell m) (ϕ : SimplicialCochain K (ZMod 2) (m - 1)) :
    IsDepthAttainingCochain K m σ ϕ ↔
      match m, σ, ϕ with
      | 0, _, _ => False
      | q + 1, σ, ϕ =>
        coboundaryMap K (ZMod 2) q ϕ = Pi.single σ 1 ∧
          cochainHammingNorm ϕ = simplexDepth K (q + 1) σ := by cases m <;> rfl

@[simp]
theorem not_isDepthAttainingCochain_zero {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)]
    (σ : K.RealizationCell 0) (ϕ : SimplicialCochain K (ZMod 2) 0) :
    ¬ IsDepthAttainingCochain K 0 σ ϕ := by rw [isDepthAttainingCochain_def]; exact id

@[simp, grind =]
theorem isDepthAttainingCochain_succ_iff {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {ϕ : SimplicialCochain K (ZMod 2) q} :
    IsDepthAttainingCochain K (q + 1) σ ϕ ↔
      coboundaryMap K (ZMod 2) q ϕ = Pi.single σ 1 ∧
        cochainHammingNorm ϕ = simplexDepth K (q + 1) σ := by rfl

/-- Every depth-attaining cochain forces $1 \le m$. -/
theorem IsDepthAttainingCochain.one_le {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    {σ : K.RealizationCell m} {ϕ : SimplicialCochain K (ZMod 2) (m - 1)}
    (h : IsDepthAttainingCochain K m σ ϕ) : 1 ≤ m := by
  cases m with
  | zero => exact (not_isDepthAttainingCochain_zero σ ϕ h).elim
  | succ q => omega

private theorem notMem_range_inCoboundaryMap_succ {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {ϕ : SimplicialCochain K (ZMod 2) q}
    (h : IsDepthAttainingCochain K (q + 1) σ ϕ) :
    ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) q) := by
  obtain ⟨hδ, -⟩ := isDepthAttainingCochain_succ_iff.mp h
  intro hmem
  have hker : coboundaryMap K (ZMod 2) q ϕ = 0 :=
    LinearMap.mem_ker.mp (range_inCoboundaryMap_le_ker_coboundaryMap K (ZMod 2) q hmem)
  rw [hδ] at hker; have hval := congrFun hker σ; simp at hval

/-- Every depth-attaining cochain lies outside the submodule of incoming $(m - 1)$-coboundaries. -/
theorem IsDepthAttainingCochain.notMem_range_inCoboundaryMap {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)]
    {m : ℕ} {σ : K.RealizationCell m} {ϕ : SimplicialCochain K (ZMod 2) (m - 1)}
    (h : IsDepthAttainingCochain K m σ ϕ) :
    ϕ ∉ LinearMap.range (inCoboundaryMap K (ZMod 2) (m - 1)) := by
  cases m with
  | zero => exact (not_isDepthAttainingCochain_zero σ ϕ h).elim
  | succ q => exact notMem_range_inCoboundaryMap_succ h

private theorem cochainCosetDist_eq_succ {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {ϕ : SimplicialCochain K (ZMod 2) q}
    (h : IsDepthAttainingCochain K (q + 1) σ ϕ) :
    cochainCosetDist K q ϕ = cochainHammingNorm ϕ := by
  obtain ⟨hδ, hnorm⟩ := isDepthAttainingCochain_succ_iff.mp h
  refine le_antisymm (cochainCosetDist_le_self K q ϕ) ?_
  rw [hnorm, cochainCosetDist_def]
  refine le_csInf ⟨cochainHammingNorm (ϕ + 0), 0, ⟨0, map_zero _⟩, rfl⟩ ?_
  rintro _ ⟨_, ⟨χ, rfl⟩, rfl⟩
  refine simplexDepth_le_of_coboundaryMap_eq ?_
  have hker : coboundaryMap K (ZMod 2) q (inCoboundaryMap K (ZMod 2) q χ) = 0 :=
    LinearMap.congr_fun (coboundaryMap_comp_inCoboundaryMap K (ZMod 2) q) χ
  rw [map_add, hker, add_zero, hδ]

/-- Every depth-attaining cochain minimizes Hamming norm across its incoming coboundary coset. -/
theorem IsDepthAttainingCochain.cochainCosetDist_eq {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)]
    {m : ℕ} {σ : K.RealizationCell m} {ϕ : SimplicialCochain K (ZMod 2) (m - 1)}
    (h : IsDepthAttainingCochain K m σ ϕ) :
    cochainCosetDist K (m - 1) ϕ = cochainHammingNorm ϕ := by
  cases m with
  | zero => exact (not_isDepthAttainingCochain_zero σ ϕ h).elim
  | succ q => exact cochainCosetDist_eq_succ h

/-- On a finite simplicial complex, every depth-attaining cochain has strictly positive Hamming
norm. -/
theorem IsDepthAttainingCochain.cochainHammingNorm_pos {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} {σ : K.RealizationCell m}
    {ϕ : SimplicialCochain K (ZMod 2) (m - 1)} (h : IsDepthAttainingCochain K m σ ϕ) :
    0 < cochainHammingNorm ϕ := by
  rw [← h.cochainCosetDist_eq]
  exact (cochainCosetDist_pos_iff K (m - 1) ϕ).mpr h.notMem_range_inCoboundaryMap

private theorem cochainHammingNorm_pi_single_one {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {k : ℕ} (σ : K.RealizationCell k) :
    cochainHammingNorm (Pi.single σ (1 : ZMod 2) : SimplicialCochain K (ZMod 2) k) = 1 := by
  rw [cochainHammingNorm_def]
  have hsupp : Function.support (Pi.single σ (1 : ZMod 2) : SimplicialCochain K (ZMod 2) k) =
      {σ} := by ext τ; simp
  rw [hsupp, Set.ncard_singleton]

/-- For any depth-attaining cochain $\phi \in C^q(K; \mathbb{Z}_2)$ of a $(q + 1)$-cell $\sigma$,
`coboundaryCheeger K q ≤ 1 / cochainHammingNorm ϕ`. -/
theorem coboundaryCheeger_le_one_div_of_isDepthAttainingCochain
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {ϕ : SimplicialCochain K (ZMod 2) q}
    (h : IsDepthAttainingCochain K (q + 1) σ ϕ) :
    coboundaryCheeger K q ≤ 1 / (cochainHammingNorm ϕ : ℝ) := by
  have hle := coboundaryCheeger_le_quotient (notMem_range_inCoboundaryMap_succ h)
  rw [(isDepthAttainingCochain_succ_iff.mp h).1, cochainHammingNorm_pi_single_one σ,
    cochainCosetDist_eq_succ h] at hle
  simpa using hle

/-- For any depth-attaining cochain $\phi$ of an $m$-cell $\sigma$ in $K$, the $(m - 1)$-th
coboundary Cheeger number satisfies $h^{m - 1}(K) \le 1 / \lVert\phi\rVert$. -/
theorem coboundaryCheeger_pred_le_one_div_of_isDepthAttainingCochain
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    {σ : K.RealizationCell m} {ϕ : SimplicialCochain K (ZMod 2) (m - 1)}
    (h : IsDepthAttainingCochain K m σ ϕ) :
    coboundaryCheeger K (m - 1) ≤ 1 / (cochainHammingNorm ϕ : ℝ) := by
  cases m with
  | zero => exact (not_isDepthAttainingCochain_zero σ ϕ h).elim
  | succ q => exact coboundaryCheeger_le_one_div_of_isDepthAttainingCochain h

/-- Vanishing top homology $H_m(K; \mathbb{Z}_2) = 0$ on a simplicial $m$-complex forces
$1 \le m$. -/
theorem one_le_of_isSimplicialMComplex_of_subsingleton_homology {K : AbstractSimplicialComplex ι}
    {m : ℕ} (hK : IsSimplicialMComplex K m)
    (hHm : Subsingleton (K.SimplicialHomology (ZMod 2) m)) : 1 ≤ m := by
  rcases m with _ | q
  · exfalso; obtain ⟨v⟩ := hK.2.1
    have hker := (subsingleton_simplicialHomology_iff K (ZMod 2) 0).mp hHm
    have hmem : (Finsupp.single v (1 : ZMod 2) : TauCeti.OrderedSimplicialChain K (ZMod 2) 0) ∈
        LinearMap.ker (K.orderedOutBoundary (ZMod 2) 0) := by
      rw [K.orderedOutBoundary_zero, LinearMap.ker_zero]; exact Submodule.mem_top
    rw [hker] at hmem; obtain ⟨c, hc⟩ := hmem
    have hc0 : c = 0 := Finsupp.ext fun e ↦ (hK.2.2.false e).elim
    rw [hc0, map_zero] at hc
    have h10 : (1 : ZMod 2) = 0 := by simpa using congrArg (fun x ↦ x v) hc.symm
    exact one_ne_zero h10
  · omega

/-- On a simplicial $(q + 1)$-complex $K$ with $H_{q + 1}(K; \mathbb{Z}_2) = 0$, every
$(q + 1)$-cell $\sigma$ admits a depth-attaining cochain. -/
theorem exists_isDepthAttainingCochain {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    (hK : IsSimplicialMComplex K (q + 1))
    (hHm : Subsingleton (K.SimplicialHomology (ZMod 2) (q + 1)))
    (σ : K.RealizationCell (q + 1)) :
    ∃ ϕ : SimplicialCochain K (ZMod 2) q, IsDepthAttainingCochain K (q + 1) σ ϕ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hHco : Subsingleton (SimplicialCohomology K (ZMod 2) (q + 1)) :=
    (subsingleton_simplicialCohomology_iff_simplicialHomology K (ZMod 2) (q + 1)).mpr hHm
  have hker := (subsingleton_simplicialCohomology_iff K (ZMod 2) (q + 1)).mp hHco
  have hmem_ker : (Pi.single σ (1 : ZMod 2) : SimplicialCochain K (ZMod 2) (q + 1)) ∈
      LinearMap.ker (coboundaryMap K (ZMod 2) (q + 1)) := by
    rw [LinearMap.mem_ker]; ext τ; exact (hK.2.2.false τ).elim
  rw [hker, inCoboundaryMap_succ] at hmem_ker; obtain ⟨ϕ₀, hϕ₀⟩ := hmem_ker
  obtain ⟨ϕ, hϕ, hnorm⟩ := Nat.sInf_mem (s := cochainHammingNorm ''
    {ϕ : SimplicialCochain K (ZMod 2) q | coboundaryMap K (ZMod 2) q ϕ = Pi.single σ 1})
    ⟨cochainHammingNorm ϕ₀, ϕ₀, hϕ₀, rfl⟩
  exact ⟨ϕ, isDepthAttainingCochain_succ_iff.mpr ⟨hϕ, hnorm⟩⟩

/-- On a simplicial $m$-complex $K$ with $H_m(K; \mathbb{Z}_2) = 0$, every $m$-cell $\sigma$
admits a depth-attaining cochain. -/
theorem exists_isDepthAttainingCochain_of_isSimplicialMComplex {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hK : IsSimplicialMComplex K m)
    (hHm : Subsingleton (K.SimplicialHomology (ZMod 2) m)) (σ : K.RealizationCell m) :
    ∃ ϕ : SimplicialCochain K (ZMod 2) (m - 1), IsDepthAttainingCochain K m σ ϕ := by
  have hm := one_le_of_isSimplicialMComplex_of_subsingleton_homology hK hHm
  cases m with
  | zero => omega
  | succ q => exact exists_isDepthAttainingCochain hK hHm σ

/-- Radius $\mathrm{rad}(K) = \sup_{\sigma \in \mathcal{C}_m(K)} \mathrm{depth}(\sigma)$ of a
finite simplicial $m$-complex $K$. -/
def simplicialRadius (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (m : ℕ) : ℕ :=
  sSup (Set.range fun σ : K.RealizationCell m ↦ simplexDepth K m σ)

/-- Definitional equation for `simplicialRadius`. -/
theorem simplicialRadius_def (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (m : ℕ) :
    simplicialRadius K m = sSup (Set.range fun σ : K.RealizationCell m ↦ simplexDepth K m σ) := by
  rfl

/-- On a finite simplicial complex, the depth of every $m$-cell is at most `simplicialRadius K m`.
-/
theorem simplexDepth_le_simplicialRadius {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (σ : K.RealizationCell m) :
    simplexDepth K m σ ≤ simplicialRadius K m := by
  rw [simplicialRadius_def]; exact le_csSup (Set.toFinite _).bddAbove ⟨σ, rfl⟩

/-- On a simplicial $(q + 1)$-complex $K$ with $H_{q + 1}(K; \mathbb{Z}_2) = 0$,
`simplicialRadius K (q + 1)` is attained by the Hamming norm of a depth-attaining cochain. -/
theorem exists_isDepthAttainingCochain_cochainHammingNorm_eq_simplicialRadius_succ
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    (hK : IsSimplicialMComplex K (q + 1))
    (hHm : Subsingleton (K.SimplicialHomology (ZMod 2) (q + 1))) :
    ∃ (σ : K.RealizationCell (q + 1)) (ϕ : SimplicialCochain K (ZMod 2) q),
      IsDepthAttainingCochain K (q + 1) σ ϕ ∧
        cochainHammingNorm ϕ = simplicialRadius K (q + 1) := by
  obtain ⟨σ₀⟩ := hK.2.1
  let R := Set.range fun σ : K.RealizationCell (q + 1) ↦ simplexDepth K (q + 1) σ
  obtain ⟨σ, hσ⟩ := Set.Nonempty.csSup_mem (s := R) ⟨_, σ₀, rfl⟩ (Set.toFinite R)
  dsimp only at hσ
  obtain ⟨ϕ, hϕ⟩ := exists_isDepthAttainingCochain hK hHm σ
  exact ⟨σ, ϕ, hϕ, (isDepthAttainingCochain_succ_iff.mp hϕ).2.trans hσ⟩

/-- On a simplicial $m$-complex $K$ with $H_m(K; \mathbb{Z}_2) = 0$, `simplicialRadius K m` is
strictly positive and attained by the Hamming norm of a depth-attaining cochain. -/
theorem exists_isDepthAttainingCochain_cochainHammingNorm_eq_simplicialRadius
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hK : IsSimplicialMComplex K m)
    (hHm : Subsingleton (K.SimplicialHomology (ZMod 2) m)) :
    ∃ (σ : K.RealizationCell m) (ϕ : SimplicialCochain K (ZMod 2) (m - 1)),
      IsDepthAttainingCochain K m σ ϕ ∧ cochainHammingNorm ϕ = simplicialRadius K m := by
  have hm := one_le_of_isSimplicialMComplex_of_subsingleton_homology hK hHm
  cases m with
  | zero => omega
  | succ q =>
    exact exists_isDepthAttainingCochain_cochainHammingNorm_eq_simplicialRadius_succ hK hHm

/-- On a simplicial $m$-complex $K$ with $H_m(K; \mathbb{Z}_2) = 0$, `simplicialRadius K m` is
strictly positive. -/
theorem simplicialRadius_pos_of_isSimplicialMComplex {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hK : IsSimplicialMComplex K m) (hHm : Subsingleton (K.SimplicialHomology (ZMod 2) m)) :
    0 < simplicialRadius K m := by
  obtain ⟨_, ϕ, hϕ, heq⟩ :=
    exists_isDepthAttainingCochain_cochainHammingNorm_eq_simplicialRadius hK hHm
  exact heq ▸ hϕ.cochainHammingNorm_pos

end DepthAndRadius

/-! ### 4. Linear non-intersecting structure of depth-attaining cochains -/

section DepthAttainingStructure

variable {ι : Type u}

private theorem encard_simplexStar_eq_encard_incidentFacets {K : AbstractSimplicialComplex ι}
    {q : ℕ} (s : K.RealizationCell q) :
    (simplexStar K s).encard =
      (K.toPreAbstractSimplicialComplex.incidentFacets (q + 1) s.1.1).encard := by
  have hinj : Function.Injective (fun τ : K.RealizationCell (q + 1) ↦ τ.1.1) :=
    fun _ _ h ↦ RealizationCell.ext h
  rw [← hinj.encard_image]; congr 1; ext η
  simp only [Set.mem_image, mem_simplexStar_iff,
    PreAbstractSimplicialComplex.mem_incidentFacets_iff, mem_toPreAbstractSimplicialComplex]
  exact ⟨fun ⟨τ, hsub, hval⟩ ↦ hval ▸ ⟨τ.1.2, hsub, τ.2⟩,
    fun ⟨hηK, hsub, hcard⟩ ↦ ⟨⟨⟨η, hηK⟩, hcard⟩, hsub, rfl⟩⟩

/-- A $q$-cell $s$ has a singleton coface star `simplexStar K s = {τ}` for some `(q + 1)`-cell
$\tau$ if and only if $s.1.1$ is a boundary face of $K$ in dimension $q + 1$. -/
theorem exists_simplexStar_eq_singleton_iff_isBoundaryFace {K : AbstractSimplicialComplex ι}
    {q : ℕ} (s : K.RealizationCell q) :
    (∃ τ : K.RealizationCell (q + 1), simplexStar K s = {τ}) ↔
      IsBoundaryFace K (q + 1) s.1.1 := by
  have hridge : K.toPreAbstractSimplicialComplex.IsRidge (q + 1) s.1.1 :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨s.1.2, s.2⟩
  rw [isBoundaryFace_iff, K.isBoundaryRidge_iff, PreAbstractSimplicialComplex.isBoundaryRidge_iff,
    and_iff_right hridge, ← encard_simplexStar_eq_encard_incidentFacets, Set.encard_eq_one]

private theorem simplexStar_eq_singleton_or_pair_of_isNonBranching
    {K : AbstractSimplicialComplex ι} {q : ℕ} (hnb : IsNonBranching K (q + 1))
    {s : K.RealizationCell q} {τ₁ : K.RealizationCell (q + 1)} (hτ₁ : τ₁ ∈ simplexStar K s) :
    simplexStar K s = {τ₁} ∨
      ∃ τ₂ : K.RealizationCell (q + 1), τ₂ ≠ τ₁ ∧ simplexStar K s = {τ₁, τ₂} := by
  have hridge : K.toPreAbstractSimplicialComplex.IsRidge (q + 1) s.1.1 :=
    PreAbstractSimplicialComplex.isRidge_iff.mpr ⟨s.1.2, s.2⟩
  have hle : (simplexStar K s).encard ≤ 2 :=
    encard_simplexStar_eq_encard_incidentFacets s ▸ hnb hridge
  by_cases hall : ∀ τ ∈ simplexStar K s, τ = τ₁
  · left; ext τ
    exact ⟨fun h ↦ Set.mem_singleton_iff.mpr (hall τ h),
      fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hτ₁⟩
  · right; push Not at hall; obtain ⟨τ₂, hτ₂, hne⟩ := hall
    refine ⟨τ₂, hne, ?_⟩
    have hsub : ({τ₁, τ₂} : Set (K.RealizationCell (q + 1))) ⊆ simplexStar K s := by
      rintro τ (rfl | rfl) <;> assumption
    exact (Set.Finite.eq_of_subset_of_encard_le (Set.toFinite _) hsub
      (hle.trans_eq (Set.encard_pair hne.symm).symm)).symm

variable [LinearOrder ι]

private theorem coboundaryMap_zmod2_pi_single_of_mem {K : AbstractSimplicialComplex ι} {q : ℕ}
    {s : K.RealizationCell q} {τ : K.RealizationCell (q + 1)} (hmem : τ ∈ simplexStar K s) :
    coboundaryMap K (ZMod 2) q (Pi.single s 1) τ = 1 := by
  rw [coboundaryMap_zmod2_apply]
  obtain ⟨j₀, hj₀⟩ := mem_simplexStar_iff_exists_face.mp hmem
  rw [Finset.sum_eq_single j₀]
  · simp [hj₀]
  · intro j _ hjne
    have hne : τ.face j ≠ s := fun h ↦ hjne (τ.face_injective (h.trans hj₀.symm))
    simp [hne]
  · simp

private theorem coboundaryMap_zmod2_pi_single_of_notMem {K : AbstractSimplicialComplex ι} {q : ℕ}
    {s : K.RealizationCell q} {τ : K.RealizationCell (q + 1)} (hnot : τ ∉ simplexStar K s) :
    coboundaryMap K (ZMod 2) q (Pi.single s 1) τ = 0 := by
  rw [coboundaryMap_zmod2_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : τ.face j ≠ s := fun h ↦ hnot (mem_simplexStar_iff_exists_face.mpr ⟨j, h⟩)
  simp [hne]

private theorem exists_mem_support_mem_simplexStar_of_coboundaryMap_ne_zero
    {K : AbstractSimplicialComplex ι} [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    {ψ : SimplicialCochain K (ZMod 2) q} {τ : K.RealizationCell (q + 1)}
    (hne : coboundaryMap K (ZMod 2) q ψ τ ≠ 0) :
    ∃ s ∈ Function.support ψ, τ ∈ simplexStar K s := by
  let _ := Fintype.ofFinite (K.RealizationCell q)
  rw [zmod2_fun_eq_sum_filter ψ, map_sum, Finset.sum_apply] at hne
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  by_cases hmem : τ ∈ simplexStar K s
  · exact ⟨s, (Finset.mem_filter.mp hs).2, hmem⟩
  · exact (hsne (coboundaryMap_zmod2_pi_single_of_notMem hmem)).elim

private theorem sum_pi_single_apply_of_injective {α : Type*} [DecidableEq α] {k : ℕ}
    {s : Fin k → α} (hs : Function.Injective s) (i : Fin k) :
    (∑ j : Fin k, (Pi.single (s j) (1 : ZMod 2) : α → ZMod 2)) (s i) = 1 := by
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; have hsne : s j ≠ s i := fun h ↦ hji (hs h); simp [hsne.symm]
  · simp

private theorem sum_pi_single_apply_eq_zero {α : Type*} [DecidableEq α] {ι' : Type*}
    (F : Finset ι') (s : ι' → α) {t : α} (ht : ∀ i ∈ F, s i ≠ t) :
    (∑ i ∈ F, (Pi.single (s i) (1 : ZMod 2) : α → ZMod 2)) t = 0 := by
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hsne := ht i hi; simp [hsne.symm]

/-- **Lemma 2.4** (label: `lem: depth-attaining cochains`, `Comb_Boundary_Cheeger_Inequality.tex`,
lines 271–278): linear non-intersecting structure of depth-attaining cochains on a non-branching
simplicial $(q + 1)$-complex $K$: for every $(q + 1)$-cell $\sigma$ of depth $d$ and every
depth-attaining cochain $\phi \in C^q(K; \mathbb{Z}_2)$ for $\sigma$, $1 \le d$ and there exist
injective sequences $s : \mathrm{Fin}\, d \to \mathcal{C}_q(K)$ and
$\tau : \mathrm{Fin}\, d \to \mathcal{C}_{q + 1}(K)$ starting at $\tau_0 = \sigma$ such that
$\phi = \sum_i \mathbf{1}_{\{s_i\}}$, $\mathrm{st}(s_i) = \{\tau_i, \tau_{i + 1}\}$ for
$i + 1 < d$, and $\mathrm{st}(s_{d - 1}) = \{\tau_{d - 1}\}$. -/
theorem exists_chain_of_isDepthAttainingCochain {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {q : ℕ}
    (hK : IsSimplicialMComplex K (q + 1)) (hnb : IsNonBranching K (q + 1))
    {σ : K.RealizationCell (q + 1)} {ϕ : SimplicialCochain K (ZMod 2) q}
    (hϕ : IsDepthAttainingCochain K (q + 1) σ ϕ) :
    ∃ (hd : 1 ≤ simplexDepth K (q + 1) σ)
      (s : Fin (simplexDepth K (q + 1) σ) → K.RealizationCell q)
      (τ : Fin (simplexDepth K (q + 1) σ) → K.RealizationCell (q + 1)),
      Function.Injective s ∧
      Function.Injective τ ∧
      τ ⟨0, hd⟩ = σ ∧
      ϕ = (∑ i : Fin (simplexDepth K (q + 1) σ), Pi.single (s i) 1) ∧
      (∀ (i : Fin (simplexDepth K (q + 1) σ)) (hi : i.1 + 1 < simplexDepth K (q + 1) σ),
        simplexStar K (s i) = {τ i, τ ⟨i.1 + 1, hi⟩}) ∧
      simplexStar K (s ⟨simplexDepth K (q + 1) σ - 1, Nat.sub_lt hd zero_lt_one⟩) =
        {τ ⟨simplexDepth K (q + 1) σ - 1, Nat.sub_lt hd zero_lt_one⟩} := by
  have _ := hK
  have hpos0 := hϕ.cochainHammingNorm_pos
  obtain ⟨hδϕ, hnormϕ⟩ := isDepthAttainingCochain_succ_iff.mp hϕ
  generalize hd_def : simplexDepth K (q + 1) σ = d at hnormϕ ⊢
  have hd_pos : 1 ≤ d := hnormϕ ▸ hpos0
  suffices hwalk : ∀ (rem k : ℕ), rem = d - k → k ≤ d →
      ∀ (s : Fin k → K.RealizationCell q) (τ : Fin (k + 1) → K.RealizationCell (q + 1)),
        Function.Injective s → (∀ i : Fin k, s i ∈ Function.support ϕ) →
        Function.Injective τ → τ 0 = σ →
        (∀ i : Fin k, simplexStar K (s i) = {τ i.castSucc, τ i.succ}) →
        (∀ m : Fin (k + 1),
          coboundaryMap K (ZMod 2) q
            (ϕ + ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m.1),
              (Pi.single (s i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)) =
          Pi.single (τ m) 1) →
        ∃ (s_out : Fin d → K.RealizationCell q) (τ_out : Fin d → K.RealizationCell (q + 1)),
          Function.Injective s_out ∧ Function.Injective τ_out ∧ τ_out ⟨0, hd_pos⟩ = σ ∧
          ϕ = (∑ i : Fin d, (Pi.single (s_out i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)) ∧
          (∀ (i : Fin d) (hi : i.1 + 1 < d),
            simplexStar K (s_out i) = {τ_out i, τ_out ⟨i.1 + 1, hi⟩}) ∧
          simplexStar K (s_out ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩) =
            {τ_out ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩} by
    obtain ⟨s_out, τ_out, h1, h2, h3, h4, h5, h6⟩ :=
      hwalk d 0 (Nat.sub_zero d).symm (Nat.zero_le d) Fin.elim0 (fun _ ↦ σ)
        (fun i ↦ i.elim0) (fun i ↦ i.elim0)
        (fun i j _ ↦ by fin_cases i; fin_cases j; rfl) rfl (fun i ↦ i.elim0)
        (fun m ↦ by
          have hemp : Finset.univ.filter (fun i : Fin 0 ↦ i.1 < m.1) = ∅ := by
            ext i; exact i.elim0
          rw [hemp, Finset.sum_empty, add_zero, hδϕ])
    exact ⟨hd_pos, s_out, τ_out, h1, h2, h3, h4, h5, h6⟩
  intro rem
  induction rem with
  | zero =>
    intro k hrem hkd s τ hs_inj hs_supp _ _ _ hδm
    have hkeq : k = d := by omega
    have hlast := hδm (Fin.last k)
    have hfilter_univ :
        Finset.univ.filter (fun i : Fin k ↦ i.1 < (Fin.last k).1) = Finset.univ := by
      ext i; simp [Fin.last]
    rw [hfilter_univ] at hlast
    have hrange_eq : Set.range s = Function.support ϕ := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro _ ⟨i, rfl⟩; exact hs_supp i
      · rw [Set.ncard_range_of_injective hs_inj, Nat.card_fin, ← cochainHammingNorm_def,
          hnormϕ, hkeq]
    have hzero : ϕ + ∑ i : Fin k,
        (Pi.single (s i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q) = 0 := by
      ext t; rw [Pi.add_apply, Pi.zero_apply]
      by_cases ht : t ∈ Function.support ϕ
      · obtain ⟨i₀, rfl⟩ := hrange_eq.symm ▸ ht
        rw [(zmod2_ne_zero_iff _).mp ht, sum_pi_single_apply_of_injective hs_inj i₀,
          zmod2_add_self]
      · rw [Function.mem_support, not_not] at ht
        rw [ht, zero_add, sum_pi_single_apply_eq_zero Finset.univ s
          (fun i _ h ↦ hs_supp i (by rw [h]; exact ht))]
    rw [hzero, map_zero] at hlast
    exact (one_ne_zero (α := ZMod 2) (by simpa using congrFun hlast.symm (τ (Fin.last k)))).elim
  | succ r ih =>
    intro k hrem hkd s τ hs_inj hs_supp hτ_inj hτ0 hstar hδm
    have hlast := hδm (Fin.last k)
    have hfilter_univ :
        Finset.univ.filter (fun i : Fin k ↦ i.1 < (Fin.last k).1) = Finset.univ := by
      ext i; simp [Fin.last]
    rw [hfilter_univ] at hlast
    let η : SimplicialCochain K (ZMod 2) q :=
      ϕ + ∑ i : Fin k, (Pi.single (s i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)
    have hη_ne : coboundaryMap K (ZMod 2) q η (τ (Fin.last k)) ≠ 0 := by
      dsimp only [η]; rw [hlast]; simp
    obtain ⟨s_next, hs_next_η, hτ_star⟩ :=
      exists_mem_support_mem_simplexStar_of_coboundaryMap_ne_zero hη_ne
    have hs_next_ne : ∀ i : Fin k, s_next ≠ s i := fun i heq ↦ by
      subst heq; refine hs_next_η ?_; dsimp only [η]
      rw [Pi.add_apply, (zmod2_ne_zero_iff _).mp (hs_supp i),
        sum_pi_single_apply_of_injective hs_inj i, zmod2_add_self]
    have hs_next_ϕ : s_next ∈ Function.support ϕ := by
      by_contra hnot; rw [Function.mem_support, not_not] at hnot
      refine hs_next_η ?_; dsimp only [η]
      rw [Pi.add_apply, hnot, zero_add,
        sum_pi_single_apply_eq_zero Finset.univ s (fun i _ ↦ (hs_next_ne i).symm)]
    let s' : Fin (k + 1) → K.RealizationCell q := Fin.snoc s s_next
    have hs'_inj : Function.Injective s' := injective_snoc hs_inj hs_next_ne
    have hs'_supp : ∀ i : Fin (k + 1), s' i ∈ Function.support ϕ :=
      Fin.lastCases (by simpa [s'] using hs_next_ϕ) (fun i ↦ by simpa [s'] using hs_supp i)
    have hsum_s' : (∑ i : Fin (k + 1),
          (Pi.single (s' i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)) =
        (∑ i : Fin k, (Pi.single (s i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)) +
          Pi.single s_next 1 := by rw [Fin.sum_univ_castSucc]; simp [s']
    rcases simplexStar_eq_singleton_or_pair_of_isNonBranching hnb hτ_star with hsingle |
      ⟨τ_next, hτ_next_ne, hpair⟩
    · have hδ_snext : coboundaryMap K (ZMod 2) q (Pi.single s_next 1) =
          Pi.single (τ (Fin.last k)) 1 := by
        ext ρ
        by_cases hρ : ρ = τ (Fin.last k)
        · subst hρ
          rw [coboundaryMap_zmod2_pi_single_of_mem (hsingle ▸ Set.mem_singleton _)]; simp
        · rw [coboundaryMap_zmod2_pi_single_of_notMem (by rw [hsingle]; simp [hρ])]; simp [hρ]
      have hδ_sum : coboundaryMap K (ZMod 2) q
          (∑ i : Fin (k + 1), (Pi.single (s' i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)) =
          Pi.single σ 1 := by
        have h1 : coboundaryMap K (ZMod 2) q
            (ϕ + ∑ i : Fin (k + 1),
              (Pi.single (s' i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)) = 0 := by
          rw [hsum_s', ← add_assoc, map_add, hlast, hδ_snext]; ext ρ; simp [zmod2_add_self]
        rw [map_add, hδϕ] at h1
        ext ρ; exact zmod2_eq_of_add_eq_zero _ _ (congrFun h1 ρ)
      have hsupp_s' : Function.support
          (∑ i : Fin (k + 1), (Pi.single (s' i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)) =
          Set.range s' := by
        ext t; constructor
        · intro hne; rw [Function.mem_support, Finset.sum_apply] at hne
          obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          exact ⟨i, by by_contra hti; simp [hti] at hi⟩
        · rintro ⟨i, rfl⟩
          rw [Function.mem_support, sum_pi_single_apply_of_injective hs'_inj i]; exact one_ne_zero
      have hnorm_s' : cochainHammingNorm
          (∑ i : Fin (k + 1), (Pi.single (s' i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)) =
          k + 1 := by
        rw [cochainHammingNorm_def, hsupp_s', Set.ncard_range_of_injective hs'_inj, Nat.card_fin]
      have hd_le : d ≤ k + 1 :=
        hd_def ▸ hnorm_s' ▸ simplexDepth_le_of_coboundaryMap_eq hδ_sum
      have hdk : d = k + 1 := by omega
      have hϕ_eq : ϕ = ∑ i : Fin (k + 1),
          (Pi.single (s' i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q) := by
        refine zmod2_fun_ext_support ?_
        rw [hsupp_s']; symm
        refine Set.eq_of_subset_of_ncard_le (fun _ ⟨i, h⟩ ↦ h ▸ hs'_supp i) ?_ (Set.toFinite _)
        rw [Set.ncard_range_of_injective hs'_inj, Nat.card_fin, ← cochainHammingNorm_def,
          hnormϕ, hdk]
      let e : Fin d ≃ Fin (k + 1) := finCongr hdk
      refine ⟨s' ∘ e, τ ∘ e, hs'_inj.comp e.injective, hτ_inj.comp e.injective, hτ0, ?_, ?_, ?_⟩
      · rw [hϕ_eq]
        exact (Equiv.sum_comp e
          (fun i ↦ (Pi.single (s' i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q))).symm
      · intro i hi
        let i₀ : Fin k := ⟨i.1, by omega⟩
        have hei : e i = i₀.castSucc := by ext; rfl
        have hei1 : e ⟨i.1 + 1, hi⟩ = i₀.succ := by ext; rfl
        have hs0 : s' i₀.castSucc = s i₀ := Fin.snoc_castSucc _ _ i₀
        rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, hei, hei1, hs0,
          hstar i₀]
      · have he_last : e ⟨d - 1, Nat.sub_lt hd_pos zero_lt_one⟩ = Fin.last k := by
          ext; dsimp [e]; omega
        have hs_last : s' (Fin.last k) = s_next := Fin.snoc_last _ _
        rw [Function.comp_apply, Function.comp_apply, he_last, hs_last, hsingle]
    · have hδ_snext : coboundaryMap K (ZMod 2) q (Pi.single s_next 1) =
          Pi.single (τ (Fin.last k)) 1 + Pi.single τ_next 1 := by
        ext ρ
        by_cases h1 : ρ = τ (Fin.last k)
        · subst h1
          rw [coboundaryMap_zmod2_pi_single_of_mem (hpair ▸ Set.mem_insert _ _)]
          simp [hτ_next_ne.symm]
        · by_cases h2 : ρ = τ_next
          · subst h2
            rw [coboundaryMap_zmod2_pi_single_of_mem
              (hpair ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))]
            simp [h1]
          · rw [coboundaryMap_zmod2_pi_single_of_notMem (by rw [hpair]; simp [h1, h2])]
            simp [h1, h2]
      have hδ_next : coboundaryMap K (ZMod 2) q
          (ϕ + ∑ i : Fin (k + 1),
            (Pi.single (s' i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)) =
          Pi.single τ_next 1 := by
        rw [hsum_s', ← add_assoc, map_add, hlast, hδ_snext]
        ext ρ; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> decide
      have hτ_next_all : ∀ m : Fin (k + 1), τ_next ≠ τ m := by
        intro m
        refine Fin.lastCases ?_ (fun j ↦ ?_) m <;> intro heq
        · exact hτ_next_ne heq
        · let A : SimplicialCochain K (ZMod 2) q :=
            ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1),
              (Pi.single (s i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)
          let B : SimplicialCochain K (ZMod 2) q :=
            ∑ i : Fin (k + 1), (Pi.single (s' i) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)
          let ϕ_short : SimplicialCochain K (ZMod 2) q := ϕ + A + B
          have hϕ_short_eq : ϕ_short = (ϕ + A) + (ϕ + B) + ϕ :=
            funext fun t ↦ zmod2_cancel_double (ϕ t) (A t) (B t)
          have hδA : coboundaryMap K (ZMod 2) q (ϕ + A) = Pi.single (τ j.castSucc) 1 :=
            hδm j.castSucc
          have hδB : coboundaryMap K (ZMod 2) q (ϕ + B) = Pi.single τ_next 1 := hδ_next
          have hδ_short : coboundaryMap K (ZMod 2) q ϕ_short = Pi.single σ 1 := by
            rw [hϕ_short_eq, map_add, map_add, hδA, hδB, heq, hδϕ]
            ext ρ; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> decide
          have hssub : Function.support ϕ_short ⊂ Function.support ϕ := by
            refine Set.ssubset_iff_subset_ne.mpr ⟨fun t ht ↦ ?_, fun hsup_eq ↦ ?_⟩
            · by_contra hnot
              rw [Function.mem_support, not_not] at hnot
              have hA0 : A t = 0 := sum_pi_single_apply_eq_zero _ s
                (fun i _ h ↦ hs_supp i (by rw [h]; exact hnot))
              have hB0 : B t = 0 := sum_pi_single_apply_eq_zero _ s'
                (fun i _ h ↦ hs'_supp i (by rw [h]; exact hnot))
              exact ht (by simp [ϕ_short, hnot, hA0, hB0])
            · have hmem_short : s_next ∈ Function.support ϕ_short := hsup_eq ▸ hs_next_ϕ
              have hϕ1 : ϕ s_next = 1 := (zmod2_ne_zero_iff _).mp hs_next_ϕ
              have hA0 : A s_next = 0 :=
                sum_pi_single_apply_eq_zero _ s (fun i _ ↦ (hs_next_ne i).symm)
              have hB1 : B s_next = 1 := by
                have hsn : s' (Fin.last k) = s_next := Fin.snoc_last _ _
                rw [← hsn]; exact sum_pi_single_apply_of_injective hs'_inj (Fin.last k)
              exact hmem_short (by simp [ϕ_short, hϕ1, hA0, hB1, zmod2_add_self])
          have hlt_norm : cochainHammingNorm ϕ_short < d := by
            rw [← hnormϕ, cochainHammingNorm_def, cochainHammingNorm_def]
            exact Set.ncard_lt_ncard hssub (Set.toFinite _)
          exact not_le_of_gt hlt_norm (hd_def ▸ simplexDepth_le_of_coboundaryMap_eq hδ_short)
      let τ' : Fin (k + 2) → K.RealizationCell (q + 1) := Fin.snoc τ τ_next
      refine ih (k + 1) (by omega) (by omega) s' τ' hs'_inj hs'_supp
        (injective_snoc hτ_inj hτ_next_all) (by simpa [τ'] using hτ0) ?_ ?_
      · refine Fin.lastCases ?_ (fun i₀ ↦ ?_)
        · have hc1 : τ' (Fin.last k).castSucc = τ (Fin.last k) := Fin.snoc_castSucc _ _ _
          have hc2 : τ' (Fin.last k).succ = τ_next := by
            have hsucc : (Fin.last k).succ = Fin.last (k + 1) := by ext; simp
            rw [hsucc]; exact Fin.snoc_last _ _
          have hs0 : s' (Fin.last k) = s_next := Fin.snoc_last _ _
          rw [hs0, hc1, hc2, hpair]
        · have hs0 : s' i₀.castSucc = s i₀ := Fin.snoc_castSucc _ _ _
          have hc1 : τ' i₀.castSucc.castSucc = τ i₀.castSucc := Fin.snoc_castSucc _ _ _
          have hc2 : τ' i₀.castSucc.succ = τ i₀.succ := by
            rw [← Fin.castSucc_succ]; exact Fin.snoc_castSucc _ _ _
          rw [hs0, hc1, hc2, hstar i₀]
      · refine Fin.lastCases ?_ (fun m₀ ↦ ?_)
        · have hfilter_all :
              Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 < (Fin.last (k + 1)).1) =
                Finset.univ := by ext i; simp [Fin.last]; omega
          have hτlast : τ' (Fin.last (k + 1)) = τ_next := Fin.snoc_last _ _
          rw [hfilter_all, hτlast]
          exact hδ_next
        · have hmap : Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 < m₀.castSucc.1) =
              (Finset.univ.filter (fun i : Fin k ↦ i.1 < m₀.1)).map
                ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk, Fin.val_castSucc]
            exact ⟨fun hi ↦ ⟨⟨i.1, lt_of_lt_of_le hi (Fin.is_le m₀)⟩, hi, by ext; rfl⟩,
              fun ⟨j, hj, hji⟩ ↦ hji ▸ hj⟩
          rw [hmap, Finset.sum_map]
          dsimp only [Function.Embedding.coeFn_mk]
          have hsum_eq :
              (∑ j ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m₀.1),
                (Pi.single (s' j.castSucc) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q)) =
              ∑ j ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < m₀.1),
                (Pi.single (s j) (1 : ZMod 2) : SimplicialCochain K (ZMod 2) q) :=
            Finset.sum_congr rfl fun j _ ↦ by
              have hs0 : s' j.castSucc = s j := Fin.snoc_castSucc _ _ _
              rw [hs0]
          have hτm : τ' m₀.castSucc = τ m₀ := Fin.snoc_castSucc _ _ _
          rw [hsum_eq, hτm]
          exact hδm m₀

/-- Dimension-$m$ formulation of `exists_chain_of_isDepthAttainingCochain` for any non-branching
simplicial $m$-complex $K$. -/
theorem exists_chain_of_isDepthAttainingCochain_of_one_le {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hK : IsSimplicialMComplex K m) (hnb : IsNonBranching K m)
    {σ : K.RealizationCell m} {ϕ : SimplicialCochain K (ZMod 2) (m - 1)}
    (hϕ : IsDepthAttainingCochain K m σ ϕ) :
    ∃ (hd : 1 ≤ simplexDepth K m σ)
      (s : Fin (simplexDepth K m σ) → K.RealizationCell (m - 1))
      (τ : Fin (simplexDepth K m σ) → K.RealizationCell m),
      Function.Injective s ∧
      Function.Injective τ ∧
      τ ⟨0, hd⟩ = σ ∧
      ϕ = (∑ i : Fin (simplexDepth K m σ), Pi.single (s i) 1) ∧
      (∀ (i : Fin (simplexDepth K m σ)) (hi : i.1 + 1 < simplexDepth K m σ),
        {η : K.RealizationCell m | (s i).1.1 ⊆ η.1.1} = {τ i, τ ⟨i.1 + 1, hi⟩}) ∧
      {η : K.RealizationCell m |
        (s ⟨simplexDepth K m σ - 1, Nat.sub_lt hd zero_lt_one⟩).1.1 ⊆ η.1.1} =
        {τ ⟨simplexDepth K m σ - 1, Nat.sub_lt hd zero_lt_one⟩} ∧
      IsBoundaryFace K m (s ⟨simplexDepth K m σ - 1, Nat.sub_lt hd zero_lt_one⟩).1.1 := by
  cases m with
  | zero => exact (not_isDepthAttainingCochain_zero σ ϕ hϕ).elim
  | succ q =>
    obtain ⟨hd, s, τ, hs, hτ, h0, hsum, hstep, hlast⟩ :=
      exists_chain_of_isDepthAttainingCochain hK hnb hϕ
    have hbdy : IsBoundaryFace K (q + 1)
        (s ⟨simplexDepth K (q + 1) σ - 1, Nat.sub_lt hd zero_lt_one⟩).1.1 :=
      (exists_simplexStar_eq_singleton_iff_isBoundaryFace _).mp ⟨_, hlast⟩
    exact ⟨hd, s, τ, hs, hτ, h0, hsum, hstep, hlast, hbdy⟩

end DepthAttainingStructure

/-! ### 5. Attainment of $h^{m - 1}$ by a depth-attaining cochain and radius formula -/

section RadiusCheeger

variable {ι : Type u} [LinearOrder ι]

/-- On a simplicial $(q + 1)$-complex $K$ with $H^q(K; \mathbb{Z}_2) = 0$ and
$H_{q + 1}(K; \mathbb{Z}_2) = 0$, the $q$-th coboundary Cheeger number $h^q(K)$ is attained by a
depth-attaining cochain. -/
theorem exists_depthAttaining_attainsCoboundaryCheeger_succ {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {q : ℕ} (hK : IsSimplicialMComplex K (q + 1))
    (hHco : Subsingleton (SimplicialCohomology K (ZMod 2) q))
    (hHm : Subsingleton (K.SimplicialHomology (ZMod 2) (q + 1))) :
    ∃ (σ : K.RealizationCell (q + 1)) (ϕ : SimplicialCochain K (ZMod 2) q),
      IsDepthAttainingCochain K (q + 1) σ ϕ ∧ AttainsCoboundaryCheeger K q ϕ := by
  let _ := Fintype.ofFinite (K.RealizationCell (q + 1))
  have hne : LinearMap.range (inCoboundaryMap K (ZMod 2) q) ≠ ⊤ :=
    range_inCoboundaryMap_pred_ne_top_of_isSimplicialMComplex (ZMod 2) (m := q + 1) (by omega) hK
  obtain ⟨ψ, hψ_not, hψ_coset, hψ_val⟩ := exists_attainsCoboundaryCheeger hne
  let S : Finset (K.RealizationCell (q + 1)) :=
    Finset.univ.filter fun σ ↦ coboundaryMap K (ZMod 2) q ψ σ ≠ 0
  have hδψ_sum : coboundaryMap K (ZMod 2) q ψ =
      ∑ σ ∈ S, (Pi.single σ (1 : ZMod 2) : SimplicialCochain K (ZMod 2) (q + 1)) :=
    zmod2_fun_eq_sum_filter (coboundaryMap K (ZMod 2) q ψ)
  have hS_card : cochainHammingNorm (coboundaryMap K (ZMod 2) q ψ) = S.card := by
    rw [cochainHammingNorm_def, ← Set.ncard_coe_finset S]
    congr 1; ext σ; simp [S, Function.mem_support]
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hδ0 : coboundaryMap K (ZMod 2) q ψ = 0 := by rw [hδψ_sum, hemp, Finset.sum_empty]
    have hker := (subsingleton_simplicialCohomology_iff K (ZMod 2) q).mp hHco
    exact hψ_not (hker ▸ LinearMap.mem_ker.mpr hδ0)
  choose φ hφ using fun σ : K.RealizationCell (q + 1) ↦ exists_isDepthAttainingCochain hK hHm σ
  have hδ_sum : coboundaryMap K (ZMod 2) q (∑ σ ∈ S, φ σ) = coboundaryMap K (ZMod 2) q ψ := by
    rw [map_sum, hδψ_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ (isDepthAttainingCochain_succ_iff.mp (hφ σ)).1
  have hnorm_le : cochainHammingNorm ψ ≤ ∑ σ ∈ S, cochainHammingNorm (φ σ) := by
    have hcos_eq := cochainCosetDist_eq_sInf_coboundaryMap_eq hHco ψ
    have hle1 : cochainHammingNorm ψ ≤ cochainHammingNorm (∑ σ ∈ S, φ σ) := by
      rw [hψ_coset, hcos_eq]
      exact Nat.sInf_le ⟨∑ σ ∈ S, φ σ, hδ_sum, rfl⟩
    exact hle1.trans (cochainHammingNorm_sum_le S φ)
  have hψ_pos : 0 < cochainHammingNorm ψ := by
    rw [hψ_coset]
    exact (cochainCosetDist_pos_iff K q ψ).mpr hψ_not
  obtain ⟨σ₀, -, hmed⟩ := exists_div_le_sum_div_sum hS_ne (fun _ ↦ (1 : ℝ))
    (fun σ ↦ (cochainHammingNorm (φ σ) : ℝ))
    (fun σ _ ↦ Nat.cast_pos.mpr (hφ σ).cochainHammingNorm_pos)
  have hmed' : 1 / (cochainHammingNorm (φ σ₀) : ℝ) ≤ coboundaryCheeger K q := by
    refine hmed.trans ?_
    have hnum_eq : (∑ _ ∈ S, (1 : ℝ)) =
        (cochainHammingNorm (coboundaryMap K (ZMod 2) q ψ) : ℝ) := by rw [hS_card]; simp
    rw [hnum_eq, hψ_val]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos (α := ℝ).mpr hψ_pos) (by exact_mod_cast hnorm_le)
  have heq_cheeger : coboundaryCheeger K q = 1 / (cochainHammingNorm (φ σ₀) : ℝ) :=
    le_antisymm (coboundaryCheeger_le_one_div_of_isDepthAttainingCochain (hφ σ₀)) hmed'
  refine ⟨σ₀, φ σ₀, hφ σ₀,
    attainsCoboundaryCheeger_iff.mpr ⟨notMem_range_inCoboundaryMap_succ (hφ σ₀),
      (cochainCosetDist_eq_succ (hφ σ₀)).symm, ?_⟩⟩
  rw [(isDepthAttainingCochain_succ_iff.mp (hφ σ₀)).1, cochainHammingNorm_pi_single_one σ₀,
    Nat.cast_one]
  exact heq_cheeger

/-- On a simplicial $m$-complex $K$ with $H^{m - 1}(K; \mathbb{Z}_2) = 0$ and
$H_m(K; \mathbb{Z}_2) = 0$, the $(m - 1)$-th coboundary Cheeger number $h^{m - 1}(K)$ is attained
by a depth-attaining cochain. -/
theorem exists_depthAttaining_attainsCoboundaryCheeger {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ}
    (hK : IsSimplicialMComplex K m)
    (hHco : Subsingleton (SimplicialCohomology K (ZMod 2) (m - 1)))
    (hHm : Subsingleton (K.SimplicialHomology (ZMod 2) m)) :
    ∃ (σ : K.RealizationCell m) (ϕ : SimplicialCochain K (ZMod 2) (m - 1)),
      IsDepthAttainingCochain K m σ ϕ ∧ AttainsCoboundaryCheeger K (m - 1) ϕ := by
  have hm := one_le_of_isSimplicialMComplex_of_subsingleton_homology hK hHm
  cases m with
  | zero => omega
  | succ q => exact exists_depthAttaining_attainsCoboundaryCheeger_succ hK hHco hHm

/-- On a simplicial $(q + 1)$-complex $K$ with $H^q(K; \mathbb{Z}_2) = 0$ and
$H_{q + 1}(K; \mathbb{Z}_2) = 0$, `coboundaryCheeger K q = 1 / simplicialRadius K (q + 1)`. -/
theorem coboundaryCheeger_eq_one_div_simplicialRadius_succ {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {q : ℕ} (hK : IsSimplicialMComplex K (q + 1))
    (hHco : Subsingleton (SimplicialCohomology K (ZMod 2) q))
    (hHm : Subsingleton (K.SimplicialHomology (ZMod 2) (q + 1))) :
    coboundaryCheeger K q = 1 / (simplicialRadius K (q + 1) : ℝ) := by
  obtain ⟨_, φmax, hφmax, hmax_eq⟩ :=
    exists_isDepthAttainingCochain_cochainHammingNorm_eq_simplicialRadius_succ hK hHm
  have hupper : coboundaryCheeger K q ≤ 1 / (simplicialRadius K (q + 1) : ℝ) := by
    rw [← hmax_eq]
    exact coboundaryCheeger_le_one_div_of_isDepthAttainingCochain hφmax
  obtain ⟨σ, ϕ, hϕ, hatt⟩ := exists_depthAttaining_attainsCoboundaryCheeger_succ hK hHco hHm
  obtain ⟨hδ, hnorm⟩ := isDepthAttainingCochain_succ_iff.mp hϕ
  have hatt' := (attainsCoboundaryCheeger_iff.mp hatt).2.2
  rw [hδ, cochainHammingNorm_pi_single_one σ, Nat.cast_one] at hatt'
  have hle_rad : cochainHammingNorm ϕ ≤ simplicialRadius K (q + 1) := by
    rw [hnorm]
    exact simplexDepth_le_simplicialRadius σ
  have hlower : 1 / (simplicialRadius K (q + 1) : ℝ) ≤ coboundaryCheeger K q := by
    rw [hatt']
    exact div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos (α := ℝ).mpr hϕ.cochainHammingNorm_pos) (by exact_mod_cast hle_rad)
  exact le_antisymm hupper hlower

/-- **Lemma 2.5** (label: `lem: X_k`, `Comb_Boundary_Cheeger_Inequality.tex`, lines 286–289): on
a simplicial $m$-complex $K$ with $H^{m - 1}(K; \mathbb{Z}_2) = 0$ and $H_m(K; \mathbb{Z}_2) = 0$,
the $(m - 1)$-th coboundary Cheeger number equals $1 / \mathrm{rad}(K)$. -/
theorem coboundaryCheeger_pred_eq_one_div_simplicialRadius {K : AbstractSimplicialComplex ι}
    [Finite (TauCeti.SetLike.Face K)] {m : ℕ} (hK : IsSimplicialMComplex K m)
    (hHco : Subsingleton (SimplicialCohomology K (ZMod 2) (m - 1)))
    (hHm : Subsingleton (K.SimplicialHomology (ZMod 2) m)) :
    coboundaryCheeger K (m - 1) = 1 / (simplicialRadius K m : ℝ) := by
  have hm := one_le_of_isSimplicialMComplex_of_subsingleton_homology hK hHm
  cases m with
  | zero => omega
  | succ q => exact coboundaryCheeger_eq_one_div_simplicialRadius_succ hK hHco hHm

end RadiusCheeger

end Papers.arxiv_1209_5091

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyan Yang, "A New Fixed Point Theorem
   for Non-expansive Mappings and Its Application", arXiv:1208.0979,
   https://arxiv.org/abs/1208.0979v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.BanachFitzpatrick
public import PaperLib.Topology.FixedPoint.KyFanEquilibrium
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# KKM Mappings, FKKM Intersection Theorem, Hemicontinuity, and Monotone Operators

Formalization of the finite-dimensional and weak-compact KKM intersection theorems together with
hemicontinuity (semicontinuity along rays) and monotonicity on normed, inner-product, and
topological vector spaces, built on `IsKKMMapOn`, `kkmSimplex`, and
`MonotoneOperator.IsDualMonotone` under standard Lean axioms.

## Main declarations

- **KKM mappings & finite-simplex KKM theorem**: `IsKKMMap`, `isKKMMap_def_eq`,
  `isKKMMapOn_iff_forall_fin`, `kkm_finite_family_theorem`, `kkm_simplex_theorem`,
  `kkm_simplex_theorem_pi`.
- **Fan–KKM weak-compactness theorem**: `fkkm_weakClosed_one_weakCompact`, `fkkm_weakCompact`,
  `fkkm_weakCompact_of_isKKMMap`.
- **Ray semicontinuity (hemicontinuity)**: `IsSemiContinuousAt`, `IsSemiContinuousOn`,
  `IsWeakSemiContinuousAt`, `IsWeakSemiContinuousOn`, `isSemiContinuousAt_iff_tendsto_nhdsWithin`,
  `isSemiContinuousOn_of_continuousOn`, `IsSemiContinuousAt.isWeakSemiContinuousAt`,
  `isWeakSemiContinuousAt_strongDual_iff`.
- **Monotonicity & Hilbert-to-dual bridge**: `isDualMonotone_iff_paper`, `IsMonotoneOn`,
  `dualOpExtend`, `isMonotoneOn_iff_isDualMonotone_extend`.
-/

public section

namespace Papers.arxiv_1208_0979

open Filter Set Topology
open scoped InnerProductSpace

/-! ### KKM Mappings and Simplex Intersection Theorem -/

section KKMMappings

/-- A family $G : E \to \mathcal{P}(E)$ on a subset $X$ of a real topological vector space $E$ is
a closed-convex-hull KKM mapping if for every nonempty finite tuple $x_0, \dots, x_m \in X$, the
closed convex hull of $\{x_0, \dots, x_m\}$ is contained in $\bigcup_{i=0}^m G(x_i)$. -/
def IsKKMMap {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (X : Set E) (G : E → Set E) : Prop :=
  ∀ (m : ℕ) (x : Fin (m + 1) → E), (∀ i, x i ∈ X) →
    closure (convexHull ℝ (Set.range x)) ⊆ ⋃ i, G (x i)

/-- Definitional unfolding of `IsKKMMap`. -/
theorem isKKMMap_def {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    (X : Set E) (G : E → Set E) :
    IsKKMMap X G ↔
      ∀ (m : ℕ) (x : Fin (m + 1) → E), (∀ i, x i ∈ X) →
        closure (convexHull ℝ (Set.range x)) ⊆ ⋃ i, G (x i) :=
  Iff.rfl

/-- Logical equivalence characterizing `IsKKMMap`. -/
@[simp, grind =]
theorem isKKMMap_iff {E : Type*} [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E]
    {X : Set E} {G : E → Set E} :
    IsKKMMap X G ↔
      ∀ (m : ℕ) (x : Fin (m + 1) → E), (∀ i, x i ∈ X) →
        closure (convexHull ℝ (Set.range x)) ⊆ ⋃ i, G (x i) :=
  Iff.rfl

/-- Equivalence between `IsKKMMapOn X G` and the finite-tuple formulation over `Fin (m + 1)`. -/
theorem isKKMMapOn_iff_forall_fin {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {X : Set E} {G : E → Set E} :
    IsKKMMapOn X G ↔
      ∀ (m : ℕ) (x : Fin (m + 1) → E), (∀ i, x i ∈ X) →
        convexHull ℝ (Set.range x) ⊆ ⋃ i, G (x i) := by
  constructor
  · intro hG m x hx
    have hsub : Set.range x ⊆ X := Set.range_subset_iff.mpr hx
    have hcov := hG (Set.range x) hsub (Set.finite_range x) (Set.range_nonempty x)
    rwa [Set.biUnion_range] at hcov
  · intro hG A hAX hAfin hAne
    let s : Finset E := hAfin.toFinset
    have hs_ne : s.Nonempty := hAfin.toFinset_nonempty.mpr hAne
    have hcard : s.card = (s.card - 1) + 1 := (Nat.succ_pred_eq_of_pos hs_ne.card_pos).symm
    let e : s ≃ Fin (s.card - 1 + 1) := (Finset.equivFin s).trans (finCongr hcard)
    let x : Fin (s.card - 1 + 1) → E := fun i ↦ (e.symm i).1
    have hrange : Set.range x = A := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact hAfin.mem_toFinset.mp (e.symm i).2
      · intro hz
        refine ⟨e ⟨z, hAfin.mem_toFinset.mpr hz⟩, ?_⟩
        simp [x]
    have hxX : ∀ i, x i ∈ X := fun i ↦ hAX (hAfin.mem_toFinset.mp (e.symm i).2)
    have hcov := hG (s.card - 1) x hxX
    rwa [hrange, ← Set.biUnion_range, hrange] at hcov

/-- In a Hausdorff real topological vector space, `IsKKMMap X G` coincides with `IsKKMMapOn X G`.
-/
theorem isKKMMap_def_eq {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {X : Set E} {G : E → Set E} :
    IsKKMMap X G ↔ IsKKMMapOn X G := by
  rw [isKKMMap_iff, isKKMMapOn_iff_forall_fin]
  constructor
  · intro hG m x hx
    exact (subset_closure).trans (hG m x hx)
  · intro hG m x hx
    rw [((Set.finite_range x).isClosed_convexHull ℝ).closure_eq]
    exact hG m x hx

/-- Equivalence between `IsKKMMap` and the `closedConvexHull` formulation in a real topological
vector space. -/
theorem isKKMMap_iff_closedConvexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    {X : Set E} {G : E → Set E} :
    IsKKMMap X G ↔
      ∀ (m : ℕ) (x : Fin (m + 1) → E), (∀ i, x i ∈ X) →
        closedConvexHull ℝ (Set.range x) ⊆ ⋃ i, G (x i) := by
  simp only [isKKMMap_iff, closedConvexHull_eq_closure_convexHull]

/-- In a Hausdorff real topological vector space, `IsKKMMapOn X G` is equivalent to the closed
convex hull covering condition using `closedConvexHull`. -/
theorem isKKMMapOn_iff_closedConvexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    {X : Set E} {G : E → Set E} :
    IsKKMMapOn X G ↔
      ∀ (m : ℕ) (x : Fin (m + 1) → E), (∀ i, x i ∈ X) →
        closedConvexHull ℝ (Set.range x) ⊆ ⋃ i, G (x i) := by
  rw [← isKKMMap_def_eq, isKKMMap_iff_closedConvexHull]

/-- General KKM intersection theorem for a nonempty finite closed family in a real topological
vector space (without assuming injectivity of the vertex family). -/
theorem kkm_finite_family_theorem {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {ι : Type*} [Finite ι] [Nonempty ι]
    (e : ι → E) (M : ι → Set E) (hclosed : ∀ i, IsClosed (M i))
    (hkkm : ∀ s : Finset ι, s.Nonempty →
      convexHull ℝ (e '' (s : Set ι)) ⊆ ⋃ i ∈ s, M i) :
    ((⋂ i, M i) ∩ convexHull ℝ (Set.range e)).Nonempty := by
  classical
  cases nonempty_fintype ι
  let b : (ι → ℝ) → E := fun w ↦ ∑ j, w j • e j
  have hb_cont : Continuous b :=
    continuous_finsetSum _ fun j _ ↦ (continuous_apply j).smul continuous_const
  let C : ι → Set (ι → ℝ) := fun i ↦ kkmSimplex ι ∩ b ⁻¹' M i
  have hC_closed : ∀ i, IsClosed (C i) := fun i ↦
    (isCompact_kkmSimplex ι).isClosed.inter ((hclosed i).preimage hb_cont)
  have hC_ne : ∀ i, (C i).Nonempty := fun i ↦ by
    let w : ι → ℝ := fun j ↦ if j = i then 1 else 0
    have hw : w ∈ kkmSimplex ι := by
      refine ⟨fun j ↦ ?_, by simp [w]⟩
      by_cases hj : j = i <;> simp [w, hj]
    have hbw : b w = e i := by simp [b, w, ite_smul]
    have hei : e i ∈ convexHull ℝ (e '' (({i} : Finset ι) : Set ι)) :=
      subset_convexHull ℝ _ ⟨i, Finset.mem_singleton_self i, rfl⟩
    have hMi : e i ∈ M i := by
      simpa using hkkm {i} (Finset.singleton_nonempty i) hei
    exact ⟨w, hw, by simpa [b, hbw] using hMi⟩
  have hcov : ∀ w ∈ kkmSimplex ι, ∃ i, 0 < w i ∧ w ∈ C i := fun w hw ↦ by
    obtain ⟨s, hs_ne, hs_pos, hmem⟩ := exists_finset_pos_mem_convexHull_image e hw
    have huni := hkkm s hs_ne hmem
    rcases Set.mem_iUnion₂.mp huni with ⟨i, his, hiM⟩
    exact ⟨i, hs_pos i his, hw, hiM⟩
  obtain ⟨w, hw, hall⟩ := exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed hC_ne hcov
  obtain ⟨s, -, -, hmem⟩ := exists_finset_pos_mem_convexHull_image e hw
  have h_hull : b w ∈ convexHull ℝ (Set.range e) :=
    convexHull_mono (Set.image_subset_range e (s : Set ι)) hmem
  exact ⟨b w, Set.mem_iInter.mpr fun i ↦ (hall i).2, h_hull⟩

/-- Simplex KKM theorem on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem kkm_simplex_theorem (n : ℕ)
    (e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    (M : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hclosed : ∀ i, IsClosed (M i))
    (hkkm : ∀ s : Finset (Fin (n + 1)), s.Nonempty →
      convexHull ℝ (e '' (s : Set (Fin (n + 1)))) ⊆ ⋃ i ∈ s, M i) :
    ((⋂ i, M i) ∩ convexHull ℝ (Set.range e)).Nonempty :=
  kkm_finite_family_theorem e M hclosed hkkm

/-- Simplex KKM intersection nonemptiness on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem kkm_simplex_theorem_nonempty (n : ℕ)
    (e : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    (M : Fin (n + 1) → Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hclosed : ∀ i, IsClosed (M i))
    (hkkm : ∀ s : Finset (Fin (n + 1)), s.Nonempty →
      convexHull ℝ (e '' (s : Set (Fin (n + 1)))) ⊆ ⋃ i ∈ s, M i) :
    (⋂ i, M i).Nonempty :=
  (kkm_simplex_theorem n e M hclosed hkkm).mono Set.inter_subset_left

/-- Simplex KKM theorem on `Fin (n + 1) → ℝ`. -/
theorem kkm_simplex_theorem_pi (n : ℕ)
    (e : Fin (n + 1) → (Fin (n + 1) → ℝ))
    (M : Fin (n + 1) → Set (Fin (n + 1) → ℝ))
    (hclosed : ∀ i, IsClosed (M i))
    (hkkm : ∀ s : Finset (Fin (n + 1)), s.Nonempty →
      convexHull ℝ (e '' (s : Set (Fin (n + 1)))) ⊆ ⋃ i ∈ s, M i) :
    ((⋂ i, M i) ∩ convexHull ℝ (Set.range e)).Nonempty :=
  kkm_finite_family_theorem e M hclosed hkkm

/-- Simplex KKM intersection nonemptiness on `Fin (n + 1) → ℝ`. -/
theorem kkm_simplex_theorem_pi_nonempty (n : ℕ)
    (e : Fin (n + 1) → (Fin (n + 1) → ℝ))
    (M : Fin (n + 1) → Set (Fin (n + 1) → ℝ))
    (hclosed : ∀ i, IsClosed (M i))
    (hkkm : ∀ s : Finset (Fin (n + 1)), s.Nonempty →
      convexHull ℝ (e '' (s : Set (Fin (n + 1)))) ⊆ ⋃ i ∈ s, M i) :
    (⋂ i, M i).Nonempty :=
  (kkm_simplex_theorem_pi n e M hclosed hkkm).mono Set.inter_subset_left

end KKMMappings

/-! ### Fan–KKM Weak-Compactness Intersection Theorem -/

section FKKMTheorem

private theorem isKKMMapOn_weakSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {X : Set E} {G : E → Set E} (hG : IsKKMMapOn X G) :
    IsKKMMapOn (toWeakSpace ℝ E '' X)
      (fun w ↦ toWeakSpace ℝ E '' G ((toWeakSpace ℝ E).symm w)) := by
  let e := toWeakSpace ℝ E
  intro A' hA'X hA'fin hA'ne y' hy'
  let A : Set E := e.symm '' A'
  have hAX : A ⊆ X := by
    rintro a ⟨w, hwA', rfl⟩
    rcases hA'X hwA' with ⟨x, hxX, rfl⟩
    simpa [e] using hxX
  have hconv : e.symm y' ∈ convexHull ℝ A := by
    have himg : (e.symm : WeakSpace ℝ E →ₗ[ℝ] E) '' convexHull ℝ A' = convexHull ℝ A :=
      LinearMap.image_convexHull (e.symm : WeakSpace ℝ E →ₗ[ℝ] E) A'
    rw [← himg]
    exact ⟨y', hy', rfl⟩
  have hcov := hG A hAX (hA'fin.image _) (hA'ne.image _) hconv
  rcases Set.mem_iUnion₂.mp hcov with ⟨a, ⟨w, hwA', rfl⟩, haG⟩
  refine Set.mem_iUnion₂.mpr ⟨w, hwA', ?_⟩
  exact ⟨e.symm y', haG, by simp [e]⟩

/-- Fan–KKM theorem under weak closedness of all values and weak compactness of a single
value `G x₀` (without requiring separating dual). -/
theorem fkkm_weakClosed_one_weakCompact {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {X : Set E} {G : E → Set E}
    (hG_kkm : IsKKMMapOn X G)
    (hG_closed : ∀ x ∈ X, IsClosed (toWeakSpace ℝ E '' G x))
    {x₀ : E} (hx₀ : x₀ ∈ X) (hG_wc : IsCompact (toWeakSpace ℝ E '' G x₀)) :
    (⋂ x ∈ X, G x).Nonempty := by
  let e := toWeakSpace ℝ E
  let X' : Set (WeakSpace ℝ E) := e '' X
  let G' : WeakSpace ℝ E → Set (WeakSpace ℝ E) := fun w ↦ e '' G (e.symm w)
  have hG'_kkm : IsKKMMapOn X' G' := isKKMMapOn_weakSpace hG_kkm
  let K : Set (WeakSpace ℝ E) := e '' G x₀
  have hK_ne : K.Nonempty := ⟨e x₀, e.symm (e x₀), by
    simpa [e] using hG_kkm.self_mem hx₀, by simp [e]⟩
  have hG'_closed : ∀ w ∈ X', IsClosed (G' w) := by
    rintro w ⟨x, hxX, rfl⟩
    simpa [G', e] using hG_closed x hxX
  have hclosed_K : ∀ w ∈ X', IsClosed (((↑) : K → WeakSpace ℝ E) ⁻¹' G' w) := fun w hw ↦
    (hG'_closed w hw).preimage continuous_subtype_val
  have hfip : ∀ A' ⊆ X', A'.Finite → A'.Nonempty → (⋂ w ∈ A', (G' w ∩ K)).Nonempty := by
    intro A' hA'X hA'fin _
    let B' : Set (WeakSpace ℝ E) := insert (e x₀) A'
    have hB'X : B' ⊆ X' := Set.insert_subset_iff.mpr ⟨⟨x₀, hx₀, rfl⟩, hA'X⟩
    have hB'_closed : ∀ w ∈ B', IsClosed (G' w) := fun w hw ↦ hG'_closed w (hB'X hw)
    obtain ⟨z, hz_inter, -⟩ := hG'_kkm.nonempty_biInter_inter_convexHull hB'X
      (hA'fin.insert (e x₀)) (Set.insert_nonempty (e x₀) A') hB'_closed
    have hzK : z ∈ K := by
      simpa [G', K, e] using Set.mem_iInter₂.mp hz_inter (e x₀) (Set.mem_insert (e x₀) A')
    refine ⟨z, Set.mem_iInter₂.mpr fun w hwA' ↦ ?_⟩
    exact ⟨Set.mem_iInter₂.mp hz_inter w (Set.mem_insert_of_mem (e x₀) hwA'), hzK⟩
  obtain ⟨z, -, hz_all⟩ := exists_mem_forall_mem_of_isCompact_of_fip hK_ne hG_wc hclosed_K hfip
  refine ⟨e.symm z, Set.mem_iInter₂.mpr fun x hxX ↦ ?_⟩
  have hz_mem : z ∈ G' (e x) := hz_all (e x) ⟨x, hxX, rfl⟩
  rcases hz_mem with ⟨u, huG, hueq⟩
  have hu_eq : u = e.symm z := by
    apply e.injective
    simpa [e] using hueq
  rwa [← hu_eq]

/-- Fan–KKM intersection theorem for weakly compact KKM coverings on a real topological vector
space with separating dual. -/
theorem fkkm_weakCompact {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [SeparatingDual ℝ E] {X : Set E} (hX : X.Nonempty) {G : E → Set E}
    (hG_kkm : IsKKMMapOn X G) (hG_wc : ∀ x ∈ X, IsCompact (toWeakSpace ℝ E '' G x)) :
    (⋂ x ∈ X, G x).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hX
  exact fkkm_weakClosed_one_weakCompact hG_kkm (fun x hx ↦ (hG_wc x hx).isClosed) hx₀
    (hG_wc x₀ hx₀)

/-- Fan–KKM intersection theorem phrased via `IsKKMMap`. -/
theorem fkkm_weakCompact_of_isKKMMap {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [SeparatingDual ℝ E]
    {X : Set E} (hX : X.Nonempty) {G : E → Set E} (hG_kkm : IsKKMMap X G)
    (hG_wc : ∀ x ∈ X, IsCompact (toWeakSpace ℝ E '' G x)) :
    (⋂ x ∈ X, G x).Nonempty := by
  have : T2Space E := SeparatingDual.t2Space (R := ℝ)
  exact fkkm_weakCompact hX (isKKMMap_def_eq.mp hG_kkm) hG_wc

end FKKMTheorem

/-! ### Ray Semicontinuity (Hemicontinuity) -/

section SemiContinuity

/-- A mapping $T : E \to F$ is *semicontinuous* (hemicontinuous) on $S \subseteq E$ at $x_0$ if
for every direction $y \in E$ and sequence $t_n \ge 0$ with $x_0 + t_n y \in S$ and
$x_0 + t_n y \to x_0$, we have $T(x_0 + t_n y) \to T(x_0)$. -/
def IsSemiContinuousAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] (S : Set E) (T : E → F) (x₀ : E) : Prop :=
  ∀ y : E, ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n ∧ x₀ + t n • y ∈ S) →
    Tendsto (fun n ↦ x₀ + t n • y) atTop (𝓝 x₀) →
    Tendsto (fun n ↦ T (x₀ + t n • y)) atTop (𝓝 (T x₀))

/-- Definitional unfolding of `IsSemiContinuousAt`. -/
theorem isSemiContinuousAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] (S : Set E) (T : E → F) (x₀ : E) :
    IsSemiContinuousAt S T x₀ ↔
      ∀ y : E, ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n ∧ x₀ + t n • y ∈ S) →
        Tendsto (fun n ↦ x₀ + t n • y) atTop (𝓝 x₀) →
        Tendsto (fun n ↦ T (x₀ + t n • y)) atTop (𝓝 (T x₀)) :=
  Iff.rfl

/-- Logical equivalence characterizing `IsSemiContinuousAt`. -/
@[simp, grind =]
theorem isSemiContinuousAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] {S : Set E} {T : E → F} {x₀ : E} :
    IsSemiContinuousAt S T x₀ ↔
      ∀ y : E, ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n ∧ x₀ + t n • y ∈ S) →
        Tendsto (fun n ↦ x₀ + t n • y) atTop (𝓝 x₀) →
        Tendsto (fun n ↦ T (x₀ + t n • y)) atTop (𝓝 (T x₀)) :=
  Iff.rfl

/-- A mapping $T : E \to F$ is *semicontinuous* on $S \subseteq E$ if it is semicontinuous at
every point of $S$. -/
def IsSemiContinuousOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] (S : Set E) (T : E → F) : Prop :=
  ∀ x₀ ∈ S, IsSemiContinuousAt S T x₀

/-- Definitional unfolding of `IsSemiContinuousOn`. -/
theorem isSemiContinuousOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] (S : Set E) (T : E → F) :
    IsSemiContinuousOn S T ↔ ∀ x₀ ∈ S, IsSemiContinuousAt S T x₀ :=
  Iff.rfl

/-- Logical equivalence characterizing `IsSemiContinuousOn`. -/
@[grind =]
theorem isSemiContinuousOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] {S : Set E} {T : E → F} :
    IsSemiContinuousOn S T ↔ ∀ x₀ ∈ S, IsSemiContinuousAt S T x₀ :=
  Iff.rfl

/-- Extracting pointwise semicontinuity from `IsSemiContinuousOn`. -/
theorem IsSemiContinuousOn.isSemiContinuousAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace F] {S : Set E} {T : E → F}
    (hT : IsSemiContinuousOn S T) {x₀ : E} (hx₀ : x₀ ∈ S) :
    IsSemiContinuousAt S T x₀ :=
  hT x₀ hx₀

/-- A mapping $T : E \to F$ is *weakly semicontinuous* on $S \subseteq E$ at $x_0$ if
`toWeakSpace ℝ F ∘ T` is semicontinuous at $x_0$. -/
def IsWeakSemiContinuousAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (S : Set E) (T : E → F) (x₀ : E) : Prop :=
  IsSemiContinuousAt S (fun x ↦ toWeakSpace ℝ F (T x)) x₀

/-- Definitional unfolding of `IsWeakSemiContinuousAt`. -/
theorem isWeakSemiContinuousAt_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (S : Set E) (T : E → F) (x₀ : E) :
    IsWeakSemiContinuousAt S T x₀ ↔
      IsSemiContinuousAt S (fun x ↦ toWeakSpace ℝ F (T x)) x₀ :=
  Iff.rfl

/-- Unfolding characterization of `IsWeakSemiContinuousAt`. -/
@[simp, grind =]
theorem isWeakSemiContinuousAt_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {S : Set E} {T : E → F} {x₀ : E} :
    IsWeakSemiContinuousAt S T x₀ ↔
      ∀ y : E, ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n ∧ x₀ + t n • y ∈ S) →
        Tendsto (fun n ↦ x₀ + t n • y) atTop (𝓝 x₀) →
        Tendsto (fun n ↦ toWeakSpace ℝ F (T (x₀ + t n • y))) atTop
          (𝓝 (toWeakSpace ℝ F (T x₀))) :=
  Iff.rfl

/-- A mapping $T : E \to F$ is *weakly semicontinuous* on $S \subseteq E$ if it is weakly
semicontinuous at every point of $S$. -/
def IsWeakSemiContinuousOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (S : Set E) (T : E → F) : Prop :=
  ∀ x₀ ∈ S, IsWeakSemiContinuousAt S T x₀

/-- Definitional unfolding of `IsWeakSemiContinuousOn`. -/
theorem isWeakSemiContinuousOn_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    (S : Set E) (T : E → F) :
    IsWeakSemiContinuousOn S T ↔ ∀ x₀ ∈ S, IsWeakSemiContinuousAt S T x₀ :=
  Iff.rfl

/-- Unfolding characterization of `IsWeakSemiContinuousOn`. -/
@[grind =]
theorem isWeakSemiContinuousOn_iff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {S : Set E} {T : E → F} :
    IsWeakSemiContinuousOn S T ↔ ∀ x₀ ∈ S, IsWeakSemiContinuousAt S T x₀ :=
  Iff.rfl

/-- Extracting pointwise weak semicontinuity from `IsWeakSemiContinuousOn`. -/
theorem IsWeakSemiContinuousOn.isWeakSemiContinuousAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {S : Set E} {T : E → F} (hT : IsWeakSemiContinuousOn S T) {x₀ : E} (hx₀ : x₀ ∈ S) :
    IsWeakSemiContinuousAt S T x₀ :=
  hT x₀ hx₀

/-- Filter characterization of `IsSemiContinuousAt` via `𝓝[...] 0` along each ray, valid for any
target topological space `F` (without first-countability on `F`). -/
theorem isSemiContinuousAt_iff_tendsto_nhdsWithin {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace F] {S : Set E} {T : E → F} {x₀ : E} :
    IsSemiContinuousAt S T x₀ ↔
      ∀ y : E, Tendsto (fun t : ℝ ↦ T (x₀ + t • y))
        (𝓝[{t : ℝ | 0 ≤ t ∧ x₀ + t • y ∈ S}] 0) (𝓝 (T x₀)) := by
  constructor
  · intro hT y
    rcases eq_or_ne y 0 with rfl | hy
    · simpa using tendsto_const_nhds
    · refine tendsto_of_seq_tendsto fun t ht ↦ ?_
      rw [tendsto_nhdsWithin_iff, eventually_atTop] at ht
      rcases ht with ⟨ht0, N, hN⟩
      let t' : ℕ → ℝ := fun n ↦ t (n + N)
      have ht'_mem : ∀ n, 0 ≤ t' n ∧ x₀ + t' n • y ∈ S := fun n ↦ hN (n + N) (Nat.le_add_left N n)
      have ht'_0 : Tendsto t' atTop (𝓝 0) := ht0.comp (tendsto_add_atTop_nat N)
      have hlim' : Tendsto (fun n ↦ x₀ + t' n • y) atTop (𝓝 x₀) := by
        simpa using (tendsto_const_nhds (x := x₀)).add (ht'_0.smul (tendsto_const_nhds (x := y)))
      exact (tendsto_add_atTop_iff_nat N).mp (hT y t' ht'_mem hlim')
  · intro hT y t ht hlim
    rcases eq_or_ne y 0 with rfl | hy
    · simpa using tendsto_const_nhds
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hsmul : Tendsto (fun n ↦ t n • y) atTop (𝓝 0) := by
        simpa using hlim.sub (tendsto_const_nhds (x := x₀))
      have hnorm_smul : Tendsto (fun n ↦ ‖t n • y‖) atTop (𝓝 0) := by
        simpa using hsmul.norm
      have ht0 : Tendsto t atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        have hdiv : Tendsto (fun n ↦ ‖t n • y‖ / ‖y‖) atTop (𝓝 (0 / ‖y‖)) :=
          hnorm_smul.div_const ‖y‖
        simp only [zero_div, norm_smul] at hdiv
        simpa [mul_div_cancel_right₀ _ hy_pos.ne'] using hdiv
      have ht_within : Tendsto t atTop (𝓝[{t : ℝ | 0 ≤ t ∧ x₀ + t • y ∈ S}] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 (Eventually.of_forall ht)
      exact (hT y).comp ht_within

/-- Filter characterization of `IsWeakSemiContinuousAt` via `𝓝[...] 0` along each ray. -/
theorem isWeakSemiContinuousAt_iff_tendsto_nhdsWithin {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {S : Set E} {T : E → F} {x₀ : E} :
    IsWeakSemiContinuousAt S T x₀ ↔
      ∀ y : E, Tendsto (fun t : ℝ ↦ toWeakSpace ℝ F (T (x₀ + t • y)))
        (𝓝[{t : ℝ | 0 ≤ t ∧ x₀ + t • y ∈ S}] 0) (𝓝 (toWeakSpace ℝ F (T x₀))) :=
  isSemiContinuousAt_iff_tendsto_nhdsWithin

/-- Continuity within $S$ at $x_0$ implies semicontinuity at $x_0$. -/
theorem isSemiContinuousAt_of_continuousWithinAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace F] {S : Set E} {T : E → F} {x₀ : E}
    (hT : ContinuousWithinAt T S x₀) :
    IsSemiContinuousAt S T x₀ := fun _ _ ht hlim ↦
  hT.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
    (Eventually.of_forall fun n ↦ (ht n).2))

/-- Continuity on $S$ implies semicontinuity on $S$. -/
theorem isSemiContinuousOn_of_continuousOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace F] {S : Set E} {T : E → F} (hT : ContinuousOn T S) :
    IsSemiContinuousOn S T := fun x₀ hx₀ ↦
  isSemiContinuousAt_of_continuousWithinAt (hT x₀ hx₀)

/-- Strong semicontinuity at a point implies weak semicontinuity at that point. -/
theorem IsSemiContinuousAt.isWeakSemiContinuousAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {S : Set E} {T : E → F} {x₀ : E} (hT : IsSemiContinuousAt S T x₀) :
    IsWeakSemiContinuousAt S T x₀ := fun y t ht hlim ↦
  ((toWeakSpaceCLM ℝ F).continuous.tendsto (T x₀)).comp (hT y t ht hlim)

/-- Strong semicontinuity on a set implies weak semicontinuity on that set. -/
theorem IsSemiContinuousOn.isWeakSemiContinuousOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {S : Set E} {T : E → F} (hT : IsSemiContinuousOn S T) :
    IsWeakSemiContinuousOn S T := fun x₀ hx₀ ↦
  (hT x₀ hx₀).isWeakSemiContinuousAt

/-- Weak semicontinuity at a point is equivalent to scalar semicontinuity under every continuous
linear functional in `StrongDual ℝ F`. -/
theorem isWeakSemiContinuousAt_iff_forall_dual {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [AddCommMonoid F] [Module ℝ F] [TopologicalSpace F]
    {S : Set E} {T : E → F} {x₀ : E} :
    IsWeakSemiContinuousAt S T x₀ ↔
      ∀ φ : StrongDual ℝ F, ∀ y : E, ∀ t : ℕ → ℝ,
        (∀ n, 0 ≤ t n ∧ x₀ + t n • y ∈ S) →
        Tendsto (fun n ↦ x₀ + t n • y) atTop (𝓝 x₀) →
        Tendsto (fun n ↦ φ (T (x₀ + t n • y))) atTop (𝓝 (φ (T x₀))) := by
  simp only [isWeakSemiContinuousAt_iff, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  exact ⟨fun h φ y t ht hlim ↦ h y t ht hlim φ, fun h y t ht hlim φ ↦ h φ y t ht hlim⟩

/-- Specialization of weak semicontinuity to dual-valued maps `T : X → StrongDual ℝ X`. -/
theorem isWeakSemiContinuousAt_strongDual_iff {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {S : Set X} {T : X → StrongDual ℝ X} {x₀ : X} :
    IsWeakSemiContinuousAt S T x₀ ↔
      ∀ φ : StrongDual ℝ (StrongDual ℝ X), ∀ y : X, ∀ t : ℕ → ℝ,
        (∀ n, 0 ≤ t n ∧ x₀ + t n • y ∈ S) →
        Tendsto (fun n ↦ x₀ + t n • y) atTop (𝓝 x₀) →
        Tendsto (fun n ↦ φ (T (x₀ + t n • y))) atTop (𝓝 (φ (T x₀))) :=
  isWeakSemiContinuousAt_iff_forall_dual

/-- Weak semicontinuity of `T : E → StrongDual ℝ F` implies pointwise weak-$*$ convergence along
admissible rays. -/
theorem IsWeakSemiContinuousAt.tendsto_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {T : E → StrongDual ℝ F} {x₀ : E}
    (hT : IsWeakSemiContinuousAt S T x₀) (z : F) {y : E} {t : ℕ → ℝ}
    (ht : ∀ n, 0 ≤ t n ∧ x₀ + t n • y ∈ S)
    (hlim : Tendsto (fun n ↦ x₀ + t n • y) atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ T (x₀ + t n • y) z) atTop (𝓝 (T x₀ z)) :=
  isWeakSemiContinuousAt_iff_forall_dual.mp hT (ContinuousLinearMap.apply ℝ ℝ z) y t ht hlim

/-- Weak semicontinuity into a real inner product space $H$ implies convergence of inner products
$\langle T(x_0 + t_n y), z \rangle \to \langle T(x_0), z \rangle$ along admissible rays. -/
theorem IsWeakSemiContinuousAt.tendsto_inner {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set E} {T : E → H} {x₀ : E} (hT : IsWeakSemiContinuousAt S T x₀) (z : H)
    {y : E} {t : ℕ → ℝ} (ht : ∀ n, 0 ≤ t n ∧ x₀ + t n • y ∈ S)
    (hlim : Tendsto (fun n ↦ x₀ + t n • y) atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ ⟪T (x₀ + t n • y), z⟫_ℝ) atTop (𝓝 ⟪T x₀, z⟫_ℝ) := by
  have hdual := isWeakSemiContinuousAt_iff_forall_dual.mp hT
    (InnerProductSpace.toDualMap ℝ H z) y t ht hlim
  simpa [real_inner_comm] using hdual

/-- On a real Hilbert space $H$, weak semicontinuity at a point is equivalent to inner-product
convergence along every admissible ray. -/
theorem isWeakSemiContinuousAt_innerProductSpace_iff {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set E} {T : E → H} {x₀ : E} :
    IsWeakSemiContinuousAt S T x₀ ↔
      ∀ z : H, ∀ y : E, ∀ t : ℕ → ℝ,
        (∀ n, 0 ≤ t n ∧ x₀ + t n • y ∈ S) →
        Tendsto (fun n ↦ x₀ + t n • y) atTop (𝓝 x₀) →
        Tendsto (fun n ↦ ⟪T (x₀ + t n • y), z⟫_ℝ) atTop (𝓝 ⟪T x₀, z⟫_ℝ) := by
  refine ⟨fun h z y t ht hlim ↦ h.tendsto_inner z ht hlim, fun h ↦ ?_⟩
  refine isWeakSemiContinuousAt_iff_forall_dual.mpr fun φ y t ht hlim ↦ ?_
  let z : H := (InnerProductSpace.toDual ℝ H).symm φ
  have hφ : ∀ v : H, φ v = ⟪v, z⟫_ℝ := fun v ↦ by
    have hz : InnerProductSpace.toDual ℝ H z = φ :=
      (InnerProductSpace.toDual ℝ H).apply_symm_apply φ
    rw [← hz, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  simpa [hφ] using h z y t ht hlim

end SemiContinuity

/-! ### Monotonicity and Hilbert-Space Bridge -/

section Monotonicity

/-- Equivalent formulation of `MonotoneOperator.IsDualMonotone` with explicit quantifiers. -/
theorem isDualMonotone_iff_paper {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → Set (StrongDual ℝ X)} :
    MonotoneOperator.IsDualMonotone T ↔
      ∀ x y : X, ∀ u ∈ T x, ∀ v ∈ T y, 0 ≤ (u - v) (x - y) := by
  rw [MonotoneOperator.isDualMonotone_iff]
  exact ⟨fun h x y u hu v hv ↦ h hu hv, fun h x u hu y v hv ↦ h x y u hu v hv⟩

/-- A mapping $L : M \to H$ on a subset $M$ of a real inner product space $H$ is *monotone* if
$\langle L(x) - L(y), x - y \rangle \ge 0$ for all $x, y \in M$. -/
def IsMonotoneOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Set H) (L : M → H) : Prop :=
  ∀ x y : M, 0 ≤ ⟪L x - L y, (x : H) - y⟫_ℝ

/-- Definitional unfolding of `IsMonotoneOn`. -/
theorem isMonotoneOn_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Set H) (L : M → H) :
    IsMonotoneOn M L ↔ ∀ x y : M, 0 ≤ ⟪L x - L y, (x : H) - y⟫_ℝ :=
  Iff.rfl

/-- Logical equivalence characterizing `IsMonotoneOn`. -/
@[simp, grind =]
theorem isMonotoneOn_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} {L : M → H} :
    IsMonotoneOn M L ↔ ∀ x y : M, 0 ≤ ⟪L x - L y, (x : H) - y⟫_ℝ :=
  Iff.rfl

/-- Characterization of `IsMonotoneOn` for the restriction of a total map $L : H \to H$ to a
subset $M \subseteq H$. -/
theorem isMonotoneOn_restrict_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} {L : H → H} :
    IsMonotoneOn M (fun x : M ↦ L x) ↔
      ∀ x ∈ M, ∀ y ∈ M, 0 ≤ ⟪L x - L y, x - y⟫_ℝ :=
  ⟨fun h x hx y hy ↦ h ⟨x, hx⟩ ⟨y, hy⟩, fun h x y ↦ h x.1 x.2 y.1 y.2⟩

/-- Lift of a subset operator $L : M \to H$ on a real Hilbert space $H$ to a set-valued dual
operator $H \to \mathcal{P}(H^*)$ via `InnerProductSpace.toDual ℝ H`, taking empty values outside
$M$. -/
noncomputable def dualOpExtend {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (M : Set H) (L : M → H) (x : H) : Set (StrongDual ℝ H) :=
  {u | ∃ hx : x ∈ M, u = InnerProductSpace.toDual ℝ H (L ⟨x, hx⟩)}

/-- Definitional unfolding of `dualOpExtend`. -/
theorem dualOpExtend_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (M : Set H) (L : M → H) (x : H) :
    dualOpExtend M L x = {u | ∃ hx : x ∈ M, u = InnerProductSpace.toDual ℝ H (L ⟨x, hx⟩)} :=
  (rfl)

/-- Membership characterization for `dualOpExtend`. -/
@[simp, grind =]
theorem mem_dualOpExtend_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M : Set H} {L : M → H} {x : H} {u : StrongDual ℝ H} :
    u ∈ dualOpExtend M L x ↔ ∃ hx : x ∈ M, u = InnerProductSpace.toDual ℝ H (L ⟨x, hx⟩) :=
  Iff.rfl

/-- `dualOpExtend` equals the Fréchet–Riesz pushforward `MonotoneOperator.toDualOp` of the
graph extension of $L$ by `∅` outside $M$. -/
theorem dualOpExtend_eq_toDualOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (M : Set H) (L : M → H) :
    dualOpExtend M L = MonotoneOperator.toDualOp (fun x ↦ {v | ∃ hx : x ∈ M, v = L ⟨x, hx⟩}) := by
  funext x
  ext u
  simp only [mem_dualOpExtend_iff, MonotoneOperator.toDualOp_def, Set.mem_image,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, hu⟩ ↦ ⟨L ⟨x, hx⟩, ⟨hx, rfl⟩, hu.symm⟩,
    fun ⟨v, ⟨hx, hv⟩, hu⟩ ↦ ⟨hx, by rw [← hu, hv]⟩⟩

/-- An operator $L : M \to H$ on a subset $M$ of a real Hilbert space $H$ is monotone in the sense
of `IsMonotoneOn` if and only if its Fréchet–Riesz extension `dualOpExtend M L` satisfies
`MonotoneOperator.IsDualMonotone`. -/
theorem isMonotoneOn_iff_isDualMonotone_extend {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : Set H} {L : M → H} :
    IsMonotoneOn M L ↔ MonotoneOperator.IsDualMonotone (dualOpExtend M L) := by
  rw [isMonotoneOn_iff, MonotoneOperator.isDualMonotone_iff]
  constructor
  · rintro hL x u ⟨hx, rfl⟩ y v ⟨hy, rfl⟩
    have hpair :
        (InnerProductSpace.toDual ℝ H (L ⟨x, hx⟩) -
          InnerProductSpace.toDual ℝ H (L ⟨y, hy⟩)) (x - y) =
          ⟪L ⟨x, hx⟩ - L ⟨y, hy⟩, x - y⟫_ℝ := by
      simp only [sub_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left]
    rw [hpair]
    exact hL ⟨x, hx⟩ ⟨y, hy⟩
  · intro hT x y
    have hpair :
        ⟪L x - L y, (x : H) - y⟫_ℝ =
          (InnerProductSpace.toDual ℝ H (L x) -
            InnerProductSpace.toDual ℝ H (L y)) ((x : H) - y) := by
      simp only [sub_apply, InnerProductSpace.toDual_apply_apply, inner_sub_left]
    rw [hpair]
    exact hT ⟨x.2, rfl⟩ ⟨y.2, rfl⟩

end Monotonicity

end Papers.arxiv_1208_0979

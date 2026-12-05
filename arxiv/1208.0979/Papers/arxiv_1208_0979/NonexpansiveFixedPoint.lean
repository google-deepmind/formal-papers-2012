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

public import Papers.arxiv_1208_0979.KKMAndMonotone

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Minty Variational Inequalities and Fixed Points of Non-expansive Mappings

Formalization of Sections 3 and 4 of Chunyan Yang's *A New Fixed Point Theorem for
Non-expansive Mappings and Its Application* (`arXiv:1208.0979`), establishing Minty's variational
equivalence (Lemma 3.1), the KKM property of Minty sets (Lemma 3.2), existence of variational
inequality solutions on nonempty bounded closed convex subsets of a real Hilbert space
(Lemma 3.3), and the fixed-point theorem for non-expansive mappings on nonempty bounded closed
convex subsets of a real Hilbert space (Theorem 1.3), under standard Lean axioms.

## Main declarations

- **Lemma 3.1 (Minty equivalence)**: `minty_ineq_mp`, `minty_ineq_mpr`, `minty_ineq_iff`,
  `minty_ineq_iff_total`.
- **Lemma 3.2 (KKM property of Minty sets)**: `mintyMonotoneSet`, `mintyMonotoneSetAmb`,
  `isKKMMapOn_mintyMonotoneSet`, `isKKMMap_mintyMonotoneSet`.
- **Lemma 3.3 (Variational inequality existence)**: `mintyLinearSetAmb`,
  `isClosed_toWeakSpace_mintyLinearSetAmb`, `isCompact_toWeakSpace_mintyLinearSetAmb`,
  `exists_minty_variational_solution`.
- **Theorem 1.3 (Non-expansive fixed point theorem)**: `nonexpansive_sub_isMonotoneOn`,
  `nonexpansive_sub_isSemiContinuousOn`, `hilbert_nonexpansive_fixed_point`,
  `hilbert_nonexpansive_fixed_point_mapsTo`, `hilbert_nonexpansive_witness_closedBall`.

## Axioms

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_1208_0979

open Bornology Filter Set Topology
open scoped InnerProductSpace

/-! ### Auxiliary Extension of Subset Operators -/

section Extension

/-- Zero extension of a subset-defined operator `L : M → H` to the ambient space `H`. -/
noncomputable def extendByZero {H : Type*} [Zero H] (M : Set H) (L : M → H) (x : H) : H := by
  classical
  exact if hx : x ∈ M then L ⟨x, hx⟩ else 0

/-- Evaluation of `extendByZero` at a point `x ∈ M`. -/
@[simp, grind =]
theorem extendByZero_of_mem {H : Type*} [Zero H] {M : Set H} (L : M → H) {x : H} (hx : x ∈ M) :
    extendByZero M L x = L ⟨x, hx⟩ := by
  classical
  simp [extendByZero, hx]

/-- Evaluation of `extendByZero` outside `M`. -/
@[simp]
theorem extendByZero_of_notMem {H : Type*} [Zero H] {M : Set H} (L : M → H) {x : H}
    (hx : x ∉ M) :
    extendByZero M L x = 0 := by
  classical
  simp [extendByZero, hx]

end Extension

/-! ### Lemma 3.1: Minty's Variational Inequality Equivalence -/

section Lemma3_1

/-- Forward direction of Lemma 3.1: if `L : M → H` is monotone (`IsMonotoneOn M L`) and
`x₀ ∈ M` satisfies `0 ≤ ⟪L ⟨x₀, hx₀⟩, y - x₀⟫_ℝ` for all `y ∈ M`, then `0 ≤ ⟪L y, y - x₀⟫_ℝ`
for all `y ∈ M`. -/
theorem minty_ineq_mp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} {L : M → H} (hL_mono : IsMonotoneOn M L)
    {x₀ : H} (hx₀ : x₀ ∈ M)
    (h : ∀ y : M, 0 ≤ ⟪L ⟨x₀, hx₀⟩, (y : H) - x₀⟫_ℝ) :
    ∀ y : M, 0 ≤ ⟪L y, (y : H) - x₀⟫_ℝ := by
  intro y
  have hmono : 0 ≤ ⟪L y - L ⟨x₀, hx₀⟩, (y : H) - x₀⟫_ℝ :=
    (isMonotoneOn_iff.mp hL_mono) y ⟨x₀, hx₀⟩
  rw [inner_sub_left] at hmono
  linarith [h y]

/-- Reverse direction of Lemma 3.1: if `M` is convex, `extendByZero M L` is weakly
semicontinuous at `x₀ ∈ M`, and `0 ≤ ⟪L y, y - x₀⟫_ℝ` for all `y ∈ M`, then
`0 ≤ ⟪L ⟨x₀, hx₀⟩, y - x₀⟫_ℝ` for all `y ∈ M`. -/
theorem minty_ineq_mpr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} (hM_conv : Convex ℝ M) {L : M → H}
    {x₀ : H} (hx₀ : x₀ ∈ M)
    (hL_semi : IsWeakSemiContinuousAt M (extendByZero M L) x₀)
    (h : ∀ y : M, 0 ≤ ⟪L y, (y : H) - x₀⟫_ℝ) :
    ∀ y : M, 0 ≤ ⟪L ⟨x₀, hx₀⟩, (y : H) - x₀⟫_ℝ := by
  intro u
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by
    dsimp [t]
    positivity
  have ht_le_one : ∀ n : ℕ, t n ≤ 1 := fun n ↦ by
    dsimp [t]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ht_tendsto : Tendsto t atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let y : ℕ → H := fun n ↦ x₀ + t n • ((u : H) - x₀)
  have hy_mem : ∀ n : ℕ, y n ∈ M := fun n ↦ by
    have hcomb : y n = (1 - t n) • x₀ + t n • (u : H) := by
      dsimp [y]
      module
    rw [hcomb]
    exact hM_conv hx₀ u.2 (sub_nonneg.mpr (ht_le_one n)) (ht_pos n).le (sub_add_cancel 1 (t n))
  have hy_tendsto : Tendsto y atTop (𝓝 x₀) := by
    have hlim : Tendsto (fun n ↦ x₀ + t n • ((u : H) - x₀)) atTop
        (𝓝 (x₀ + (0 : ℝ) • ((u : H) - x₀))) :=
      tendsto_const_nhds.add (ht_tendsto.smul tendsto_const_nhds)
    simpa [y] using hlim
  have hinner_nonneg : ∀ n : ℕ, 0 ≤ ⟪extendByZero M L (y n), (u : H) - x₀⟫_ℝ := fun n ↦ by
    have hstep := h ⟨y n, hy_mem n⟩
    have hdiff : y n - x₀ = t n • ((u : H) - x₀) := by
      dsimp [y]
      abel
    rw [← extendByZero_of_mem L (hy_mem n), hdiff, inner_smul_right] at hstep
    exact nonneg_of_mul_nonneg_right hstep (ht_pos n)
  have hinner_tendsto :
      Tendsto (fun n ↦ ⟪extendByZero M L (y n), (u : H) - x₀⟫_ℝ) atTop
        (𝓝 ⟪extendByZero M L x₀, (u : H) - x₀⟫_ℝ) :=
    hL_semi.tendsto_inner ((u : H) - x₀) (fun n ↦ ⟨(ht_pos n).le, hy_mem n⟩) hy_tendsto
  have hlim_nonneg : 0 ≤ ⟪extendByZero M L x₀, (u : H) - x₀⟫_ℝ :=
    ge_of_tendsto' hinner_tendsto hinner_nonneg
  simpa [extendByZero_of_mem L hx₀] using hlim_nonneg

/-- **Lemma 3.1**: Let `M` be a bounded closed convex subset of a real Hilbert space `H` and
`L : M → H` a monotone semicontinuous mapping. For `x₀ ∈ M`,
`⟪L x₀, y - x₀⟫_ℝ ≥ 0` for all `y ∈ M` if and only if `⟪L y, y - x₀⟫_ℝ ≥ 0` for all `y ∈ M`.
-/
theorem minty_ineq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} (hM_conv : Convex ℝ M) {L : M → H}
    (hL_mono : IsMonotoneOn M L)
    (hL_semi : IsSemiContinuousOn M (extendByZero M L))
    {x₀ : H} (hx₀ : x₀ ∈ M) :
    (∀ y : M, 0 ≤ ⟪L ⟨x₀, hx₀⟩, (y : H) - x₀⟫_ℝ) ↔
      (∀ y : M, 0 ≤ ⟪L y, (y : H) - x₀⟫_ℝ) :=
  ⟨minty_ineq_mp hL_mono hx₀,
    minty_ineq_mpr hM_conv hx₀ ((isSemiContinuousOn_iff.mp hL_semi) x₀ hx₀).isWeakSemiContinuousAt⟩

/-- Total-operator version of Lemma 3.1 for `L : H → H` on a convex subset `M ⊆ H`. -/
theorem minty_ineq_iff_total {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} (hM_conv : Convex ℝ M) {L : H → H}
    (hL_mono : IsMonotoneOn M (fun x : M ↦ L x))
    (hL_semi : IsSemiContinuousOn M L)
    {x₀ : H} (hx₀ : x₀ ∈ M) :
    (∀ y ∈ M, 0 ≤ ⟪L x₀, y - x₀⟫_ℝ) ↔ (∀ y ∈ M, 0 ≤ ⟪L y, y - x₀⟫_ℝ) := by
  have hsemi_ext : IsSemiContinuousOn M (extendByZero M (fun x : M ↦ L x)) := by
    rw [isSemiContinuousOn_iff] at hL_semi ⊢
    intro z hz
    rw [isSemiContinuousAt_iff]
    intro y t ht hlim
    have hfun : (fun n ↦ extendByZero M (fun x : M ↦ L x) (z + t n • y)) =
        fun n ↦ L (z + t n • y) := by
      funext n
      rw [extendByZero_of_mem _ (ht n).2]
    rw [hfun, extendByZero_of_mem _ hz]
    exact (isSemiContinuousAt_iff.mp (hL_semi z hz)) y t ht hlim
  have hequiv := minty_ineq_iff hM_conv hL_mono hsemi_ext hx₀
  exact ⟨fun h y hy ↦ hequiv.mp (fun u ↦ h u.1 u.2) ⟨y, hy⟩,
    fun h y hy ↦ hequiv.mpr (fun u ↦ h u.1 u.2) ⟨y, hy⟩⟩

end Lemma3_1

/-! ### Lemma 3.2: KKM Property of Minty Sets -/

section Lemma3_2

/-- The Minty set `P(y) = {x ∈ M | ⟪L(x), x - y⟫_ℝ ≤ 0}` as a subset of `M`. -/
@[expose] def mintyMonotoneSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Set H) (L : M → H) (y : M) : Set M :=
  {x : M | ⟪L x, (x : H) - y⟫_ℝ ≤ 0}

/-- Definitional unfolding of `mintyMonotoneSet`. -/
theorem mintyMonotoneSet_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Set H) (L : M → H) (y : M) :
    mintyMonotoneSet M L y = {x : M | ⟪L x, (x : H) - y⟫_ℝ ≤ 0} :=
  rfl

/-- Membership characterization for `mintyMonotoneSet`. -/
@[simp, grind =]
theorem mem_mintyMonotoneSet_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} {L : M → H} {y x : M} :
    x ∈ mintyMonotoneSet M L y ↔ ⟪L x, (x : H) - y⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- Ambient-space Minty set `P(y) = {x ∈ M | ⟪L(x), x - y⟫_ℝ ≤ 0}` for `y : H`. -/
@[expose] def mintyMonotoneSetAmb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Set H) (L : M → H) (y : H) : Set H :=
  {x : H | ∃ hx : x ∈ M, ⟪L ⟨x, hx⟩, x - y⟫_ℝ ≤ 0}

/-- Definitional unfolding of `mintyMonotoneSetAmb`. -/
theorem mintyMonotoneSetAmb_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Set H) (L : M → H) (y : H) :
    mintyMonotoneSetAmb M L y = {x : H | ∃ hx : x ∈ M, ⟪L ⟨x, hx⟩, x - y⟫_ℝ ≤ 0} :=
  rfl

/-- Membership characterization for `mintyMonotoneSetAmb`. -/
@[simp, grind =]
theorem mem_mintyMonotoneSetAmb_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} {L : M → H} {y x : H} :
    x ∈ mintyMonotoneSetAmb M L y ↔ ∃ hx : x ∈ M, ⟪L ⟨x, hx⟩, x - y⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- **Lemma 3.2**: For any convex subset `M` of a real Hilbert space `H` and any mapping
`L : M → H`, the Minty correspondence `y ↦ {x ∈ M | ⟪L(x), x - y⟫_ℝ ≤ 0}` is a KKM mapping on `M`
in the sense of `IsKKMMapOn`. -/
theorem isKKMMapOn_mintyMonotoneSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} (hM_conv : Convex ℝ M) (L : M → H) :
    IsKKMMapOn M (mintyMonotoneSetAmb M L) := by
  intro A hAM _ _ xbar hxbar_hull
  have hxbar_M : xbar ∈ M := convexHull_min hAM hM_conv hxbar_hull
  by_contra hxbar_not_union
  rw [Set.mem_iUnion₂] at hxbar_not_union
  push Not at hxbar_not_union
  have hstrict : ∀ y ∈ A, 0 < ⟪L ⟨xbar, hxbar_M⟩, xbar - y⟫_ℝ := fun y hyA ↦ by
    have hnot := hxbar_not_union y hyA
    rw [mem_mintyMonotoneSetAmb_iff] at hnot
    push Not at hnot
    exact hnot hxbar_M
  let T : Set H := {y : H | 0 < ⟪L ⟨xbar, hxbar_M⟩, xbar - y⟫_ℝ}
  have hT_conv : Convex ℝ T := by
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hy₁' : 0 < ⟪L ⟨xbar, hxbar_M⟩, xbar - y₁⟫_ℝ := hy₁
    have hy₂' : 0 < ⟪L ⟨xbar, hxbar_M⟩, xbar - y₂⟫_ℝ := hy₂
    change 0 < ⟪L ⟨xbar, hxbar_M⟩, xbar - (a • y₁ + b • y₂)⟫_ℝ
    have hdecomp : xbar - (a • y₁ + b • y₂) = a • (xbar - y₁) + b • (xbar - y₂) := by
      calc
        xbar - (a • y₁ + b • y₂) = (a + b) • xbar - (a • y₁ + b • y₂) := by rw [hab, one_smul]
        _ = a • (xbar - y₁) + b • (xbar - y₂) := by module
    rw [hdecomp, inner_add_right, inner_smul_right, inner_smul_right]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab
      subst hab
      simpa using hy₂'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hy₁') (mul_nonneg hb (le_of_lt hy₂'))
  have hxbar_T : xbar ∈ T := convexHull_min (fun y hy ↦ hstrict y hy) hT_conv hxbar_hull
  change 0 < ⟪L ⟨xbar, hxbar_M⟩, xbar - xbar⟫_ℝ at hxbar_T
  rw [sub_self, inner_zero_right] at hxbar_T
  exact lt_irrefl 0 hxbar_T

/-- **Lemma 3.2** (closed-convex-hull form `IsKKMMap`): for any convex subset `M` of a real
Hilbert space `H` and any `L : M → H`, `mintyMonotoneSetAmb M L` satisfies `IsKKMMap M`. -/
theorem isKKMMap_mintyMonotoneSet {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} (hM_conv : Convex ℝ M) (L : M → H) :
    IsKKMMap M (mintyMonotoneSetAmb M L) :=
  isKKMMap_def_eq.mpr (isKKMMapOn_mintyMonotoneSet hM_conv L)

end Lemma3_2

/-! ### Lemma 3.3: Existence of Minty Variational Inequality Solutions -/

section Lemma3_3

/-- The linearized Minty set `J(y) = {x ∈ M | ⟪L(y), x - y⟫_ℝ ≤ 0}` for `y : H`. -/
@[expose] def mintyLinearSetAmb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Set H) (L : M → H) (y : H) : Set H :=
  {x : H | x ∈ M ∧ ⟪extendByZero M L y, x - y⟫_ℝ ≤ 0}

/-- Definitional unfolding of `mintyLinearSetAmb`. -/
theorem mintyLinearSetAmb_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (M : Set H) (L : M → H) (y : H) :
    mintyLinearSetAmb M L y = {x : H | x ∈ M ∧ ⟪extendByZero M L y, x - y⟫_ℝ ≤ 0} :=
  rfl

/-- Membership characterization for `mintyLinearSetAmb`. -/
@[simp, grind =]
theorem mem_mintyLinearSetAmb_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} {L : M → H} {y x : H} :
    x ∈ mintyLinearSetAmb M L y ↔ x ∈ M ∧ ⟪extendByZero M L y, x - y⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- By monotonicity of `L`, `mintyMonotoneSetAmb M L y ⊆ mintyLinearSetAmb M L y` for all
`y ∈ M`. -/
theorem mintyMonotoneSetAmb_subset_mintyLinearSetAmb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Set H} {L : M → H} (hL_mono : IsMonotoneOn M L)
    {y : H} (hy : y ∈ M) :
    mintyMonotoneSetAmb M L y ⊆ mintyLinearSetAmb M L y := by
  rintro x ⟨hxM, hxP⟩
  refine ⟨hxM, ?_⟩
  rw [extendByZero_of_mem L hy]
  have hmono : 0 ≤ ⟪L ⟨x, hxM⟩ - L ⟨y, hy⟩, x - y⟫_ℝ :=
    (isMonotoneOn_iff.mp hL_mono) ⟨x, hxM⟩ ⟨y, hy⟩
  rw [inner_sub_left] at hmono
  linarith

/-- The linearized Minty correspondence `mintyLinearSetAmb M L` is a KKM mapping on `M`. -/
theorem isKKMMapOn_mintyLinearSetAmb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} (hM_conv : Convex ℝ M) {L : M → H} (hL_mono : IsMonotoneOn M L) :
    IsKKMMapOn M (mintyLinearSetAmb M L) :=
  (isKKMMapOn_mintyMonotoneSet hM_conv L).mono_correspondence
    fun _ hy ↦ mintyMonotoneSetAmb_subset_mintyLinearSetAmb hL_mono hy

/-- For any `y : H`, `mintyLinearSetAmb M L y` is weakly closed when `M` is closed and convex in
a real Hilbert space `H`. -/
theorem isClosed_toWeakSpace_mintyLinearSetAmb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : Set H}
    (hM_closed : IsClosed M) (hM_conv : Convex ℝ M) (L : M → H) (y : H) :
    IsClosed (toWeakSpace ℝ H '' mintyLinearSetAmb M L y) := by
  let φ : StrongDual ℝ H := InnerProductSpace.toDual ℝ H (extendByZero M L y)
  let H₀ : Set H := {x : H | φ (x - y) ≤ 0}
  have heq : mintyLinearSetAmb M L y = M ∩ H₀ := by
    ext x
    simp [mintyLinearSetAmb, H₀, φ]
  have hM_weak_closed : IsClosed (toWeakSpace ℝ H '' M) := by
    rw [← hM_closed.closure_eq, hM_conv.toWeakSpace_closure ℝ]
    exact isClosed_closure
  have hH₀_weak_closed : IsClosed (toWeakSpace ℝ H '' H₀) := by
    have himg : toWeakSpace ℝ H '' H₀ =
        {w : WeakSpace ℝ H | φ ((toWeakSpace ℝ H).symm w - y) ≤ 0} := by
      ext w
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [H₀] using hx
      · intro hw
        exact ⟨(toWeakSpace ℝ H).symm w, hw, by simp⟩
    rw [himg]
    have hcont : Continuous (fun w : WeakSpace ℝ H ↦ φ ((toWeakSpace ℝ H).symm w - y)) := by
      have heval : (fun w : WeakSpace ℝ H ↦ φ ((toWeakSpace ℝ H).symm w - y)) =
          fun w : WeakSpace ℝ H ↦ WeakBilin.eval (topDualPairing ℝ H).flip φ w - φ y := by
        funext w
        rw [map_sub]
        rfl
      rw [heval]
      exact (WeakBilin.eval_continuous (topDualPairing ℝ H).flip φ).sub continuous_const
    exact isClosed_le hcont continuous_const
  have himg_inter : toWeakSpace ℝ H '' (M ∩ H₀) =
      (toWeakSpace ℝ H '' M) ∩ (toWeakSpace ℝ H '' H₀) :=
    Set.image_inter (toWeakSpace ℝ H).injective
  rw [heq, himg_inter]
  exact hM_weak_closed.inter hH₀_weak_closed

/-- For any `y : H`, `mintyLinearSetAmb M L y` is weakly compact when `M` is closed, bounded,
and convex in a real Hilbert space `H`. -/
theorem isCompact_toWeakSpace_mintyLinearSetAmb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : Set H}
    (hM_closed : IsClosed M) (hM_conv : Convex ℝ M) (hM_bdd : IsBounded M)
    (L : M → H) (y : H) :
    IsCompact (toWeakSpace ℝ H '' mintyLinearSetAmb M L y) := by
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
    intro Φ
    let toD : H →L[ℝ] StrongDual ℝ H :=
      (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
    let ψ : StrongDual ℝ H := Φ.comp toD
    refine ⟨(InnerProductSpace.toDual ℝ H).symm ψ, ?_⟩
    ext φ
    let z : H := (InnerProductSpace.toDual ℝ H).symm φ
    have hz : InnerProductSpace.toDual ℝ H z = φ :=
      (InnerProductSpace.toDual ℝ H).apply_symm_apply φ
    change φ ((InnerProductSpace.toDual ℝ H).symm ψ) = Φ φ
    rw [← hz, InnerProductSpace.toDual_apply_apply, real_inner_comm,
      InnerProductSpace.toDual_symm_apply]
    rfl
  have hM_weak_comp : IsCompact (toWeakSpace ℝ H '' M) :=
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      hrefl hM_closed hM_conv hM_bdd
  have hsub : toWeakSpace ℝ H '' mintyLinearSetAmb M L y ⊆ toWeakSpace ℝ H '' M :=
    Set.image_mono fun _ hx ↦ hx.1
  exact hM_weak_comp.of_isClosed_subset
    (isClosed_toWeakSpace_mintyLinearSetAmb hM_closed hM_conv L y) hsub

/-- **Lemma 3.3**: Let `M` be a nonempty bounded closed convex subset of a real Hilbert space `H`,
and `L : M → H` a semicontinuous monotone mapping. Then there exists `x₀ ∈ M` such that
`⟪L ⟨x₀, hx₀⟩, x₀ - y⟫_ℝ ≤ 0` for all `y ∈ M`. -/
theorem exists_minty_variational_solution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : Set H}
    (hM_ne : M.Nonempty) (hM_bdd : IsBounded M) (hM_closed : IsClosed M) (hM_conv : Convex ℝ M)
    {L : M → H} (hL_mono : IsMonotoneOn M L)
    (hL_semi : IsSemiContinuousOn M (extendByZero M L)) :
    ∃ (x₀ : H) (hx₀ : x₀ ∈ M), ∀ y : M, ⟪L ⟨x₀, hx₀⟩, x₀ - (y : H)⟫_ℝ ≤ 0 := by
  obtain ⟨x₀, hx₀_inter⟩ := fkkm_weakCompact hM_ne
    (isKKMMapOn_mintyLinearSetAmb hM_conv hL_mono)
    (fun y _ ↦ isCompact_toWeakSpace_mintyLinearSetAmb hM_closed hM_conv hM_bdd L y)
  obtain ⟨y₀, hy₀⟩ := hM_ne
  have hx₀_J₀ := Set.mem_iInter₂.mp hx₀_inter y₀ hy₀
  have hx₀M : x₀ ∈ M := hx₀_J₀.1
  have hlin : ∀ y : M, 0 ≤ ⟪L y, (y : H) - x₀⟫_ℝ := fun y ↦ by
    have hx₀_Jy := Set.mem_iInter₂.mp hx₀_inter y.1 y.2
    have hle : ⟪L y, x₀ - (y : H)⟫_ℝ ≤ 0 := by
      simpa [extendByZero_of_mem L y.2] using hx₀_Jy.2
    have hneg : x₀ - (y : H) = -((y : H) - x₀) := by abel
    rw [hneg, inner_neg_right] at hle
    linarith
  have hmon : ∀ y : M, 0 ≤ ⟪L ⟨x₀, hx₀M⟩, (y : H) - x₀⟫_ℝ :=
    (minty_ineq_iff hM_conv hL_mono hL_semi hx₀M).mpr hlin
  refine ⟨x₀, hx₀M, fun y ↦ ?_⟩
  have hneg : x₀ - (y : H) = -((y : H) - x₀) := by abel
  rw [hneg, inner_neg_right]
  linarith [hmon y]

end Lemma3_3

/-! ### Section 4 & Theorem 1.3: Fixed Point Theorem for Non-expansive Mappings -/

section Theorem1_3

/-- If `A : M → M` is non-expansive on a subset `M` of a real inner product space `H`, then
`L(x) = x - A(x)` is monotone on `M`. -/
theorem nonexpansive_sub_isMonotoneOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} {A : M → M}
    (hA : ∀ x y : M, ‖(A x : H) - A y‖ ≤ ‖(x : H) - y‖) :
    IsMonotoneOn M (fun x : M ↦ (x : H) - A x) := by
  rw [isMonotoneOn_iff]
  intro x y
  have hdecomp :
      ((x : H) - A x) - ((y : H) - A y) = ((x : H) - y) - ((A x : H) - A y) := by
    abel
  rw [hdecomp, inner_sub_left, real_inner_self_eq_norm_sq]
  have hcs : ⟪(A x : H) - A y, (x : H) - y⟫_ℝ ≤ ‖(A x : H) - A y‖ * ‖(x : H) - y‖ :=
    real_inner_le_norm _ _
  have hmul : ‖(A x : H) - A y‖ * ‖(x : H) - y‖ ≤ ‖(x : H) - y‖ * ‖(x : H) - y‖ :=
    mul_le_mul_of_nonneg_right (hA x y) (norm_nonneg _)
  nlinarith

/-- If `A : M → M` is non-expansive on a subset `M` of a real inner product space `H`, then
`extendByZero M (fun x : M ↦ x - A x)` is semicontinuous on `M`. -/
theorem nonexpansive_sub_isSemiContinuousOn {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Set H} {A : M → M}
    (hA : ∀ x y : M, ‖(A x : H) - A y‖ ≤ ‖(x : H) - y‖) :
    IsSemiContinuousOn M (extendByZero M (fun x : M ↦ (x : H) - A x)) := by
  have hcont : ContinuousOn (extendByZero M (fun x : M ↦ (x : H) - A x)) M := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / 2, half_pos hε, fun y hy hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy
    rw [dist_eq_norm, extendByZero_of_mem _ hx, extendByZero_of_mem _ hy]
    have hdecomp : ((y : H) - A ⟨y, hy⟩) - ((x : H) - A ⟨x, hx⟩) =
        (y - x) - ((A ⟨y, hy⟩ : H) - A ⟨x, hx⟩) := by
      abel
    rw [hdecomp]
    calc
      ‖(y - x) - ((A ⟨y, hy⟩ : H) - A ⟨x, hx⟩)‖
          ≤ ‖y - x‖ + ‖(A ⟨y, hy⟩ : H) - A ⟨x, hx⟩‖ := norm_sub_le _ _
      _ ≤ ‖y - x‖ + ‖y - x‖ := add_le_add_right (hA ⟨y, hy⟩ ⟨x, hx⟩) _
      _ < ε / 2 + ε / 2 := add_lt_add hxy hxy
      _ = ε := add_halves ε
  exact isSemiContinuousOn_of_continuousOn hcont

/-- **Theorem 1.3**: Let `M` be a nonempty bounded closed convex subset of a real Hilbert space
`H`, and let `A : M → M` be a non-expansive mapping (`‖A x - A y‖ ≤ ‖x - y‖` for all
`x, y ∈ M`). Then `A` has at least one fixed point `x₀ ∈ M`. -/
theorem hilbert_nonexpansive_fixed_point {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : Set H}
    (hM_ne : M.Nonempty) (hM_bdd : IsBounded M) (hM_closed : IsClosed M) (hM_conv : Convex ℝ M)
    (A : M → M) (hA : ∀ x y : M, ‖(A x : H) - A y‖ ≤ ‖(x : H) - y‖) :
    ∃ x₀ : M, A x₀ = x₀ := by
  obtain ⟨x₀, hx₀M, hvar⟩ := exists_minty_variational_solution hM_ne hM_bdd hM_closed hM_conv
    (nonexpansive_sub_isMonotoneOn hA) (nonexpansive_sub_isSemiContinuousOn hA)
  let x₀' : M := ⟨x₀, hx₀M⟩
  have hstep := hvar (A x₀')
  have hnorm_sq : ‖x₀ - (A x₀' : H)‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    exact hstep
  have hnorm_zero : ‖x₀ - (A x₀' : H)‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (x₀ - (A x₀' : H))]) (norm_nonneg _)
  have hval_eq : (A x₀' : H) = x₀ := (sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)).symm
  exact ⟨x₀', Subtype.ext hval_eq⟩

/-- **Theorem 1.3** (ambient self-map formulation): if `A : H → H` maps a nonempty bounded closed
convex subset `M` of a real Hilbert space `H` into itself and is non-expansive on `M`, then `A`
has a fixed point `x₀ ∈ M`. -/
theorem hilbert_nonexpansive_fixed_point_mapsTo {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {M : Set H}
    (hM_ne : M.Nonempty) (hM_bdd : IsBounded M) (hM_closed : IsClosed M) (hM_conv : Convex ℝ M)
    {A : H → H} (hA_maps : Set.MapsTo A M M)
    (hA_nonexp : ∀ x ∈ M, ∀ y ∈ M, ‖A x - A y‖ ≤ ‖x - y‖) :
    ∃ x₀ ∈ M, A x₀ = x₀ := by
  let A_sub : M → M := fun x ↦ ⟨A x.1, hA_maps x.2⟩
  obtain ⟨x₀, hx₀⟩ := hilbert_nonexpansive_fixed_point hM_ne hM_bdd hM_closed hM_conv A_sub
    fun x y ↦ hA_nonexp x.1 x.2 y.1 y.2
  exact ⟨x₀.1, x₀.2, congrArg Subtype.val hx₀⟩

end Theorem1_3

/-! ### Positive Non-vacuity Witness -/

section Witness

/-- Positive non-vacuity witness for Theorem 1.3 on an arbitrary real Hilbert space `H`:
negation `x ↦ -x` on the closed unit ball `Metric.closedBall (0 : H) 1` is a non-contractive
isometry (Lipschitz constant `1`, so Theorem 1.1 does not apply) that admits the fixed point `0`.
-/
theorem hilbert_nonexpansive_witness_closedBall (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] :
    ∃ x₀ ∈ Metric.closedBall (0 : H) 1, -x₀ = x₀ := by
  refine hilbert_nonexpansive_fixed_point_mapsTo
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    Metric.isBounded_closedBall
    Metric.isClosed_closedBall
    (convex_closedBall (0 : H) 1)
    (fun x hx ↦ by simpa using hx)
    (fun x _ y _ ↦ ?_)
  have hneg : -x - -y = -(x - y) := by abel
  rw [hneg, norm_neg]

end Witness

end Papers.arxiv_1208_0979

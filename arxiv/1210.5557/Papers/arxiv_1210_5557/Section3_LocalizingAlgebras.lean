module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafa Espínola, Miguel Lacruz, "Applications
   of fixed point theorems in the theory of invariant subspaces", arXiv:1210.5557,
   https://arxiv.org/abs/1210.5557. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarAlgebra.Calkin
public import PaperLib.Analysis.InvariantSubspace.Localizing
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_1210_5557.Section1_Introduction
public import TauCeti.Analysis.Normed.Lp.Basic

import PaperLib.Topology.FixedPoint.FanGlicksberg
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Papers.arxiv_1210_5557.Section2_CompactAlgebras
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Module.Dual.Submodule
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# Section 3: Invariant Subspaces for Localizing Algebras

Formalization of Section 3 (`\label{local}`, lines 257–323) of Rafa Espínola and Miguel Lacruz,
*Applications of fixed point theorems in the theory of invariant subspaces* (`arXiv:1210.5557`).

## Main declarations

* `Papers.arxiv_1210_5557.IsUpperSemicontinuous`,
  `Papers.arxiv_1210_5557.isUpperSemicontinuous_iff_netLimits`, and
  `Papers.arxiv_1210_5557.kyFan_fixedPoint`: upper semicontinuity, its net-limit
  characterization on compact Hausdorff spaces with closed values (together with counterexamples on
  `ℝ` and `[0, 1]` when compactness or closed values are omitted), and the Ky Fan fixed-point
  theorem.
* `Papers.arxiv_1210_5557.IsStronglyCompact`, `Papers.arxiv_1210_5557.IsEssentiallyNormal`,
  `Papers.arxiv_1210_5557.IsLocalizing`, `Papers.arxiv_1210_5557.adjointAlgebra`, and
  `Papers.arxiv_1210_5557.IsWStarOTClosed`: strong compactness, essential normality, localizing
  algebras, adjoint subalgebras, and weak-\* operator closedness, plus the compact dense-range
  and compact-containing criteria.
* `Papers.arxiv_1210_5557.proposition_translocal` (`Prop \ref{translocal}`) and
  `Papers.arxiv_1210_5557.theorem_multi` (`Thm \ref{multi}`): the scaling lemma for transitive
  localizing algebras and the Lomonosov–Radjavi–Troitsky fixed-point and invariant-subspace
  theorems.
* `Papers.arxiv_1210_5557.cor_sclocal_adjoint_inclusion_strict_lp1`: explicit `lp 1`
  counterexample to the proof step of `Cor \ref{sclocal}` identifying `{T*}'` with `({T}')*`
  without reflexivity.
* `Papers.arxiv_1210_5557.corollary_sclocal_reflexive`,
  `Papers.arxiv_1210_5557.corollary_sclocal_adjoint`, and
  `Papers.arxiv_1210_5557.remark_compact_denseRange_hypotheses`: repaired statements of
  `Cor \ref{sclocal}` (under reflexivity, and directly via the adjoint subalgebra `{T}'*`), plus
  the concluding remark for compact operators with dense range.
* `Papers.arxiv_1210_5557.section3_lp2_witness`: non-vacuity witness on `lp (fun _ : ℕ ↦ ℂ) 2`.

## Source correspondence

Corresponds to `espinola_lacruz.tex`, Section 3 (`\label{local}`,
lines 257–323).

## Formalization Notes

1. Line 259 states that on an arbitrary topological space `Ω`, upper semicontinuity of `Φ` is
   equivalent to closedness under net limits; this equivalence requires compactness of `Ω`
   (counterexample on `ℝ`: `not_isUpperSemicontinuous_of_netLimits_real`) and closedness of the
   values `Φ x` (counterexample on `[0, 1]`: `not_netLimits_of_isUpperSemicontinuous_Icc`).
2. The proof of `Cor \ref{sclocal}` (line 319) invokes `Thm \ref{multi}` for `ℛ = {T}'` from the
   assumption that `{T*}'` is localizing and (by contradiction) transitive, implicitly identifying
   `({T}')*` with `{T*}'`. Without reflexivity this inclusion can be strict even under the stated
   hypotheses (`cor_sclocal_adjoint_inclusion_strict_lp1` on `lp 1`); adding reflexivity
   (`corollary_sclocal_reflexive`) or hypothesis directly on `({T}')*` (`corollary_sclocal_adjoint`)
   restores the theorem.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1210_5557

universe u

section KyFan

/-- A set-valued map `Φ : Ω → Set Ω` on a topological space `Ω` is *upper semicontinuous* if
whenever `U` is open with `Φ x₀ ⊆ U`, there exists a neighborhood `V` of `x₀` such that
`Φ x ⊆ U` for all `x ∈ V`. -/
def IsUpperSemicontinuous {Ω : Type*} [TopologicalSpace Ω] (Φ : Ω → Set Ω) : Prop :=
  ∀ x₀ : Ω, ∀ U : Set Ω, IsOpen U → Φ x₀ ⊆ U → ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, Φ x ⊆ U

/-- Definitional unfolding of `IsUpperSemicontinuous`. -/
lemma isUpperSemicontinuous_def {Ω : Type*} [TopologicalSpace Ω] (Φ : Ω → Set Ω) :
    IsUpperSemicontinuous Φ ↔
      ∀ x₀ : Ω, ∀ U : Set Ω, IsOpen U → Φ x₀ ⊆ U → ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, Φ x ⊆ U :=
  Iff.rfl

/-- `IsUpperSemicontinuous Φ` agrees with Mathlib's `UpperHemicontinuous Φ`. -/
theorem isUpperSemicontinuous_iff_upperHemicontinuous {Ω : Type*} [TopologicalSpace Ω]
    (Φ : Ω → Set Ω) :
    IsUpperSemicontinuous Φ ↔ UpperHemicontinuous Φ := by
  rw [isUpperSemicontinuous_def, upperHemicontinuous_iff_forall_isOpen]
  constructor
  · intro h x₀ U hU hΦ
    rcases h x₀ U hU hΦ with ⟨V, hV, hsub⟩
    exact eventually_iff_exists_mem.mpr ⟨V, hV, hsub⟩
  · intro h x₀ U hU hΦ
    exact eventually_iff_exists_mem.mp (h x₀ U hU hΦ)

/-- Equivalence with `UpperHemicontinuousOn Φ Set.univ`. -/
theorem isUpperSemicontinuous_iff_upperHemicontinuousOn_univ {Ω : Type*} [TopologicalSpace Ω]
    (Φ : Ω → Set Ω) :
    IsUpperSemicontinuous Φ ↔ UpperHemicontinuousOn Φ Set.univ := by
  rw [isUpperSemicontinuous_iff_upperHemicontinuous, upperHemicontinuousOn_univ_iff]

/-- Net-limit stability for upper semicontinuous maps with closed values into a compact Hausdorff
space. -/
theorem tendsto_mem_of_isUpperSemicontinuous {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [T2Space Ω] {Φ : Ω → Set Ω} (hΦ : IsUpperSemicontinuous Φ) (hclosed : ∀ x : Ω, IsClosed (Φ x))
    {ι : Type*} (l : Filter ι) [l.NeBot] {x y : ι → Ω} {x₀ y₀ : Ω}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀)) (hyΦ : ∀ i, y i ∈ Φ (x i)) :
    y₀ ∈ Φ x₀ := by
  have huhc : UpperHemicontinuousOn Φ Set.univ :=
    (isUpperSemicontinuous_iff_upperHemicontinuousOn_univ Φ).1 hΦ
  have hcg : HasClosedGraphOn Set.univ Φ :=
    (hasClosedGraphOn_iff_upperHemicontinuousOn isCompact_univ fun _ _ ↦ Set.subset_univ _).mpr
      ⟨huhc, fun z _ ↦ hclosed z⟩
  have hmem : (⟨x₀, Set.mem_univ x₀⟩, ⟨y₀, Set.mem_univ y₀⟩) ∈
      correspondenceSubspaceGraph Set.univ Φ := by
    have hx' : Tendsto (fun i ↦ (⟨x i, Set.mem_univ (x i)⟩ : Set.univ)) l
        (𝓝 ⟨x₀, Set.mem_univ x₀⟩) := tendsto_subtype_rng.mpr hx
    have hy' : Tendsto (fun i ↦ (⟨y i, Set.mem_univ (y i)⟩ : Set.univ)) l
        (𝓝 ⟨y₀, Set.mem_univ y₀⟩) := tendsto_subtype_rng.mpr hy
    refine hcg.isClosed_correspondenceSubspaceGraph.mem_of_tendsto (hx'.prodMk_nhds hy') ?_
    exact Eventually.of_forall fun i ↦ mem_correspondenceSubspaceGraph_iff.mpr (hyΦ i)
  exact mem_correspondenceSubspaceGraph_iff.mp hmem

/-- Repaired net characterization of upper semicontinuity on compact Hausdorff spaces with closed
values. -/
theorem isUpperSemicontinuous_iff_netLimits {Ω : Type u} [TopologicalSpace Ω] [CompactSpace Ω]
    [T2Space Ω] (Φ : Ω → Set Ω) :
    (IsUpperSemicontinuous Φ ∧ ∀ x : Ω, IsClosed (Φ x)) ↔
      ∀ {ι : Type u} (l : Filter ι) [l.NeBot] (x y : ι → Ω) (x₀ y₀ : Ω),
        Tendsto x l (𝓝 x₀) → Tendsto y l (𝓝 y₀) → (∀ i, y i ∈ Φ (x i)) → y₀ ∈ Φ x₀ := by
  constructor
  · rintro ⟨hΦ, hclosed⟩ ι l _ x y x₀ y₀ hx hy hyΦ
    exact tendsto_mem_of_isUpperSemicontinuous hΦ hclosed l hx hy hyΦ
  · intro hnet
    have hcg : HasClosedGraphOn Set.univ Φ := by
      rw [hasClosedGraphOn_iff, isClosed_iff_forall_filter]
      rintro ⟨⟨x₀, _⟩, ⟨y₀, _⟩⟩ l hl hmem hlim
      have hl' : l.NeBot := hl
      have hmem' : ∀ᶠ p in l, (p.2 : Ω) ∈ Φ (p.1 : Ω) := by
        filter_upwards [le_principal_iff.mp hmem] with p hp
        exact mem_correspondenceSubspaceGraph_iff.mp hp
      let P := {p : ↥(Set.univ : Set Ω) × ↥(Set.univ : Set Ω) // (p.2 : Ω) ∈ Φ (p.1 : Ω)}
      let l' : Filter P := Filter.comap Subtype.val l
      have hl'_ne : l'.NeBot := Filter.comap_neBot fun t ht ↦ by
        obtain ⟨p, hp1, hp2⟩ := hl'.nonempty_of_mem (Filter.inter_mem ht hmem')
        exact ⟨⟨p, hp2⟩, hp1⟩
      have hx : Tendsto (fun q : P ↦ (q.1.1 : Ω)) l' (𝓝 x₀) := by
        have h1 : Tendsto (fun p : ↥(Set.univ : Set Ω) × ↥(Set.univ : Set Ω) ↦ (p.1 : Ω)) l
            (𝓝 x₀) :=
          (continuous_subtype_val.comp continuous_fst).continuousAt.tendsto.comp hlim
        exact h1.comp (tendsto_comap : Tendsto (Subtype.val : P → _) l' l)
      have hy : Tendsto (fun q : P ↦ (q.1.2 : Ω)) l' (𝓝 y₀) := by
        have h2 : Tendsto (fun p : ↥(Set.univ : Set Ω) × ↥(Set.univ : Set Ω) ↦ (p.2 : Ω)) l
            (𝓝 y₀) :=
          (continuous_subtype_val.comp continuous_snd).continuousAt.tendsto.comp hlim
        exact h2.comp (tendsto_comap : Tendsto (Subtype.val : P → _) l' l)
      exact mem_correspondenceSubspaceGraph_iff.mpr
        (hnet l' _ _ x₀ y₀ hx hy fun q ↦ q.2)
    have hpair := (hasClosedGraphOn_iff_upperHemicontinuousOn isCompact_univ
      fun _ _ ↦ Set.subset_univ _).1 hcg
    exact ⟨(isUpperSemicontinuous_iff_upperHemicontinuousOn_univ Φ).2 hpair.1,
      fun x ↦ hpair.2 x (Set.mem_univ x)⟩

/-- Counterexample showing that closed net limits do not imply upper semicontinuity without
compactness of `Ω`: on `ℝ`, `Φ 0 = {0}` and `Φ x = {x⁻¹}` (`x ≠ 0`) has closed values and
closed net limits, yet fails `IsUpperSemicontinuous`. -/
theorem not_isUpperSemicontinuous_of_netLimits_real :
    ∃ Φ : ℝ → Set ℝ,
      (∀ x : ℝ, IsClosed (Φ x)) ∧
      (∀ {ι : Type*} (l : Filter ι) [l.NeBot] (x y : ι → ℝ) (x₀ y₀ : ℝ),
        Tendsto x l (𝓝 x₀) → Tendsto y l (𝓝 y₀) → (∀ i, y i ∈ Φ (x i)) → y₀ ∈ Φ x₀) ∧
      ¬ IsUpperSemicontinuous Φ := by
  let Φ : ℝ → Set ℝ := fun x ↦ if x = 0 then {0} else {x⁻¹}
  refine ⟨Φ, fun x ↦ ?_, ?_, ?_⟩
  · by_cases hx : x = 0 <;> simp [Φ, hx]
  · intro ι l _ x y x₀ y₀ hx hy hyΦ
    by_cases hx₀ : x₀ = 0
    · subst hx₀
      simp only [Φ, ite_true, Set.mem_singleton_iff]
      by_contra hy0_ne
      have hy_ne : ∀ᶠ i in l, y i ≠ 0 := hy.eventually (isOpen_ne.mem_nhds hy0_ne)
      have hx_ne : ∀ᶠ i in l, x i ≠ 0 := by
        filter_upwards [hy_ne] with i hyi
        intro hxi
        have hi := hyΦ i
        simp only [Φ, hxi, ite_true, Set.mem_singleton_iff] at hi
        exact hyi hi
      have h1 : Tendsto (fun i ↦ y i * x i) l (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hx_ne] with i hxi
        have hi := hyΦ i
        simp only [Φ, hxi, ite_false, Set.mem_singleton_iff] at hi
        rw [hi, inv_mul_cancel₀ hxi]
      have hprod : Tendsto (fun i ↦ y i * x i) l (𝓝 (y₀ * 0)) := hy.mul hx
      rw [mul_zero] at hprod
      have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hprod h1
      norm_num at h01
    · have hne : ∀ᶠ i in l, x i ≠ 0 := hx.eventually (isOpen_ne.mem_nhds hx₀)
      have hy_eq : ∀ᶠ i in l, y i = (x i)⁻¹ := by
        filter_upwards [hne] with i hxi
        simpa [Φ, hxi] using hyΦ i
      have hinv : Tendsto (fun i ↦ (x i)⁻¹) l (𝓝 x₀⁻¹) := hx.inv₀ hx₀
      have hlim : Tendsto y l (𝓝 x₀⁻¹) :=
        hinv.congr' (by filter_upwards [hy_eq] with i hi; exact hi.symm)
      rw [tendsto_nhds_unique hy hlim]
      simp [Φ, hx₀]
  · intro h
    obtain ⟨V, hV, hsub⟩ := h 0 (Metric.ball 0 1) Metric.isOpen_ball
      (by simp [Φ, Metric.mem_ball])
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
    let r : ℝ := min (δ / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ) (by norm_num)
    have hrV : r ∈ V := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ))
    have hmem : r⁻¹ ∈ Metric.ball (0 : ℝ) 1 := by
      have hrΦ : r⁻¹ ∈ Φ r := by simp [Φ, hr_pos.ne']
      exact hsub r hrV hrΦ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hr_pos)] at hmem
    have hr1 : 1 < r⁻¹ := (one_lt_inv₀ hr_pos).2 (by linarith [min_le_right (δ / 2) (1 / 2)])
    linarith

/-- Counterexample showing that upper semicontinuity on a compact Hausdorff space does not imply
closedness under net limits when values are not closed: on `[0, 1]`, the constant map
`Φ _ = {y | 0 < (y : ℝ)}` is upper semicontinuous, yet fails net-limit stability. -/
theorem not_netLimits_of_isUpperSemicontinuous_Icc :
    ∃ Φ : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1),
      IsUpperSemicontinuous Φ ∧
      ¬ (∀ {ι : Type} (l : Filter ι) [l.NeBot]
          (x y : ι → Set.Icc (0 : ℝ) 1) (x₀ y₀ : Set.Icc (0 : ℝ) 1),
          Tendsto x l (𝓝 x₀) → Tendsto y l (𝓝 y₀) →
          (∀ i, y i ∈ Φ (x i)) → y₀ ∈ Φ x₀) := by
  let S : Set (Set.Icc (0 : ℝ) 1) := {y | 0 < (y : ℝ)}
  let Φ : Set.Icc (0 : ℝ) 1 → Set (Set.Icc (0 : ℝ) 1) := fun _ ↦ S
  refine ⟨Φ, ?_, ?_⟩
  · intro x₀ U _ hU
    exact ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ hU⟩
  · intro hnet
    let x : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦ ⟨1 / ((n : ℝ) + 2), by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hle : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨by positivity, div_le_one_of_le₀ hle hpos.le⟩⟩
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    have hx_real : Tendsto (fun n : ℕ ↦ (x n : ℝ)) atTop (𝓝 0) := by
      have hadd : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_inv_atTop_zero.comp hadd).congr fun n ↦ (one_div _).symm
    have hx : Tendsto x atTop (𝓝 x₀) := tendsto_subtype_rng.mpr hx_real
    have hyΦ : ∀ n : ℕ, x n ∈ Φ (x n) := fun n ↦ by
      change 0 < (1 : ℝ) / ((n : ℝ) + 2)
      positivity
    have hmem : x₀ ∈ Φ x₀ := hnet atTop x x x₀ x₀ hx hx hyΦ
    change (0 : ℝ) < 0 at hmem
    exact lt_irrefl _ hmem

/-- On a subset `C`, upper semicontinuity of the restricted correspondence `C → Set C` is
equivalent to Mathlib's `UpperHemicontinuousOn` whenever `Φ` maps `C` into `C`. -/
theorem isUpperSemicontinuous_subtype_iff_upperHemicontinuousOn {E : Type*} [TopologicalSpace E]
    {C : Set E} {Φ : E → Set E} (hΦ_sub : ∀ x ∈ C, Φ x ⊆ C) :
    IsUpperSemicontinuous (fun x : C ↦ (Subtype.val ⁻¹' Φ x.1 : Set C)) ↔
      UpperHemicontinuousOn Φ C := by
  rw [isUpperSemicontinuous_def, upperHemicontinuousOn_iff_exists_nhds]
  constructor
  · intro h x hx U hU hxU
    obtain ⟨V_C, hV_C, hsub⟩ :=
      h ⟨x, hx⟩ (Subtype.val ⁻¹' U) (hU.preimage continuous_subtype_val) (Set.preimage_mono hxU)
    rw [nhds_subtype, Filter.mem_comap] at hV_C
    rcases hV_C with ⟨V, hV, hVV⟩
    refine ⟨V, hV, fun x' hx'C hx'V y hy ↦ ?_⟩
    have hyC : y ∈ C := hΦ_sub x' hx'C hy
    have hmem : (⟨y, hyC⟩ : C) ∈ Subtype.val ⁻¹' Φ x' := hy
    exact hsub ⟨x', hx'C⟩ (hVV hx'V) hmem
  · intro h x₀ U_C hU_C hx₀U
    rcases isOpen_induced_iff.mp hU_C with ⟨U, hU, rfl⟩
    have hx₀_sub : Φ x₀.1 ⊆ U := fun y hy ↦ by
      have hyC : y ∈ C := hΦ_sub x₀.1 x₀.2 hy
      exact hx₀U (show (⟨y, hyC⟩ : C) ∈ Subtype.val ⁻¹' Φ x₀.1 from hy)
    obtain ⟨V, hV, hsub⟩ := h x₀.1 x₀.2 U hU hx₀_sub
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV, ?_⟩
    intro x hxV y hy
    exact hsub x.1 x.2 hxV hy

/-- **Ky Fan fixed-point theorem**: if `C` is a nonempty compact convex subset of a Hausdorff
locally convex real topological vector space `E`, and `Φ : E → Set E` is upper semicontinuous
on `C` with nonempty closed convex values `Φ x ⊆ C` for all `x ∈ C`, then `Φ` has a fixed
point `x₀ ∈ C` (`x₀ ∈ Φ x₀`). -/
theorem kyFan_fixedPoint {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    {C : Set E} (hC_ne : C.Nonempty) (hC_compact : IsCompact C) (hC_convex : Convex ℝ C)
    {Φ : E → Set E}
    (hΦ_usc : IsUpperSemicontinuous (fun x : C ↦ (Subtype.val ⁻¹' Φ x.1 : Set C)))
    (hΦ_ne : ∀ x ∈ C, (Φ x).Nonempty) (hΦ_closed : ∀ x ∈ C, IsClosed (Φ x))
    (hΦ_convex : ∀ x ∈ C, Convex ℝ (Φ x)) (hΦ_sub : ∀ x ∈ C, Φ x ⊆ C) :
    ∃ x₀ ∈ C, x₀ ∈ Φ x₀ := by
  have hΦ_uhc : UpperHemicontinuousOn Φ C :=
    (isUpperSemicontinuous_subtype_iff_upperHemicontinuousOn hΦ_sub).1 hΦ_usc
  obtain ⟨x₀, hx₀⟩ := exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn hC_ne hC_compact
    hC_convex hΦ_uhc hΦ_closed hΦ_ne hΦ_convex hΦ_sub
  exact ⟨x₀, hx₀.mem, hx₀.mem_apply⟩

end KyFan

section LocalizingDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The closed unit ball `ball(ℛ) = {R ∈ ℛ | ‖R‖ ≤ 1}` of an operator subalgebra `ℛ`. -/
noncomputable def algebraBall (ℛ : Subalgebra ℂ (E →L[ℂ] E)) : Set (E →L[ℂ] E) :=
  (ℛ : Set (E →L[ℂ] E)) ∩ Metric.closedBall 0 1

/-- Definitional unfolding of `algebraBall`. -/
lemma algebraBall_def (ℛ : Subalgebra ℂ (E →L[ℂ] E)) :
    algebraBall ℛ = (ℛ : Set (E →L[ℂ] E)) ∩ Metric.closedBall 0 1 :=
  rfl

/-- Membership characterization for `algebraBall`. -/
@[simp, grind =]
lemma mem_algebraBall_iff (ℛ : Subalgebra ℂ (E →L[ℂ] E)) (R : E →L[ℂ] E) :
    R ∈ algebraBall ℛ ↔ R ∈ ℛ ∧ ‖R‖ ≤ 1 := by
  simp [algebraBall, Metric.mem_closedBall, dist_zero_right]

/-- A unital subalgebra `ℛ` of `E →L[ℂ] E` is *strongly compact* if its unit ball is precompact
in the strong operator topology. -/
def IsStronglyCompact (ℛ : Subalgebra ℂ (E →L[ℂ] E)) : Prop :=
  Subalgebra.IsStronglyCompact ℛ

/-- Definitional unfolding of `IsStronglyCompact`. -/
lemma isStronglyCompact_def (ℛ : Subalgebra ℂ (E →L[ℂ] E)) :
    IsStronglyCompact ℛ ↔
      IsCompact (closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E ''
        ((ℛ : Set (E →L[ℂ] E)) ∩ Metric.closedBall 0 1))) :=
  Iff.rfl

/-- Characterization of `IsStronglyCompact`. -/
@[simp, grind =]
lemma isStronglyCompact_iff (ℛ : Subalgebra ℂ (E →L[ℂ] E)) :
    IsStronglyCompact ℛ ↔
      IsCompact (closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) E E ''
        ((ℛ : Set (E →L[ℂ] E)) ∩ Metric.closedBall 0 1))) :=
  Iff.rfl

/-- A unital subalgebra `ℛ` is strongly compact if and only if for every vector `x : E`, the
unit-ball orbit `{R x | R ∈ ℛ, ‖R‖ ≤ 1}` has compact closure in `E`. -/
theorem isStronglyCompact_iff_eval (ℛ : Subalgebra ℂ (E →L[ℂ] E)) :
    IsStronglyCompact ℛ ↔
      ∀ x : E, IsCompact (closure {y : E | ∃ R ∈ ℛ, ‖R‖ ≤ 1 ∧ R x = y}) :=
  Subalgebra.isStronglyCompact_iff_isCompact_closure_eval ℛ

/-- The commutant of a compact operator with dense range on a complex Banach space is strongly
compact. -/
theorem isStronglyCompact_centralizer_of_compact_denseRange [CompleteSpace E]
    {T : E →L[ℂ] E} (hT : IsCompactOperator T) (hTd : DenseRange T) :
    IsStronglyCompact (commutant ({T} : Set (E →L[ℂ] E))) :=
  Subalgebra.isStronglyCompact_centralizer_of_isCompactOperator_denseRange hT hTd

/-- An operator `T` on a complex Hilbert space `H` is *essentially normal* if its self-commutator
`T.adjoint * T - T * T.adjoint` is a compact operator (reusing
`ContinuousLinearMap.IsEssentiallyNormal`). -/
def IsEssentiallyNormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : Prop :=
  ContinuousLinearMap.IsEssentiallyNormal T

/-- Definitional bridge from `IsEssentiallyNormal` to
`ContinuousLinearMap.IsEssentiallyNormal`. -/
lemma isEssentiallyNormal_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    IsEssentiallyNormal T ↔ ContinuousLinearMap.IsEssentiallyNormal T :=
  Iff.rfl

/-- Characterization of `IsEssentiallyNormal` in terms of `T.adjoint * T - T * T.adjoint`. -/
@[simp, grind =]
lemma isEssentiallyNormal_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    IsEssentiallyNormal T ↔ IsCompactOperator (T.adjoint * T - T * T.adjoint) := by
  rw [isEssentiallyNormal_def, ContinuousLinearMap.isEssentiallyNormal_iff]
  rfl

/-- A unital subalgebra `ℛ` of `E →L[ℂ] E` is *localizing* if there is a closed ball `B` of
positive radius not containing `0` such that every sequence `(xₙ)` in `B` admits a subsequence
`(x_{φ(j)})` and operators `Rⱼ ∈ ball(ℛ)` for which `(Rⱼ x_{φ(j)})` converges in norm to a
nonzero vector. -/
def IsLocalizing (ℛ : Subalgebra ℂ (E →L[ℂ] E)) : Prop :=
  Subalgebra.IsLocalizing ℛ

/-- Definitional unfolding of `IsLocalizing`. -/
lemma isLocalizing_def (ℛ : Subalgebra ℂ (E →L[ℂ] E)) :
    IsLocalizing ℛ ↔
      ∃ (x₀ : E) (r : ℝ), 0 < r ∧ r < ‖x₀‖ ∧
        ∀ x : ℕ → E, (∀ n, x n ∈ Metric.closedBall x₀ r) →
          ∃ (φ : ℕ → ℕ) (R : ℕ → E →L[ℂ] E),
            StrictMono φ ∧ (∀ j, R j ∈ ℛ ∧ ‖R j‖ ≤ 1) ∧
            ∃ z : E, z ≠ 0 ∧ Tendsto (fun j ↦ R j (x (φ j))) atTop (𝓝 z) :=
  Iff.rfl

/-- Characterization of `IsLocalizing`. -/
@[simp, grind =]
lemma isLocalizing_iff (ℛ : Subalgebra ℂ (E →L[ℂ] E)) :
    IsLocalizing ℛ ↔
      ∃ (x₀ : E) (r : ℝ), 0 < r ∧ r < ‖x₀‖ ∧
        ∀ x : ℕ → E, (∀ n, x n ∈ Metric.closedBall x₀ r) →
          ∃ (φ : ℕ → ℕ) (R : ℕ → E →L[ℂ] E),
            StrictMono φ ∧ (∀ j, R j ∈ ℛ ∧ ‖R j‖ ≤ 1) ∧
            ∃ z : E, z ≠ 0 ∧ Tendsto (fun j ↦ R j (x (φ j))) atTop (𝓝 z) :=
  Iff.rfl

/-- Any unital operator subalgebra containing a nonzero compact operator is localizing. -/
theorem isLocalizing_of_exists_compact {ℛ : Subalgebra ℂ (E →L[ℂ] E)}
    (hK : ∃ K ∈ ℛ, IsCompactOperator K ∧ K ≠ 0) :
    IsLocalizing ℛ :=
  Subalgebra.IsLocalizing.of_exists_isCompactOperator hK

/-- The adjoint subalgebra `ℛ* = {R* | R ∈ ℛ}` of `E* →L[ℂ] E*`, realized via
`ContinuousLinearMap.precomp ℂ`. -/
noncomputable def adjointAlgebra (ℛ : Subalgebra ℂ (E →L[ℂ] E)) :
    Subalgebra ℂ (StrongDual ℂ E →L[ℂ] StrongDual ℂ E) :=
  ℛ.adjointPrecomp

/-- Definitional unfolding of `adjointAlgebra`. -/
lemma adjointAlgebra_def (ℛ : Subalgebra ℂ (E →L[ℂ] E)) :
    (adjointAlgebra ℛ : Set (StrongDual ℂ E →L[ℂ] StrongDual ℂ E)) =
      {S | ∃ R ∈ ℛ, ContinuousLinearMap.precomp ℂ R = S} :=
  rfl

/-- Membership characterization for `adjointAlgebra`. -/
@[simp, grind =]
lemma mem_adjointAlgebra_iff (ℛ : Subalgebra ℂ (E →L[ℂ] E))
    (S : StrongDual ℂ E →L[ℂ] StrongDual ℂ E) :
    S ∈ adjointAlgebra ℛ ↔ ∃ R ∈ ℛ, ContinuousLinearMap.precomp ℂ R = S :=
  Iff.rfl

/-- A unital subalgebra `ℬ` of `StrongDual ℂ E →L[ℂ] StrongDual ℂ E` is closed in the weak-\*
operator topology if its image in `ContinuousLinearMapPointwiseWeakStar ℂ E` is closed. -/
def IsWStarOTClosed (ℬ : Subalgebra ℂ (StrongDual ℂ E →L[ℂ] StrongDual ℂ E)) : Prop :=
  Subalgebra.IsWStarOTClosed ℬ

/-- Definitional unfolding of `IsWStarOTClosed`. -/
lemma isWStarOTClosed_def (ℬ : Subalgebra ℂ (StrongDual ℂ E →L[ℂ] StrongDual ℂ E)) :
    IsWStarOTClosed ℬ ↔
      IsClosed (ContinuousLinearMapPointwiseWeakStar.ofCLM ''
        (ℬ : Set (StrongDual ℂ E →L[ℂ] StrongDual ℂ E))) :=
  Iff.rfl

/-- Characterization of `IsWStarOTClosed`. -/
@[simp, grind =]
lemma isWStarOTClosed_iff (ℬ : Subalgebra ℂ (StrongDual ℂ E →L[ℂ] StrongDual ℂ E)) :
    IsWStarOTClosed ℬ ↔
      IsClosed (ContinuousLinearMapPointwiseWeakStar.ofCLM ''
        (ℬ : Set (StrongDual ℂ E →L[ℂ] StrongDual ℂ E))) :=
  Iff.rfl

end LocalizingDefinitions

section MainResults

/-- **Scaling lemma for transitive localizing algebras**: if `ℛ` is a transitive subalgebra of
`E →L[ℂ] E` satisfying the localizing sequence property on a closed ball `B = closedBall x₀ r₀`
with `0 < r₀`, and `T ∈ ℛ'` is nonzero, then there exists `r > 0` such that for every `x ∈ B`,
`r • ball(ℛ)(T x) ∩ B` is nonempty.

Note: the condition `0 ∉ B` (`r₀ < ‖x₀‖`) from the definition of `IsLocalizing` is unused by the
scaling proof once `0 < r₀` holds, so this statement strictly generalizes `Prop \ref{translocal}`
(see `proposition_translocal_of_isLocalizing` for the version taking `IsLocalizing ℛ`). -/
theorem proposition_translocal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)} (hℛ_tr : IsTransitiveAlgebra ℛ)
    {x₀ : E} {r₀ : ℝ} (hr₀_pos : 0 < r₀)
    (hloc : ∀ x : ℕ → E, (∀ n, x n ∈ Metric.closedBall x₀ r₀) →
      ∃ (φ : ℕ → ℕ) (R : ℕ → E →L[ℂ] E),
        StrictMono φ ∧ (∀ j, R j ∈ ℛ ∧ ‖R j‖ ≤ 1) ∧
        ∃ z : E, z ≠ 0 ∧ Tendsto (fun j ↦ R j (x (φ j))) atTop (𝓝 z))
    {T : E →L[ℂ] E} (hT_comm : T ∈ commutant (ℛ : Set (E →L[ℂ] E))) (hT0 : T ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ Metric.closedBall x₀ r₀,
      ∃ R ∈ algebraBall ℛ, r • R (T x) ∈ Metric.closedBall x₀ r₀ := by
  obtain ⟨r, hr, hball⟩ :=
    Subalgebra.exists_pos_inter_smul_closedBall_image_nonempty_of_isTransitive_of_isLocalizing
      ((isTransitiveAlgebra_iff_subalgebraIsTransitive ℛ).1 hℛ_tr) hr₀_pos hloc hT_comm hT0
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  obtain ⟨R, hR_mem, hR_norm, hR_ball⟩ := hball x hx
  exact ⟨R, (mem_algebraBall_iff ℛ R).2 ⟨hR_mem, hR_norm⟩, hR_ball⟩

/-- Existence of a closed ball and scaling factor `r > 0` for any transitive localizing algebra
and nonzero commuting operator `T`. -/
theorem proposition_translocal_of_isLocalizing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)} (hℛ_tr : IsTransitiveAlgebra ℛ) (hℛ_loc : IsLocalizing ℛ)
    {T : E →L[ℂ] E} (hT_comm : T ∈ commutant (ℛ : Set (E →L[ℂ] E))) (hT0 : T ≠ 0) :
    ∃ (x₀ : E) (r₀ r : ℝ), 0 < r₀ ∧ r₀ < ‖x₀‖ ∧ 0 < r ∧
      ∀ x ∈ Metric.closedBall x₀ r₀,
        ∃ R ∈ algebraBall ℛ, r • R (T x) ∈ Metric.closedBall x₀ r₀ := by
  obtain ⟨x₀, r₀, r, hr₀_pos, hr₀_lt, hr, hball⟩ :=
    Subalgebra.exists_closedBall_smul_apply_mem_of_isTransitive_of_isLocalizing
      ((isTransitiveAlgebra_iff_subalgebraIsTransitive ℛ).1 hℛ_tr) hℛ_loc hT_comm hT0
  refine ⟨x₀, r₀, r, hr₀_pos, hr₀_lt, hr, fun x hx ↦ ?_⟩
  obtain ⟨R, hR_mem, hR_norm, hR_ball⟩ := hball x hx
  exact ⟨R, (mem_algebraBall_iff ℛ R).2 ⟨hR_mem, hR_norm⟩, hR_ball⟩

/-- **Lomonosov–Radjavi–Troitsky fixed-point theorem**: if `ℛ` is a strongly compact unital
subalgebra of `E →L[ℂ] E` whose adjoint algebra `ℛ*` is transitive, localizing, and weak-\*
operator closed, then every nonzero operator `T ∈ ℛ'` admits `R ∈ ℛ` and a nonzero functional
`xStar : StrongDual ℂ E` satisfying `(precomp ℂ R) ((precomp ℂ T) xStar) = xStar`. -/
theorem theorem_multi_fixedPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)} (hℛ_sc : IsStronglyCompact ℛ)
    (hℛ_tr : IsTransitiveAlgebra (adjointAlgebra ℛ))
    (hℛ_loc : IsLocalizing (adjointAlgebra ℛ))
    (hℛ_wstar : IsWStarOTClosed (adjointAlgebra ℛ))
    {T : E →L[ℂ] E} (hT_comm : T ∈ commutant (ℛ : Set (E →L[ℂ] E))) (hT0 : T ≠ 0) :
    ∃ R ∈ ℛ, ∃ xStar : StrongDual ℂ E, xStar ≠ 0 ∧
      ContinuousLinearMap.precomp ℂ R (ContinuousLinearMap.precomp ℂ T xStar) = xStar :=
  Subalgebra.exists_precomp_comp_apply_eq_self_of_isStronglyCompact hℛ_sc
    ((isTransitiveAlgebra_iff_subalgebraIsTransitive _).1 hℛ_tr) hℛ_loc hℛ_wstar hT_comm hT0

/-- **Lomonosov–Radjavi–Troitsky invariant subspace theorem**: on an infinite-dimensional complex
Banach space `E`, if `ℛ` is a strongly compact subalgebra of `E →L[ℂ] E` such that `ℛ*` is
transitive, localizing, and weak-\* operator closed, then every nonzero operator `T ∈ ℛ'` satisfies
the fixed-point conclusion `R* T* x* = x*` and its adjoint `T*` admits a nontrivial closed
invariant subspace. -/
theorem theorem_multi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (hinf : ¬ FiniteDimensional ℂ E)
    {ℛ : Subalgebra ℂ (E →L[ℂ] E)} (hℛ_sc : IsStronglyCompact ℛ)
    (hℛ_tr : IsTransitiveAlgebra (adjointAlgebra ℛ))
    (hℛ_loc : IsLocalizing (adjointAlgebra ℛ))
    (hℛ_wstar : IsWStarOTClosed (adjointAlgebra ℛ))
    {T : E →L[ℂ] E} (hT_comm : T ∈ commutant (ℛ : Set (E →L[ℂ] E))) (hT0 : T ≠ 0) :
    (∃ R ∈ ℛ, ∃ xStar : StrongDual ℂ E, xStar ≠ 0 ∧
      ContinuousLinearMap.precomp ℂ R (ContinuousLinearMap.precomp ℂ T xStar) = xStar) ∧
    (∃ M : Submodule ℂ (StrongDual ℂ E),
      IsInvariantSubspace (ContinuousLinearMap.precomp ℂ T) M ∧ M ≠ ⊥ ∧ M ≠ ⊤) := by
  refine ⟨theorem_multi_fixedPoint hℛ_sc hℛ_tr hℛ_loc hℛ_wstar hT_comm hT0, ?_⟩
  obtain ⟨M, hM_closed, hM_bot, hM_top, hM_inv⟩ :=
    Subalgebra.exists_proper_nonzero_closed_invariant_precomp_of_isStronglyCompact hinf hℛ_sc
      ((isTransitiveAlgebra_iff_subalgebraIsTransitive _).1 hℛ_tr) hℛ_loc hℛ_wstar hT_comm
  exact ⟨M, ⟨hM_closed, hM_inv⟩, hM_bot, hM_top⟩

private lemma precomp_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Function.Injective (ContinuousLinearMap.precomp ℂ :
      (E →L[ℂ] E) → (StrongDual ℂ E →L[ℂ] StrongDual ℂ E)) := fun _ _ h ↦
  ContinuousLinearMap.precompLinearIsometry.injective
    (by simpa only [ContinuousLinearMap.precompLinearIsometry_apply] using h)

/-- Counterexample showing that without reflexivity, the inclusion `({T}')* ≤ {T*}'` can be
strict even when `{T}'` is strongly compact and `{T*}'` is localizing: on `lp 1`, the compact
diagonal operator `T e₀ = 0`, `T e_{n+1} = 2⁻ⁿ e_{n+1}` has strongly compact `{T}'` and
localizing `{T*}'`, yet `({T}')* < {T*}'`. -/
theorem cor_sclocal_adjoint_inclusion_strict_lp1 :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1,
      IsStronglyCompact (commutant ({T} : Set _)) ∧
      IsLocalizing (commutant ({ContinuousLinearMap.precomp ℂ T} :
        Set (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) →L[ℂ]
          StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1)))) ∧
      adjointAlgebra (commutant ({T} : Set _)) <
        commutant ({ContinuousLinearMap.precomp ℂ T} :
          Set (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) →L[ℂ]
            StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1))) := by
  let dFun : ℕ → ℂ := fun n ↦ if n = 0 then 0 else (((2⁻¹ : ℝ) ^ (n - 1) : ℝ) : ℂ)
  have hd_mem : Memℓp dFun ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [dFun, hn]
    · simp only [dFun, hn, ite_false, Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  let d : lp (fun _ : ℕ ↦ ℂ) ∞ := ⟨dFun, hd_mem⟩
  have hd_apply (n : ℕ) : d n = dFun n := rfl
  let T : lp (fun _ : ℕ ↦ ℂ) 1 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 1 := lp.diagonalCLM (p := 1) d
  have hT_single (n : ℕ) : T (lp.single 1 n 1) = d n • lp.single 1 n 1 := by
    ext k
    rw [show T = lp.diagonalCLM (p := 1) d from rfl, lp.diagonalCLM_apply, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, lp.single_apply, Pi.single_apply]
    by_cases hkn : k = n <;> simp [hkn]
  have hd_inj : Function.Injective d := by
    intro m n hmn
    rcases m with _ | j <;> rcases n with _ | k
    · rfl
    · have h0 : (0 : ℂ) = (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) := by
        simpa only [hd_apply, dFun, Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one,
          ite_true] using hmn
      have h0' : (0 : ℝ) = (2⁻¹ : ℝ) ^ k := Complex.ofReal_injective h0
      exact absurd h0'.symm (pow_ne_zero k (by norm_num))
    · have h0 : (((2⁻¹ : ℝ) ^ j : ℝ) : ℂ) = 0 := by
        simpa only [hd_apply, dFun, Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one,
          ite_true] using hmn
      have h0' : (2⁻¹ : ℝ) ^ j = 0 := Complex.ofReal_injective h0
      exact absurd h0' (pow_ne_zero j (by norm_num))
    · have heq : (((2⁻¹ : ℝ) ^ j : ℝ) : ℂ) = (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) := by
        simpa only [hd_apply, dFun, Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one] using hmn
      have heq' : (2⁻¹ : ℝ) ^ j = (2⁻¹ : ℝ) ^ k := Complex.ofReal_injective heq
      have hanti : StrictAnti (fun i : ℕ ↦ (2⁻¹ : ℝ) ^ i) :=
        pow_right_strictAnti₀ (by norm_num) (by norm_num)
      exact congrArg Nat.succ (hanti.injective heq')
  have hd_tendsto : Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have hshift : Tendsto (fun n : ℕ ↦ n - 1) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun a ha ↦ Nat.le_sub_of_add_le ha⟩
    have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n - 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hshift
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    rw [hd_apply]
    simp only [dFun, hn0, ite_false, Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
  have hT_comp : IsCompactOperator T := lp.isCompactOperator_diagonalCLM d hd_tendsto
  have hT_ne : T ≠ 0 := by
    intro h0
    have h1 : T (lp.single 1 1 1) 1 = 0 := by rw [h0]; simp
    rw [show T = lp.diagonalCLM (p := 1) d from rfl, lp.diagonalCLM_apply, lp.single_apply_self,
      mul_one, hd_apply] at h1
    simp [dFun] at h1
  let TStar : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) →L[ℂ]
      StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) := ContinuousLinearMap.precomp ℂ T
  have hTStar_ne : TStar ≠ 0 := fun h0 ↦ hT_ne <| precomp_injective <| by
    calc ContinuousLinearMap.precomp ℂ T = TStar := rfl
      _ = 0 := h0
      _ = ContinuousLinearMap.precomp ℂ 0 := by ext f x; simp
  have hTStar_loc : IsLocalizing (commutant ({TStar} : Set _)) :=
    isLocalizing_of_exists_compact
      ⟨TStar, by simp [mem_commutant_iff], IsCompactOperator.precomp hT_comp, hTStar_ne⟩
  have hsc : IsStronglyCompact (commutant ({T} : Set _)) := by
    rw [isStronglyCompact_iff_eval]
    intro x
    let K : Set (lp (fun _ : ℕ ↦ ℂ) 1) :=
      {y : lp (fun _ : ℕ ↦ ℂ) 1 | ∀ m : ℕ, ‖y m‖ ≤ ‖x m‖}
    have hsingle_smul (n : ℕ) (a : ℂ) :
        lp.single (E := fun _ : ℕ ↦ ℂ) 1 n a = a • lp.single 1 n (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    have horbit_sub : {y | ∃ S ∈ commutant ({T} : Set _), ‖S‖ ≤ 1 ∧ S x = y} ⊆ K := by
      rintro _ ⟨S, hS_comm, hS_norm, rfl⟩ m
      have hcomm : T * S = S * T := (mem_commutant_iff _ _).1 hS_comm T rfl
      have hdiag : ∀ n k : ℕ, k ≠ n → S (lp.single 1 n 1) k = 0 := by
        intro n k hkn
        have hTS := DFunLike.congr_fun hcomm (lp.single 1 n 1)
        have hcoord := congrArg (fun v : lp (fun _ : ℕ ↦ ℂ) 1 ↦ v k) hTS
        change (T (S (lp.single 1 n 1))) k = (S (T (lp.single 1 n 1))) k at hcoord
        rw [show T = lp.diagonalCLM (p := 1) d from rfl, lp.diagonalCLM_apply] at hcoord
        rw [hT_single, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hcoord
        have hmul0 : (d k - d n) * S (lp.single 1 n 1) k = 0 := by
          rw [sub_mul, hcoord, sub_self]
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (hd_inj.ne hkn))
      have hsum_coord :
          HasSum (fun n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 m (S (lp.single 1 n (x n))))
            (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 m (S x)) :=
        ((lp.hasSum_single (by norm_num : (1 : ℝ≥0∞) ≠ ∞) x).map S S.continuous).map
          (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 m) (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 m).continuous
      have hsum_eq :
          (fun n ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 m (S (lp.single 1 n (x n)))) =
            fun n ↦ if n = m then x m * S (lp.single 1 m 1) m else 0 := by
        ext n
        rw [lp.evalCLM_apply, hsingle_smul n (x n), map_smul, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul]
        by_cases hnm : n = m
        · subst hnm; simp
        · simp [hnm, hdiag n m (Ne.symm hnm)]
      rw [hsum_eq] at hsum_coord
      have hSm : S x m = x m * S (lp.single 1 m 1) m := by
        have hsingle_sum : HasSum (fun n ↦ if n = m then x m * S (lp.single 1 m 1) m else 0)
            (x m * S (lp.single 1 m 1) m) := hasSum_ite_eq m _
        exact (hsum_coord.unique hsingle_sum).symm ▸ rfl
      have hunit : ‖S (lp.single 1 m 1) m‖ ≤ 1 := by
        have h1 : ‖S (lp.single 1 m 1) m‖ ≤ ‖S (lp.single 1 m 1)‖ :=
          lp.norm_apply_le_norm (by norm_num) (S (lp.single 1 m 1)) m
        have h2 : ‖S (lp.single 1 m 1)‖ ≤ ‖S‖ * ‖lp.single (E := fun _ : ℕ ↦ ℂ) 1 m (1 : ℂ)‖ :=
          S.le_opNorm _
        have h3 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 1 m (1 : ℂ)‖ = 1 := by
          simp [lp.norm_single]
        rw [h3, mul_one] at h2
        exact h1.trans (h2.trans hS_norm)
      calc ‖S x m‖ = ‖x m‖ * ‖S (lp.single 1 m 1) m‖ := by rw [hSm, norm_mul]
        _ ≤ ‖x m‖ * 1 := mul_le_mul_of_nonneg_left hunit (norm_nonneg _)
        _ = ‖x m‖ := mul_one _
    have hK_closed : IsClosed K := by
      have hK_eq : K = ⋂ m : ℕ, {y : lp (fun _ : ℕ ↦ ℂ) 1 | ‖y m‖ ≤ ‖x m‖} := by ext y; simp [K]
      rw [hK_eq]
      exact isClosed_iInter fun m ↦
        isClosed_le (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 m).continuous.norm continuous_const
    have hK_tb : TotallyBounded K := by
      rw [Metric.totallyBounded_iff]
      intro ε hε
      have hlim_x : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range N, lp.single 1 i (x i)) atTop (𝓝 x) :=
        (lp.hasSum_single (by norm_num : (1 : ℝ≥0∞) ≠ ∞) x).tendsto_sum_nat
      obtain ⟨N, hN⟩ :=
        eventually_atTop.mp (hlim_x.eventually (Metric.ball_mem_nhds x (half_pos hε)))
      let trunc : lp (fun _ : ℕ ↦ ℂ) 1 → lp (fun _ : ℕ ↦ ℂ) 1 :=
        fun y ↦ ∑ i ∈ Finset.range N, lp.single 1 i (y i)
      have htrunc_apply (y : lp (fun _ : ℕ ↦ ℂ) 1) (i : ℕ) :
          trunc y i = if i < N then y i else 0 := by
        rw [← lp.evalCLM_apply (𝕜 := ℂ) (p := 1) i (trunc y)]
        dsimp only [trunc]
        rw [map_sum]
        simp_rw [lp.evalCLM_apply, lp.single_apply, Pi.single_apply]
        by_cases hi : i < N
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            simp [Ne.symm hji]
          · intro hiN
            exact absurd (Finset.mem_range.mpr hi) hiN
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), Finset.sum_eq_zero]
          intro j hj
          have hij : i ≠ j := by
            intro hij'
            subst hij'
            exact hi (Finset.mem_range.mp hj)
          simp [hij]
      have htail : ‖x - trunc x‖ < ε / 2 := by
        simpa [trunc, dist_eq_norm, norm_sub_rev] using hN N le_rfl
      let M_N : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 1) :=
        Submodule.span ℂ (Set.range (fun i : Fin N ↦ lp.single 1 (i : ℕ) (1 : ℂ)))
      have : FiniteDimensional ℂ M_N := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      have : ProperSpace M_N := FiniteDimensional.proper ℂ M_N
      let C_N : Set (lp (fun _ : ℕ ↦ ℂ) 1) := Subtype.val '' Metric.closedBall (0 : M_N) ‖x‖
      have hC_cpt : IsCompact C_N :=
        (isCompact_closedBall (0 : M_N) ‖x‖).image continuous_subtype_val
      obtain ⟨s, hs_fin, hs_cov⟩ :=
        Metric.totallyBounded_iff.mp hC_cpt.totallyBounded (ε / 2) (half_pos hε)
      refine ⟨s, hs_fin, fun y hyK ↦ ?_⟩
      have hy_mem : trunc y ∈ M_N := by
        refine Submodule.sum_mem _ fun i hi ↦ ?_
        have hiN : i < N := Finset.mem_range.mp hi
        rw [hsingle_smul i (y i)]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hiN⟩, rfl⟩)
      have hy_norm : ‖trunc y‖ ≤ ‖x‖ := by
        refine lp.norm_mono (by norm_num) fun i ↦ ?_
        rw [htrunc_apply y i]
        by_cases hi : i < N
        · simp [hi, hyK i]
        · simp [hi]
      have hy_in_CN : trunc y ∈ C_N :=
        ⟨⟨trunc y, hy_mem⟩, by simpa [Metric.mem_closedBall, dist_zero_right] using hy_norm, rfl⟩
      obtain ⟨z, hzs, hz_ball⟩ := mem_iUnion₂.mp (hs_cov hy_in_CN)
      refine mem_iUnion₂.mpr ⟨z, hzs, ?_⟩
      have hdiff : ‖y - trunc y‖ ≤ ‖x - trunc x‖ := by
        refine lp.norm_mono (by norm_num) fun i ↦ ?_
        rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_sub, Pi.sub_apply,
          htrunc_apply y i, htrunc_apply x i]
        by_cases hi : i < N
        · simp [hi]
        · simp [hi, hyK i]
      rw [Metric.mem_ball] at hz_ball ⊢
      have hdy : dist y (trunc y) < ε / 2 := by
        rw [dist_eq_norm]
        exact hdiff.trans_lt htail
      linarith [dist_triangle y (trunc y) z]
    have hK_cpt : IsCompact K :=
      isCompact_iff_totallyBounded_isComplete.mpr ⟨hK_tb, hK_closed.isComplete⟩
    exact hK_cpt.of_isClosed_subset isClosed_closure (closure_minimal horbit_sub hK_cpt.isClosed)
  have hle : adjointAlgebra (commutant ({T} : Set _)) ≤ commutant ({TStar} : Set _) := by
    intro A hA
    rcases (mem_adjointAlgebra_iff _ _).mp hA with ⟨R, hR, rfl⟩
    rw [mem_commutant_iff]
    intro S hS
    rw [Set.mem_singleton_iff.mp hS]
    have hTR : T * R = R * T := (mem_commutant_iff _ _).mp hR T rfl
    ext f x
    change f ((R * T) x) = f ((T * R) x)
    rw [hTR]
  have hlt : adjointAlgebra (commutant ({T} : Set _)) < commutant ({TStar} : Set _) := by
    refine lt_of_le_of_ne hle ?_
    intro heq
    let eStar : ℕ → StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) :=
      fun k ↦ lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 k
    let ones : lp (fun _ : ℕ ↦ ℂ) ∞ :=
      ⟨fun _ ↦ (1 : ℂ), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
    let constOne : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) :=
      lp.dualEquiv ℂ ℕ ∞ 1 ENNReal.one_ne_top ones
    have hconstOne_single (n : ℕ) : constOne (lp.single 1 n 1) = 1 := by
      change lp.dualEquiv ℂ ℕ ∞ 1 ENNReal.one_ne_top ones (lp.single 1 n 1) = 1
      rw [lp.dualEquiv_apply_single]
      exact mul_one 1
    have heStar_single (k n : ℕ) : eStar k (lp.single 1 n 1) = if n = k then 1 else 0 := by
      change lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 1 k (lp.single 1 n 1) = _
      rw [lp.evalCLM_apply, lp.single_apply, Pi.single_apply]
      by_cases h : n = k
      · simp [h]
      · simp [h, Ne.symm h]
    let S₀ : Submodule ℂ (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1)) :=
      Submodule.span ℂ (Set.range eStar)
    let S : Submodule ℂ (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1)) := S₀.topologicalClosure
    have hS₀_tail : ∀ f ∈ S₀, ∃ N : ℕ, ∀ n ≥ N, f (lp.single 1 n 1) = 0 := by
      intro f hf
      refine Submodule.span_induction ?_ ⟨0, fun _ _ ↦ by simp⟩ ?_ ?_ hf
      · rintro _ ⟨m, rfl⟩
        exact ⟨m + 1, fun n hn ↦ by
          rw [heStar_single, ite_eq_right_iff]
          intro hnm
          omega⟩
      · rintro g₁ g₂ _ _ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
        exact ⟨max N₁ N₂, fun n hn ↦ by
          simp [hN₁ n ((le_max_left N₁ N₂).trans hn), hN₂ n ((le_max_right N₁ N₂).trans hn)]⟩
      · rintro c g _ ⟨N, hN⟩
        exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩
    have hconst_notMem : constOne ∉ S := by
      intro hmem
      have hclos : constOne ∈ closure (S₀ : Set (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1))) := hmem
      obtain ⟨f, hfS₀, hdist⟩ := Metric.mem_closure_iff.mp hclos (1 / 2) (by norm_num)
      obtain ⟨N, hN⟩ := hS₀_tail f hfS₀
      have hfN : f (lp.single 1 N 1) = 0 := hN N le_rfl
      have h1 : (1 : ℝ) ≤ ‖constOne - f‖ := by
        have heval : ‖(constOne - f) (lp.single 1 N 1)‖ = 1 := by
          simp [hconstOne_single N, hfN]
        have hle_op : ‖(constOne - f) (lp.single 1 N 1)‖ ≤
            ‖constOne - f‖ * ‖lp.single (E := fun _ : ℕ ↦ ℂ) 1 N (1 : ℂ)‖ :=
          (constOne - f).le_opNorm _
        have hsingle : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 1 N (1 : ℂ)‖ = 1 := by
          simp [lp.norm_single]
        rw [heval, hsingle, mul_one] at hle_op
        exact hle_op
      rw [dist_comm, dist_eq_norm, norm_sub_rev] at hdist
      linarith
    obtain ⟨Φ, hΦ_S, hΦ_one⟩ :=
      S.exists_dual_forall_mem_eq_zero_eq_one S₀.isClosed_topologicalClosure hconst_notMem
    let A : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) →L[ℂ]
        StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) := Φ.smulRight (eStar 0)
    have hTStar_e0 : TStar (eStar 0) = 0 := by
      ext x
      change eStar 0 (T x) = 0
      rw [lp.evalCLM_apply, show T = lp.diagonalCLM (p := 1) d from rfl, lp.diagonalCLM_apply,
        hd_apply]
      simp [dFun]
    have hTStar_mem_S : ∀ f : StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1), TStar f ∈ S := by
      intro f
      let s : ℕ → StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 1) :=
        fun N ↦ ∑ k ∈ Finset.range N, (d k * f (lp.single 1 k 1)) • eStar k
      have hs_mem : ∀ N : ℕ, s N ∈ S₀ := fun N ↦
        S₀.sum_mem fun k _ ↦ S₀.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
      have hs_bound : ∀ N ≥ 1, ‖TStar f - s N‖ ≤ (2⁻¹ : ℝ) ^ (N - 1) * ‖f‖ := by
        intro N hN1
        rw [ContinuousLinearMap.norm_eq_ciSup_norm_lp_single]
        refine ciSup_le fun m ↦ ?_
        have hTStar_m : TStar f (lp.single 1 m 1) = d m * f (lp.single 1 m 1) := by
          change f (T (lp.single 1 m 1)) = _
          rw [hT_single m, map_smul, smul_eq_mul]
        have hs_m : s N (lp.single 1 m 1) =
            if m < N then d m * f (lp.single 1 m 1) else 0 := by
          simp only [s, sum_apply, smul_apply, smul_eq_mul, heStar_single]
          by_cases hm : m < N
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), Finset.sum_eq_single m]
            · simp
            · intro k _ hkm
              simp [Ne.symm hkm]
            · intro hmN
              exact absurd (Finset.mem_range.mpr hm) hmN
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), Finset.sum_eq_zero]
            intro k hk
            have hkm : m ≠ k := by
              intro hmk
              subst hmk
              exact hm (Finset.mem_range.mp hk)
            simp [hkm]
        rw [sub_apply, hTStar_m, hs_m]
        by_cases hm : m < N
        · simp only [hm, ite_true, sub_self, norm_zero]
          positivity
        · have hm_ge : N ≤ m := not_lt.mp hm
          have hm0 : m ≠ 0 := by omega
          simp only [hm, ite_false, sub_zero, norm_mul]
          have hdm : ‖d m‖ = (2⁻¹ : ℝ) ^ (m - 1) := by
            rw [hd_apply]
            simp only [dFun, hm0, ite_false, Complex.norm_real]
            rw [Real.norm_of_nonneg (by positivity)]
          have hpow_le : (2⁻¹ : ℝ) ^ (m - 1) ≤ (2⁻¹ : ℝ) ^ (N - 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_right hm_ge 1)
          have hf_le : ‖f (lp.single 1 m 1)‖ ≤ ‖f‖ := f.norm_apply_lp_single_le m
          rw [hdm]
          exact mul_le_mul hpow_le hf_le (norm_nonneg _) (by positivity)
      have hs_tendsto : Tendsto s atTop (𝓝 (TStar f)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hpow : Tendsto (fun N : ℕ ↦ (2⁻¹ : ℝ) ^ (N - 1) * ‖f‖) atTop (𝓝 (0 * ‖f‖)) :=
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (Filter.tendsto_atTop_atTop.mpr fun b ↦
              ⟨b + 1, fun a ha ↦ Nat.le_sub_of_add_le ha⟩)).mul_const _
        rw [zero_mul] at hpow
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds hε))
        refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
        rw [dist_comm, dist_eq_norm]
        exact (hs_bound N ((le_max_right N₀ 1).trans hN)).trans_lt
          (hN₀ N ((le_max_left N₀ 1).trans hN))
      exact mem_closure_of_tendsto hs_tendsto (Eventually.of_forall hs_mem)
    have hA_comm : A ∈ commutant ({TStar} : Set _) := by
      rw [mem_commutant_iff]
      intro S hS
      rw [Set.mem_singleton_iff.mp hS]
      ext f x
      have h1 : (TStar * A) f = 0 := by
        change TStar (Φ f • eStar 0) = 0
        rw [map_smul, hTStar_e0, smul_zero]
      have h2 : (A * TStar) f = 0 := by
        change Φ (TStar f) • eStar 0 = 0
        rw [hΦ_S (TStar f) (hTStar_mem_S f), zero_smul]
      simp [h1, h2]
    have hA_mem : A ∈ adjointAlgebra (commutant ({T} : Set _)) := by
      rw [heq]
      exact hA_comm
    rcases (mem_adjointAlgebra_iff _ _).mp hA_mem with ⟨R, _, hR_eq⟩
    have hR0 : R = 0 := by
      ext x k
      have hk : eStar k ∈ S := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
      have hAk : A (eStar k) = 0 := by
        change Φ (eStar k) • eStar 0 = 0
        rw [hΦ_S (eStar k) hk, zero_smul]
      have hRxk : ContinuousLinearMap.precomp ℂ R (eStar k) x = 0 := by
        rw [hR_eq, hAk, zero_apply]
      rw [ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply] at hRxk
      exact hRxk
    have hA0 : A = 0 := by
      rw [← hR_eq, hR0]
      ext f x
      simp
    have hcontra : A constOne (lp.single 1 0 1) = 1 := by
      change (Φ constOne • eStar 0) (lp.single 1 0 1) = 1
      rw [hΦ_one, one_smul, heStar_single]
      simp
    rw [hA0] at hcontra
    simp at hcontra
  exact ⟨T, hsc, hTStar_loc, hlt⟩

/-- When `E` is reflexive (`NormedSpace.inclusionInDoubleDual ℂ E` is surjective), the adjoint
subalgebra `({T}')*` coincides with `{T*}'`. -/
theorem adjointAlgebra_commutant_eq_of_reflexive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ E))
    (T : E →L[ℂ] E) :
    adjointAlgebra (commutant ({T} : Set (E →L[ℂ] E))) =
      commutant ({ContinuousLinearMap.precomp ℂ T} :
        Set (StrongDual ℂ E →L[ℂ] StrongDual ℂ E)) := by
  refine le_antisymm ?_ ?_
  · intro S hS
    rcases (mem_adjointAlgebra_iff _ _).mp hS with ⟨R, hR, rfl⟩
    rw [mem_commutant_iff]
    intro A hA
    rw [Set.mem_singleton_iff.mp hA]
    have hTR : T * R = R * T := (mem_commutant_iff _ _).mp hR T rfl
    ext f x
    change f ((R * T) x) = f ((T * R) x)
    rw [hTR]
  · intro S hS_comm
    let J : E ≃ₗᵢ[ℂ] StrongDual ℂ (StrongDual ℂ E) :=
      LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi (E := E) ℂ) hrefl
    let R : E →L[ℂ] E :=
      J.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.precomp ℂ S).comp J.toContinuousLinearEquiv.toContinuousLinearMap)
    have hRS : ContinuousLinearMap.precomp ℂ R = S := by
      ext f x
      have hJ_apply (y : E) (g : StrongDual ℂ E) : J y g = g y := rfl
      have hJR : J (R x) = ContinuousLinearMap.precomp ℂ S (J x) := by
        change J (J.symm (ContinuousLinearMap.precomp ℂ S (J x))) = _
        exact J.apply_symm_apply _
      change f (R x) = S f x
      rw [← hJ_apply (R x) f, hJR]
      rfl
    have hR_comm : R ∈ commutant ({T} : Set (E →L[ℂ] E)) := by
      rw [mem_commutant_iff]
      intro A hAT
      rw [Set.mem_singleton_iff.mp hAT]
      apply precomp_injective
      have hTS : (ContinuousLinearMap.precomp ℂ T) * S = S * (ContinuousLinearMap.precomp ℂ T) :=
        (mem_commutant_iff _ _).1 hS_comm (ContinuousLinearMap.precomp ℂ T) rfl
      calc ContinuousLinearMap.precomp ℂ (T * R)
          = S * ContinuousLinearMap.precomp ℂ T := by
              ext f x
              change f (T (R x)) = S (ContinuousLinearMap.precomp ℂ T f) x
              rw [← hRS]
              rfl
        _ = ContinuousLinearMap.precomp ℂ T * S := hTS.symm
        _ = ContinuousLinearMap.precomp ℂ (R * T) := by
              ext f x
              change (ContinuousLinearMap.precomp ℂ T) (S f) x = f (R (T x))
              rw [← hRS]
              rfl
    exact (mem_adjointAlgebra_iff _ _).2 ⟨R, hR_comm, hRS⟩

/-- **Repaired Corollary (adjoint-algebra form, without reflexivity)**: if `E` is an
infinite-dimensional complex Banach space and `T : E →L[ℂ] E` has strongly compact commutant
`{T}'` whose adjoint algebra `({T}')*` is localizing and weak-\* operator closed, then `T*` has a
nontrivial closed invariant subspace. -/
theorem corollary_sclocal_adjoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (hinf : ¬ FiniteDimensional ℂ E) (T : E →L[ℂ] E)
    (hsc : IsStronglyCompact (commutant ({T} : Set (E →L[ℂ] E))))
    (hloc : IsLocalizing (adjointAlgebra (commutant ({T} : Set (E →L[ℂ] E)))))
    (hwstar : IsWStarOTClosed (adjointAlgebra (commutant ({T} : Set (E →L[ℂ] E))))) :
    ∃ M : Submodule ℂ (StrongDual ℂ E),
      IsInvariantSubspace (ContinuousLinearMap.precomp ℂ T) M ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
  by_cases htr : IsTransitiveAlgebra (adjointAlgebra (commutant ({T} : Set (E →L[ℂ] E))))
  · have hT0 : T ≠ 0 := Subalgebra.ne_zero_of_isStronglyCompact_centralizer hinf hsc
    have hT_comm : T ∈ commutant ((commutant ({T} : Set (E →L[ℂ] E)) :
        Subalgebra ℂ (E →L[ℂ] E)) : Set (E →L[ℂ] E)) := by
      rw [mem_commutant_iff]
      intro S hS
      exact ((mem_commutant_iff _ _).1 hS T rfl).symm
    exact (theorem_multi hinf hsc htr hloc hwstar hT_comm hT0).2
  · rw [isTransitiveAlgebra_def] at htr
    push Not at htr
    rcases htr with ⟨M, hMinv, hMbot, hMtop⟩
    refine ⟨M, ⟨hMinv.1, hMinv.2 (ContinuousLinearMap.precomp ℂ T) ?_⟩, hMbot, hMtop⟩
    exact Subalgebra.precomp_mem_adjointPrecomp (by
      rw [mem_commutant_iff]
      intro S hS
      rw [Set.mem_singleton_iff.mp hS])

/-- **Repaired Corollary (reflexive Banach space)**: if `E` is a reflexive infinite-dimensional
complex Banach space and `T : E →L[ℂ] E` has strongly compact commutant `{T}'` and localizing
adjoint commutant `{T*}'`, then `T*` has a nontrivial closed invariant subspace. -/
theorem corollary_sclocal_reflexive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (hinf : ¬ FiniteDimensional ℂ E)
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ E)) (T : E →L[ℂ] E)
    (hsc : IsStronglyCompact (commutant ({T} : Set (E →L[ℂ] E))))
    (hloc : IsLocalizing (commutant ({ContinuousLinearMap.precomp ℂ T} :
      Set (StrongDual ℂ E →L[ℂ] StrongDual ℂ E)))) :
    ∃ M : Submodule ℂ (StrongDual ℂ E),
      IsInvariantSubspace (ContinuousLinearMap.precomp ℂ T) M ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
  have heq := adjointAlgebra_commutant_eq_of_reflexive hrefl T
  have hloc' : IsLocalizing (adjointAlgebra (commutant ({T} : Set (E →L[ℂ] E)))) := by
    rw [heq]; exact hloc
  have hwstar' : IsWStarOTClosed (adjointAlgebra (commutant ({T} : Set (E →L[ℂ] E)))) := by
    rw [heq]; exact Subalgebra.isWStarOTClosed_centralizer_precomp T
  exact corollary_sclocal_adjoint hinf T hsc hloc' hwstar'

private lemma ne_zero_of_denseRange_of_not_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hinf : ¬ FiniteDimensional ℂ E) {T : E →L[ℂ] E} (hTd : DenseRange T) :
    T ≠ 0 := by
  intro h0
  subst h0
  have : Nontrivial E := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    exact hinf inferInstance
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hmem : v ∈ closure (Set.range (0 : E →L[ℂ] E)) := hTd v
  have hrange : Set.range (0 : E →L[ℂ] E) = {0} := by
    ext y
    simp
  rw [hrange, closure_singleton] at hmem
  exact hv hmem

/-- Concluding remark (line 322): on an infinite-dimensional complex Banach space `E`, any compact
operator `T : E →L[ℂ] E` with dense range satisfies `{T}'` is strongly compact, `{T*}'` is
localizing, and `T*` admits a nontrivial closed invariant subspace. -/
theorem remark_compact_denseRange_hypotheses {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (hinf : ¬ FiniteDimensional ℂ E)
    {T : E →L[ℂ] E} (hT_comp : IsCompactOperator T) (hT_dense : DenseRange T) :
    IsStronglyCompact (commutant ({T} : Set (E →L[ℂ] E))) ∧
      IsLocalizing (commutant ({ContinuousLinearMap.precomp ℂ T} :
        Set (StrongDual ℂ E →L[ℂ] StrongDual ℂ E))) ∧
      (∃ M : Submodule ℂ (StrongDual ℂ E),
        IsInvariantSubspace (ContinuousLinearMap.precomp ℂ T) M ∧ M ≠ ⊥ ∧ M ≠ ⊤) := by
  have hT_ne : T ≠ 0 := ne_zero_of_denseRange_of_not_finiteDimensional hinf hT_dense
  let TStar : StrongDual ℂ E →L[ℂ] StrongDual ℂ E := ContinuousLinearMap.precomp ℂ T
  have hTStar_comp : IsCompactOperator TStar := IsCompactOperator.precomp hT_comp
  have hTStar_ne : TStar ≠ 0 := fun h0 ↦ hT_ne <| precomp_injective <| by
    calc ContinuousLinearMap.precomp ℂ T = TStar := rfl
      _ = 0 := h0
      _ = ContinuousLinearMap.precomp ℂ 0 := by ext f x; simp
  have hsc : IsStronglyCompact (commutant ({T} : Set (E →L[ℂ] E))) :=
    isStronglyCompact_centralizer_of_compact_denseRange hT_comp hT_dense
  have hloc : IsLocalizing (commutant ({TStar} : Set _)) :=
    isLocalizing_of_exists_compact ⟨TStar, by simp [mem_commutant_iff], hTStar_comp, hTStar_ne⟩
  have hinf_dual : ¬ FiniteDimensional ℂ (StrongDual ℂ E) := by
    intro hfin
    have : FiniteDimensional ℂ (StrongDual ℂ (StrongDual ℂ E)) := inferInstance
    exact hinf (FiniteDimensional.of_injective
      (NormedSpace.inclusionInDoubleDual ℂ E).toLinearMap
      (NormedSpace.inclusionInDoubleDualLi ℂ).injective)
  have hTStar_nonscalar :
      ∀ c : ℂ, TStar ≠ c • ContinuousLinearMap.id ℂ (StrongDual ℂ E) := by
    intro c hc
    rcases eq_or_ne c 0 with rfl | hc0
    · exact hTStar_ne (by simpa using hc)
    · have hid : ContinuousLinearMap.id ℂ (StrongDual ℂ E) =
          (c⁻¹ • ContinuousLinearMap.id ℂ (StrongDual ℂ E)).comp TStar := by
        rw [hc, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.id_comp, smul_smul, mul_inv_cancel₀ hc0, one_smul]
      have hId_comp : IsCompactOperator (_root_.id : StrongDual ℂ E → StrongDual ℂ E) := by
        have hcomp : IsCompactOperator (ContinuousLinearMap.id ℂ (StrongDual ℂ E)) := by
          rw [hid, ContinuousLinearMap.coe_comp]
          exact hTStar_comp.clm_comp (c⁻¹ • ContinuousLinearMap.id ℂ (StrongDual ℂ E))
        simpa [ContinuousLinearMap.coe_id'] using hcomp
      exact hinf_dual (FiniteDimensional.of_isCompactOperator_id hId_comp)
  obtain ⟨M, hM_hyper, hM_bot, hM_top⟩ :=
    corollary_lomonosov hTStar_nonscalar hTStar_comp hTStar_ne (Commute.refl TStar)
  exact ⟨hsc, hloc, ⟨M, hM_hyper.isInvariantSubspace, hM_bot, hM_top⟩⟩

end MainResults

section Witness

private lemma hilbert_reflexive {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ H) := by
  intro Φ
  let ψ : H →L[ℂ] ℂ :=
    { toFun := fun y ↦ starRingEnd ℂ (Φ (InnerProductSpace.toDual ℂ H y))
      map_add' := fun y₁ y₂ ↦ by simp
      map_smul' := fun c y ↦ by
        simp only [LinearIsometryEquiv.map_smulₛₗ, Φ.map_smul, smul_eq_mul, map_mul,
          Complex.conj_conj, RingHom.id_apply]
      cont :=
        (Complex.conjCLE.continuous.comp Φ.continuous).comp
          (InnerProductSpace.toDual ℂ H).continuous }
  refine ⟨(InnerProductSpace.toDual ℂ H).symm ψ, ?_⟩
  ext f
  let y := (InnerProductSpace.toDual ℂ H).symm f
  have hf : f = InnerProductSpace.toDual ℂ H y :=
    ((InnerProductSpace.toDual ℂ H).apply_symm_apply f).symm
  rw [hf]
  change (InnerProductSpace.toDual ℂ H y) ((InnerProductSpace.toDual ℂ H).symm ψ) = _
  rw [InnerProductSpace.toDual_apply_apply, ← inner_conj_symm,
    ← InnerProductSpace.toDual_apply_apply (𝕜 := ℂ),
    (InnerProductSpace.toDual ℂ H).apply_symm_apply ψ]
  exact Complex.conj_conj _

/-- Non-vacuity witness on the infinite-dimensional Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`:
the compact self-adjoint diagonal operator `T eₙ = 2⁻ⁿ eₙ` has dense range, is essentially
normal, has strongly compact commutant `{T}'`, localizing and weak-\* operator closed adjoint
algebra `({T}')* = {T*}'`, and a nontrivial closed invariant subspace for `T*`. -/
theorem section3_lp2_witness :
    ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      IsCompactOperator T ∧ T ≠ 0 ∧ DenseRange T ∧ IsEssentiallyNormal T ∧
      IsStronglyCompact (commutant ({T} : Set _)) ∧
      IsLocalizing (commutant ({ContinuousLinearMap.precomp ℂ T} :
        Set (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ]
          StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)))) ∧
      IsLocalizing (adjointAlgebra (commutant ({T} : Set _))) ∧
      IsWStarOTClosed (adjointAlgebra (commutant ({T} : Set _))) ∧
      ∃ M : Submodule ℂ (StrongDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
        IsInvariantSubspace (ContinuousLinearMap.precomp ℂ T) M ∧ M ≠ ⊥ ∧ M ≠ ⊤ := by
  have hinf : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    intro hfin
    have : FiniteDimensional ℂ (ℕ →₀ ℂ) := FiniteDimensional.of_injective
      (Finsupp.linearCombination ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)))
      lp.linearIndependent_single_one
    have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ ℂ (ℕ →₀ ℂ))
    exact not_finite ℕ
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) :=
    hilbert_reflexive
  let c : ℕ → ℝ≥0 := fun n ↦ ⟨(2⁻¹ : ℝ) ^ n, by positivity⟩
  have hc_anti : Antitone c := fun _ _ hmn ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  let d : lp (fun _ : ℕ ↦ ℂ) ∞ := lp.ofAntitone ℂ hc_anti
  let T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := lp.diagonalCLM (p := 2) d
  have hd_tendsto : Tendsto (fun i ↦ ‖d i‖) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have hnorm : (fun i : ℕ ↦ ‖d i‖) = fun i : ℕ ↦ (2⁻¹ : ℝ) ^ i := by
      ext i
      rw [lp.norm_ofAntitone_apply]
      rfl
    rw [hnorm]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hT_comp : IsCompactOperator T := lp.isCompactOperator_diagonalCLM d hd_tendsto
  have hT_ne : T ≠ 0 := by
    intro h0
    have h00 : T (lp.single 2 0 1) 0 = 0 := by rw [h0]; simp
    rw [show T = lp.diagonalCLM (p := 2) d from rfl, lp.diagonalCLM_apply, lp.single_apply_self,
      mul_one] at h00
    change lp.ofAntitone ℂ hc_anti 0 = 0 at h00
    rw [lp.ofAntitone_apply] at h00
    change (((2⁻¹ : ℝ) ^ 0 : ℝ) : ℂ) = 0 at h00
    norm_num at h00
  have hT_dense : DenseRange T := by
    intro x
    have hsingle (i : ℕ) (a : ℂ) : lp.single 2 i a ∈ Set.range T := by
      refine ⟨lp.single 2 i ((2 : ℂ) ^ i * a), ?_⟩
      ext k
      rw [show T = lp.diagonalCLM (p := 2) d from rfl, lp.diagonalCLM_apply, lp.single_apply,
        Pi.single_apply, lp.single_apply, Pi.single_apply]
      by_cases hk : k = i
      · subst hk
        have hd_eq : d k = ((2 : ℂ)⁻¹) ^ k := by
          change lp.ofAntitone ℂ hc_anti k = ((2 : ℂ)⁻¹) ^ k
          rw [lp.ofAntitone_apply]
          change (((2⁻¹ : ℝ) ^ k : ℝ) : ℂ) = ((2 : ℂ)⁻¹) ^ k
          push_cast; rfl
        simp only [ite_true]
        rw [hd_eq, ← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero k two_ne_zero), one_mul]
      · simp [hk]
    have hsum_mem : ∀ s : Finset ℕ, (∑ i ∈ s, lp.single 2 i (x i)) ∈ Set.range T := fun s ↦
      Submodule.sum_mem (LinearMap.range T.toLinearMap) fun i _ ↦ hsingle i (x i)
    exact mem_closure_of_tendsto (lp.hasSum_single (by norm_num) x) (Eventually.of_forall hsum_mem)
  have hT_adj : T.adjoint = T := by
    apply ContinuousLinearMap.ext
    intro x
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    have hdn : starRingEnd ℂ (d n) = d n := by
      change starRingEnd ℂ (lp.ofAntitone ℂ hc_anti n) = lp.ofAntitone ℂ hc_anti n
      rw [lp.ofAntitone_apply]
      exact Complex.conj_ofReal _
    simp only [RCLike.inner_apply', show T = lp.diagonalCLM (p := 2) d from rfl,
      lp.diagonalCLM_apply, map_mul, hdn]
    ring
  have hT_en : IsEssentiallyNormal T := by
    rw [isEssentiallyNormal_iff, hT_adj, sub_self]
    exact isCompactOperator_zero
  obtain ⟨hsc, hloc, hM⟩ := remark_compact_denseRange_hypotheses hinf hT_comp hT_dense
  have heq := adjointAlgebra_commutant_eq_of_reflexive hrefl T
  refine ⟨T, hinf, hrefl, hT_comp, hT_ne, hT_dense, hT_en, hsc, hloc, ?_, ?_, hM⟩
  · rw [heq]; exact hloc
  · rw [heq]; exact Subalgebra.isWStarOTClosed_centralizer_precomp T

end Witness

end Papers.arxiv_1210_5557

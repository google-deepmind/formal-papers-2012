module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua Zhou, Kenneth Lange, "Path Following in
   the Exact Penalty Method of Convex Programming", arXiv:1201.3593 (v1),
   https://arxiv.org/abs/1201.3593. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_1201_3593.PathStationarity

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

/-!
# Path Following Algorithm: Solution Path Continuity and Active Multipliers

Formalization under standard Lean axioms of the path existence, uniqueness, continuity, active-set
partition, and local multiplier continuity theorems (Proposition 3.2) in Section 3 of Hua Zhou
and Kenneth Lange, *Path Following in the Exact Penalty Method of Convex Programming*
(`arXiv:1201.3593`). First-order subdifferential stationarity (Proposition 3.1) is imported from
`PathStationarity`.

## Main declarations

* `Papers.arxiv_1201_3593.existsUnique_isMinOn_penalized`,
  `Papers.arxiv_1201_3593.continuousOn_solutionPath_Icc`,
  `Papers.arxiv_1201_3593.continuousOn_solutionPath_Ioi`
* `Papers.arxiv_1201_3593.negEqSet`, `Papers.arxiv_1201_3593.zeroEqSet`,
  `Papers.arxiv_1201_3593.posEqSet`, `Papers.arxiv_1201_3593.negIneqSet`,
  `Papers.arxiv_1201_3593.zeroIneqSet`, `Papers.arxiv_1201_3593.posIneqSet`
* `Papers.arxiv_1201_3593.activeJacMatrix`, `Papers.arxiv_1201_3593.inactiveGradSum`,
  `Papers.arxiv_1201_3593.activeMultipliers_eq_short_stationaryeq`,
  `Papers.arxiv_1201_3593.existsUnique_continuousOn_coeffs_near`

## Source correspondence

Corresponds to `path-convprog.tex`, Section 3
(Proposition 3.2).

-/

@[expose] public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace Pointwise

namespace Papers.arxiv_1201_3593

/-! ### 2. Solution Path Existence, Uniqueness, Continuity, and Multipliers -/

section PathExistenceAndContinuity

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

private lemma continuous_sum_of_continuous {α X : Type*} [TopologicalSpace X]
    (s : Finset α) (φ : α → X → ℝ) (hφ : ∀ a ∈ s, Continuous (φ a)) :
    Continuous (fun y ↦ ∑ a ∈ s, φ a y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hφ a (Finset.mem_insert_self a s)).fun_add
      (ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma continuous_penalized {f : E → ℝ} {g : ιEq → E → ℝ} {h : ιIneq → E → ℝ} (ρ : ℝ)
    (hf : Continuous f) (hg : ∀ i, Continuous (g i)) (hh : ∀ j, Continuous (h j)) :
    Continuous (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) :=
  (hf.add (continuous_const.mul (continuous_sum_of_continuous Finset.univ
    (fun i y ↦ |g i y|) fun i _ ↦ (hg i).abs))).add
    (continuous_const.mul (continuous_sum_of_continuous Finset.univ
      (fun j y ↦ max (0 : ℝ) (h j y)) fun j _ ↦ continuous_const.max (hh j)))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma closedBall_bound_of_coercive {φ : E → ℝ} (hcoerc : Tendsto φ (cocompact E) atTop)
    (M : ℝ) : ∃ R > 0, ∀ y, y ∉ closedBall (0 : E) R → M ≤ φ y := by
  have hev : ∀ᶠ y in cocompact E, M ≤ φ y := hcoerc.eventually (eventually_ge_atTop M)
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hev
  rcases hev with ⟨K, hK, hKM⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  refine ⟨max R 1, by positivity, fun y hy ↦ hKM fun hyK ↦
    hy (hR.trans (closedBall_subset_closedBall (le_max_left R 1)) hyK)⟩

/-- **Existence and uniqueness of the penalized minimizer**: when `E` is finite-dimensional,
`f, g, h` are continuous, and `E_ρ` is strictly convex and coercive, `E_ρ` admits a unique global
minimizer. -/
theorem existsUnique_isMinOn_penalized
    {f : E → ℝ} {g : ιEq → E → ℝ} {h : ιIneq → E → ℝ} {ρ : ℝ}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i)) (hh : ∀ j, Continuous (h j))
    (hstrict : StrictConvexOn ℝ Set.univ
      (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)))
    (hcoerc : Tendsto (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y))
      (cocompact E) atTop) :
    ∃! x : E, IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ x := by
  let Eρ : E → ℝ := fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)
  obtain ⟨R, hR, hbd⟩ := closedBall_bound_of_coercive hcoerc (Eρ 0 + 1)
  obtain ⟨x, _, hxmin⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR.le⟩ (continuous_penalized ρ hf hg hh).continuousOn
  have hxmin_univ : IsMinOn Eρ Set.univ x := fun y _ ↦ by
    by_cases hy : y ∈ closedBall (0 : E) R
    · exact hxmin hy
    · exact (hxmin (mem_closedBall_self hR.le)).trans (by linarith [hbd y hy])
  exact ⟨x, hxmin_univ, fun z hz ↦ hstrict.eq_of_isMinOn hz hxmin_univ (mem_univ z) (mem_univ x)⟩

/-- Convex-hypothesis version of `existsUnique_isMinOn_penalized` (automatically deducing
continuity on finite-dimensional `E`). -/
theorem existsUnique_isMinOn_penalized_of_convex
    {f : E → ℝ} {g : ιEq → E → ℝ} {h : ιIneq → E → ℝ} {ρ : ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j))
    (hstrict : StrictConvexOn ℝ Set.univ
      (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)))
    (hcoerc : Tendsto (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y))
      (cocompact E) atTop) :
    ∃! x : E, IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ x :=
  existsUnique_isMinOn_penalized
    (continuousOn_univ.1 (by rw [← interior_univ]; exact hf_conv.continuousOn_interior))
    (fun i ↦ continuousOn_univ.1
      (by rw [← interior_univ]; exact (hg_conv i).continuousOn_interior))
    (fun j ↦ continuousOn_univ.1
      (by rw [← interior_univ]; exact (hh_conv j).continuousOn_interior))
    hstrict hcoerc

/-- **Continuity of the solution path on compact `[a, b]`**: if `E_a` is coercive and `x ρ`
minimizes strictly convex `E_ρ` for all `ρ ∈ [a, b]`, then `x` is continuous on `[a, b]`. -/
theorem continuousOn_solutionPath_Icc
    {f : E → ℝ} {g : ιEq → E → ℝ} {h : ιIneq → E → ℝ} {x : ℝ → E} {a b : ℝ}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i)) (hh : ∀ j, Continuous (h j))
    (hcoerc : Tendsto (fun y ↦ f y + a * ∑ i, |g i y| + a * ∑ j, max 0 (h j y))
      (cocompact E) atTop)
    (hstrict : ∀ ρ ∈ Set.Icc a b, StrictConvexOn ℝ Set.univ
      (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)))
    (hmin : ∀ ρ ∈ Set.Icc a b,
      IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ (x ρ)) :
    ContinuousOn x (Set.Icc a b) := by
  let E_ (ρ : ℝ) (y : E) : ℝ := f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)
  have hmono : ∀ {r₁ r₂ : ℝ} (_hr : r₁ ≤ r₂) (y : E), E_ r₁ y ≤ E_ r₂ y := fun hr y ↦ by
    have s1 : 0 ≤ ∑ i : ιEq, |g i y| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have s2 : 0 ≤ ∑ j : ιIneq, max (0 : ℝ) (h j y) := Finset.sum_nonneg fun j _ ↦ le_max_left _ _
    simp only [E_]; nlinarith
  obtain ⟨R, _, hbd⟩ := closedBall_bound_of_coercive hcoerc (E_ b 0 + 1)
  have hx_mem : ∀ ρ ∈ Set.Icc a b, x ρ ∈ closedBall (0 : E) R := fun ρ hρ ↦ by
    by_contra hxR
    have h1 : E_ b 0 + 1 ≤ E_ a (x ρ) := by simpa [E_] using hbd (x ρ) hxR
    have h2 : E_ a (x ρ) ≤ E_ ρ (x ρ) := hmono hρ.1 (x ρ)
    have h3 : E_ ρ (x ρ) ≤ E_ ρ 0 := hmin ρ hρ (mem_univ 0)
    have h4 : E_ ρ 0 ≤ E_ b 0 := hmono hρ.2 0
    linarith
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u r hu
  have hcompact : IsCompact (closedBall (0 : E) R) := isCompact_closedBall 0 R
  refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
  obtain ⟨y, _, ψ, hψ, hy⟩ := hcompact.tendsto_subseq fun n ↦ hx_mem (u (φ n)).1 (u (φ n)).2
  have huy : Tendsto (fun n ↦ (u (φ (ψ n))).1) atTop (𝓝 r.1) :=
    (continuousAt_subtype_val.tendsto.comp hu).comp (hφ.comp hψ.tendsto_atTop)
  have hy_min : IsMinOn (E_ r.1) Set.univ y := fun z _ ↦ by
    have hle : ∀ n, E_ (u (φ (ψ n))).1 (x (u (φ (ψ n))).1) ≤ E_ (u (φ (ψ n))).1 z := fun n ↦
      hmin _ (u (φ (ψ n))).2 (mem_univ z)
    have ht1 : Tendsto (fun n ↦ E_ (u (φ (ψ n))).1 (x (u (φ (ψ n))).1))
        atTop (𝓝 (E_ r.1 y)) := by
      have hc1 : Continuous (fun p : ℝ × E ↦ ∑ i : ιEq, |g i p.2|) :=
        continuous_sum_of_continuous Finset.univ (fun i (p : ℝ × E) ↦ |g i p.2|) fun i _ ↦
          ((hg i).comp continuous_snd).abs
      have hc2 : Continuous (fun p : ℝ × E ↦ ∑ j : ιIneq, max (0 : ℝ) (h j p.2)) :=
        continuous_sum_of_continuous Finset.univ (fun j (p : ℝ × E) ↦ max (0 : ℝ) (h j p.2))
          fun j _ ↦ continuous_const.max ((hh j).comp continuous_snd)
      have hc : Continuous (fun p : ℝ × E ↦ E_ p.1 p.2) :=
        ((hf.comp continuous_snd).add (continuous_fst.mul hc1)).add (continuous_fst.mul hc2)
      exact (hc.tendsto (r.1, y)).comp (huy.prodMk_nhds hy)
    have ht2 : Tendsto (fun n ↦ E_ (u (φ (ψ n))).1 z) atTop (𝓝 (E_ r.1 z)) := by
      have hc : Continuous (fun ρ : ℝ ↦ E_ ρ z) :=
        (continuous_const.add (continuous_id.mul continuous_const)).add
          (continuous_id.mul continuous_const)
      exact (hc.tendsto r.1).comp huy
    exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hle)
  have hy_eq : y = x r.1 := (hstrict r.1 r.2).eq_of_isMinOn hy_min (hmin r.1 r.2)
    (mem_univ y) (mem_univ (x r.1))
  have hy' : Tendsto (fun n ↦ x (u (φ (ψ n))).1) atTop (𝓝 (x r.1)) := hy_eq ▸ hy
  exact ⟨ψ, by simpa [Set.domRestrict_apply] using hy'⟩

/-- Continuity of the solution path on `Set.Ici 0`. -/
theorem continuousOn_solutionPath_Ici
    {f : E → ℝ} {g : ιEq → E → ℝ} {h : ιIneq → E → ℝ} {x : ℝ → E}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i)) (hh : ∀ j, Continuous (h j))
    (hcoerc0 : Tendsto f (cocompact E) atTop)
    (hstrict : ∀ ρ ≥ 0, StrictConvexOn ℝ Set.univ
      (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)))
    (hmin : ∀ ρ ≥ 0,
      IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ (x ρ)) :
    ContinuousOn x (Set.Ici (0 : ℝ)) := by
  intro ρ₀ (hρ₀ : 0 ≤ ρ₀)
  have hcoerc' : Tendsto (fun y ↦ f y + 0 * ∑ i, |g i y| + 0 * ∑ j, max 0 (h j y))
      (cocompact E) atTop := by simpa using hcoerc0
  have hcont := continuousOn_solutionPath_Icc (x := x) (a := 0) (b := ρ₀ + 1)
    hf hg hh hcoerc' (fun r hr ↦ hstrict r hr.1) (fun r hr ↦ hmin r hr.1)
  have hnhds : Set.Icc (0 : ℝ) (ρ₀ + 1) ∈ 𝓝[Set.Ici 0] ρ₀ :=
    mem_nhdsWithin.2 ⟨Set.Iio (ρ₀ + 1), isOpen_Iio, by simp, fun _ ht ↦ ⟨ht.2, ht.1.le⟩⟩
  exact (hcont ρ₀ ⟨hρ₀, by linarith⟩).mono_of_mem_nhdsWithin hnhds

/-- Continuity of the solution path on `Set.Ioi 0`. -/
theorem continuousOn_solutionPath_Ioi
    {f : E → ℝ} {g : ιEq → E → ℝ} {h : ιIneq → E → ℝ} {x : ℝ → E}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i)) (hh : ∀ j, Continuous (h j))
    (hcoerc : ∀ ρ > 0, Tendsto (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y))
      (cocompact E) atTop)
    (hstrict : ∀ ρ > 0, StrictConvexOn ℝ Set.univ
      (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)))
    (hmin : ∀ ρ > 0,
      IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ (x ρ)) :
    ContinuousOn x (Set.Ioi (0 : ℝ)) := by
  intro ρ₀ (hρ₀ : 0 < ρ₀)
  have hcont := continuousOn_solutionPath_Icc (x := x) (a := ρ₀ / 2) (b := ρ₀ + 1)
    hf hg hh (hcoerc (ρ₀ / 2) (by linarith))
    (fun r hr ↦ hstrict r (by linarith [hr.1])) (fun r hr ↦ hmin r (by linarith [hr.1]))
  have hmem : Set.Icc (ρ₀ / 2) (ρ₀ + 1) ∈ 𝓝 ρ₀ := Icc_mem_nhds (by linarith) (by linarith)
  exact ((hcont ρ₀ ⟨by linarith, by linarith⟩).continuousAt hmem).continuousWithinAt

end PathExistenceAndContinuity

section ActiveSetsAndMultipliers

section IndexSets

variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Negative-residual equality constraint index set `N_E(x) = {i | g_i(x) < 0}`. -/
def negEqSet (g : ιEq → E → ℝ) (x : E) : Finset ιEq :=
  by classical exact Finset.univ.filter fun i ↦ g i x < 0
/-- Active equality constraint index set `Z_E(x) = {i | g_i(x) = 0}`. -/
def zeroEqSet (g : ιEq → E → ℝ) (x : E) : Finset ιEq :=
  by classical exact Finset.univ.filter fun i ↦ g i x = 0
/-- Positive-residual equality constraint index set `P_E(x) = {i | g_i(x) > 0}`. -/
def posEqSet (g : ιEq → E → ℝ) (x : E) : Finset ιEq :=
  by classical exact Finset.univ.filter fun i ↦ 0 < g i x
/-- Strictly satisfied inequality constraint index set `N_I(x) = {j | h_j(x) < 0}`. -/
def negIneqSet (h : ιIneq → E → ℝ) (x : E) : Finset ιIneq :=
  by classical exact Finset.univ.filter fun j ↦ h j x < 0
/-- Active inequality constraint index set `Z_I(x) = {j | h_j(x) = 0}`. -/
def zeroIneqSet (h : ιIneq → E → ℝ) (x : E) : Finset ιIneq :=
  by classical exact Finset.univ.filter fun j ↦ h j x = 0
/-- Violated inequality constraint index set `P_I(x) = {j | h_j(x) > 0}`. -/
def posIneqSet (h : ιIneq → E → ℝ) (x : E) : Finset ιIneq :=
  by classical exact Finset.univ.filter fun j ↦ 0 < h j x

@[simp, grind =] theorem mem_negEqSet_iff {g : ιEq → E → ℝ} {x : E} {i : ιEq} :
    i ∈ negEqSet g x ↔ g i x < 0 := by classical simp [negEqSet]
@[simp, grind =] theorem mem_zeroEqSet_iff {g : ιEq → E → ℝ} {x : E} {i : ιEq} :
    i ∈ zeroEqSet g x ↔ g i x = 0 := by classical simp [zeroEqSet]
@[simp, grind =] theorem mem_posEqSet_iff {g : ιEq → E → ℝ} {x : E} {i : ιEq} :
    i ∈ posEqSet g x ↔ 0 < g i x := by classical simp [posEqSet]
@[simp, grind =] theorem mem_negIneqSet_iff {h : ιIneq → E → ℝ} {x : E} {j : ιIneq} :
    j ∈ negIneqSet h x ↔ h j x < 0 := by classical simp [negIneqSet]
@[simp, grind =] theorem mem_zeroIneqSet_iff {h : ιIneq → E → ℝ} {x : E} {j : ιIneq} :
    j ∈ zeroIneqSet h x ↔ h j x = 0 := by classical simp [zeroIneqSet]
@[simp, grind =] theorem mem_posIneqSet_iff {h : ιIneq → E → ℝ} {x : E} {j : ιIneq} :
    j ∈ posIneqSet h x ↔ 0 < h j x := by classical simp [posIneqSet]
end IndexSets

section InactiveGradSumBasic
variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Inactive-constraint gradient sum `u_{N_E, P_E, P_I}(x)` over prescribed finite index sets. -/
def inactiveGradSumOn (N_E P_E : Finset ιEq) (P_I : Finset ιIneq)
    (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ) (x : E) : E :=
  -∑ i ∈ N_E, gradient (g i) x + ∑ i ∈ P_E, gradient (g i) x + ∑ j ∈ P_I, gradient (h j) x
/-- Definitional unfolding of `inactiveGradSumOn`. -/
theorem inactiveGradSumOn_def (N_E P_E : Finset ιEq) (P_I : Finset ιIneq)
    (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ) (x : E) : inactiveGradSumOn N_E P_E P_I g h x =
    -∑ i ∈ N_E, gradient (g i) x + ∑ i ∈ P_E, gradient (g i) x + ∑ j ∈ P_I, gradient (h j) x := rfl
/-- Inactive-constraint gradient sum `u_{\bar Z}(x)` at `x`. -/
def inactiveGradSum [Fintype ιEq] [Fintype ιIneq]
    (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ) (x : E) : E :=
  inactiveGradSumOn (negEqSet g x) (posEqSet g x) (posIneqSet h x) g h x
/-- Definitional unfolding of `inactiveGradSum`. -/
theorem inactiveGradSum_def [Fintype ιEq] [Fintype ιIneq] (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ)
    (x : E) : inactiveGradSum g h x =
      inactiveGradSumOn (negEqSet g x) (posEqSet g x) (posIneqSet h x) g h x := rfl
end InactiveGradSumBasic

section ActiveJacBasic

variable {ι ιEq ιIneq : Type*} [Fintype ι]

/-- Active constraint Jacobian matrix `U_{Z_E, Z_I}(x)` with rows given by gradients of `g_i`
(`i ∈ Z_E`) and `h_j` (`j ∈ Z_I`). -/
def activeJacMatrixOn (Z_E : Finset ιEq) (Z_I : Finset ιIneq)
    (g : ιEq → EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : Matrix (↥Z_E ⊕ ↥Z_I) ι ℝ :=
  Matrix.of (Sum.elim (fun i ↦ (gradient (g i.1) x).ofLp) (fun j ↦ (gradient (h j.1) x).ofLp))

/-- Definitional unfolding of `activeJacMatrixOn`. -/
theorem activeJacMatrixOn_def (Z_E : Finset ιEq) (Z_I : Finset ιIneq)
    (g : ιEq → EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : activeJacMatrixOn Z_E Z_I g h x =
      Matrix.of (Sum.elim (fun i ↦ (gradient (g i.1) x).ofLp)
        (fun j ↦ (gradient (h j.1) x).ofLp)) := rfl

@[simp, grind =] theorem activeJacMatrixOn_inl (Z_E : Finset ιEq) (Z_I : Finset ιIneq)
    (g : ιEq → EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (i : ↥Z_E) (k : ι) :
    activeJacMatrixOn Z_E Z_I g h x (Sum.inl i) k = (gradient (g i.1) x).ofLp k := rfl

@[simp, grind =] theorem activeJacMatrixOn_inr (Z_E : Finset ιEq) (Z_I : Finset ιIneq)
    (g : ιEq → EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (j : ↥Z_I) (k : ι) :
    activeJacMatrixOn Z_E Z_I g h x (Sum.inr j) k = (gradient (h j.1) x).ofLp k := rfl

/-- Active constraint Jacobian matrix `U_Z(x)` at `x`. -/
def activeJacMatrix [Fintype ιEq] [Fintype ιIneq]
    (g : ιEq → EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : Matrix (↥(zeroEqSet g x) ⊕ ↥(zeroIneqSet h x)) ι ℝ :=
  activeJacMatrixOn (zeroEqSet g x) (zeroIneqSet h x) g h x

/-- Definitional unfolding of `activeJacMatrix`. -/
theorem activeJacMatrix_def [Fintype ιEq] [Fintype ιIneq] (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    activeJacMatrix g h x = activeJacMatrixOn (zeroEqSet g x) (zeroIneqSet h x) g h x := rfl

/-- Full row rank of `activeJacMatrixOn` is equivalent to linear independence of the active
constraint gradients. -/
theorem hasFullRowRank_activeJacMatrixOn_iff_linearIndependent
    (Z_E : Finset ιEq) (Z_I : Finset ιIneq)
    (g : ιEq → EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    (activeJacMatrixOn Z_E Z_I g h x).HasFullRowRank ↔
      LinearIndependent ℝ (Sum.elim (fun i : ↥Z_E ↦ gradient (g i.1) x)
        (fun j : ↥Z_I ↦ gradient (h j.1) x)) := by
  classical
  let U := activeJacMatrixOn Z_E Z_I g h x
  have hmul : ∀ c : ↥Z_E ⊕ ↥Z_I → ℝ, Uᵀ *ᵥ c =
      (∑ k, c k • Sum.elim (fun i : ↥Z_E ↦ gradient (g i.1) x)
        (fun j : ↥Z_I ↦ gradient (h j.1) x) k).ofLp := fun c ↦ by
    ext l
    simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, U]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases k with i | j <;> simp [activeJacMatrixOn]
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective, Fintype.linearIndependent_iff]
  constructor
  · intro hinj c hc
    have h0 : Uᵀ *ᵥ c = Uᵀ *ᵥ 0 := by rw [hmul c, hmul 0, hc]; simp
    exact fun k ↦ congr_fun (hinj h0) k
  · intro hindep c₁ c₂ hc
    have h0 : Uᵀ *ᵥ (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, hc, sub_self]
    have hsum0 : ∑ k, (c₁ - c₂) k • Sum.elim (fun i : ↥Z_E ↦ gradient (g i.1) x)
        (fun j : ↥Z_I ↦ gradient (h j.1) x) k = 0 := by
      ext l; have hl := congr_fun h0 l; rw [hmul] at hl; exact hl
    ext k; exact sub_eq_zero.1 (hindep (c₁ - c₂) hsum0 k)

end ActiveJacBasic

section ActiveMultipliers

variable {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq] [Fintype ιIneq]

private lemma sum_eq_inactive_add_active_on [DecidableEq ιEq] [DecidableEq ιIneq]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (g : ιEq → E → ℝ) (h : ιIneq → E → ℝ)
    {N_E Z_E P_E : Finset ιEq} {N_I Z_I P_I : Finset ιIneq}
    (ρ : ℝ) (x : E) (s : ιEq → ℝ) (t : ιIneq → ℝ)
    (hstat : IsPathStationary f g h ρ x s t)
    (hNE : N_E ⊆ negEqSet g x) (hPE : P_E ⊆ posEqSet g x)
    (hNI : N_I ⊆ negIneqSet h x) (hPI : P_I ⊆ posIneqSet h x)
    (hpartEq : Disjoint N_E Z_E ∧ Disjoint (N_E ∪ Z_E) P_E ∧ (N_E ∪ Z_E) ∪ P_E = Finset.univ)
    (hpartIn : Disjoint N_I Z_I ∧ Disjoint (N_I ∪ Z_I) P_I ∧ (N_I ∪ Z_I) ∪ P_I = Finset.univ) :
    gradient f x + ρ • inactiveGradSumOn N_E P_E P_I g h x +
      (∑ i : ↥Z_E, (ρ * s i.1) • gradient (g i.1) x) +
      (∑ j : ↥Z_I, (ρ * t j.1) • gradient (h j.1) x) = 0 := by
  rcases hstat with ⟨hsN, _, hsP, htN, _, htP, hsum0⟩
  have hsplitEq : ρ • (∑ i : ιEq, s i • gradient (g i) x) =
      ρ • (-∑ i ∈ N_E, gradient (g i) x + ∑ i ∈ P_E, gradient (g i) x) +
        ∑ i : ↥Z_E, (ρ * s i.1) • gradient (g i.1) x := by
    have h1 : ∑ i ∈ N_E, s i • gradient (g i) x = -∑ i ∈ N_E, gradient (g i) x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [hsN i (mem_negEqSet_iff.1 (hNE hi)), neg_one_smul]
    have h2 : ∑ i ∈ P_E, s i • gradient (g i) x = ∑ i ∈ P_E, gradient (g i) x :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hsP i (mem_posEqSet_iff.1 (hPE hi)), one_smul]
    have h3 : ρ • ∑ i ∈ Z_E, s i • gradient (g i) x =
        ∑ i : ↥Z_E, (ρ * s i.1) • gradient (g i.1) x := by
      rw [Finset.smul_sum]; simp_rw [smul_smul]
      exact (Finset.sum_attach Z_E fun i ↦ (ρ * s i) • gradient (g i) x).symm
    conv_lhs => rw [← hpartEq.2.2, Finset.sum_union hpartEq.2.1, Finset.sum_union hpartEq.1,
      h1, h2, smul_add, smul_add, h3]
    module
  have hsplitIn : ρ • (∑ j : ιIneq, t j • gradient (h j) x) =
      ρ • ∑ j ∈ P_I, gradient (h j) x + ∑ j : ↥Z_I, (ρ * t j.1) • gradient (h j.1) x := by
    have h1 : ∑ j ∈ N_I, t j • gradient (h j) x = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [htN j (mem_negIneqSet_iff.1 (hNI hj)), zero_smul]
    have h2 : ∑ j ∈ P_I, t j • gradient (h j) x = ∑ j ∈ P_I, gradient (h j) x :=
      Finset.sum_congr rfl fun j hj ↦ by rw [htP j (mem_posIneqSet_iff.1 (hPI hj)), one_smul]
    have h3 : ρ • ∑ j ∈ Z_I, t j • gradient (h j) x =
        ∑ j : ↥Z_I, (ρ * t j.1) • gradient (h j.1) x := by
      rw [Finset.smul_sum]; simp_rw [smul_smul]
      exact (Finset.sum_attach Z_I fun j ↦ (ρ * t j) • gradient (h j) x).symm
    conv_lhs => rw [← hpartIn.2.2, Finset.sum_union hpartIn.2.1, Finset.sum_union hpartIn.1,
      h1, zero_add, h2, smul_add, h3]
    abel
  rw [inactiveGradSumOn_def, smul_add, smul_add]
  have hcomb : gradient f x + (ρ • -∑ i ∈ N_E, gradient (g i) x +
      ρ • ∑ i ∈ P_E, gradient (g i) x + ρ • ∑ j ∈ P_I, gradient (h j) x) +
      ∑ i : ↥Z_E, (ρ * s i.1) • gradient (g i.1) x +
      ∑ j : ↥Z_I, (ρ * t j.1) • gradient (h j.1) x =
      gradient f x + ρ • ∑ i, s i • gradient (g i) x + ρ • ∑ j, t j • gradient (h j) x := by
    rw [hsplitEq, hsplitIn]; simp only [smul_add]; abel
  rw [← hcomb] at hsum0; exact hsum0

private lemma part_eq_of_point [DecidableEq ιEq] {E : Type*} (g : ιEq → E → ℝ) (x : E) :
    Disjoint (negEqSet g x) (zeroEqSet g x) ∧
      Disjoint (negEqSet g x ∪ zeroEqSet g x) (posEqSet g x) ∧
      (negEqSet g x ∪ zeroEqSet g x) ∪ posEqSet g x = Finset.univ := by
  refine ⟨Finset.disjoint_left.2 fun i h1 h2 ↦ by simp at h1 h2; linarith,
    Finset.disjoint_left.2 fun i h1 h2 ↦ by
      simp only [Finset.mem_union, mem_negEqSet_iff, mem_zeroEqSet_iff, mem_posEqSet_iff] at h1 h2
      rcases h1 with h1 | h1 <;> linarith, ?_⟩
  ext i; simp only [Finset.mem_union, mem_negEqSet_iff, mem_zeroEqSet_iff, mem_posEqSet_iff,
    Finset.mem_univ, iff_true]
  rcases lt_trichotomy (g i x) 0 with h | h | h <;> simp [h]

private lemma part_ineq_of_point [DecidableEq ιIneq] {E : Type*} (h : ιIneq → E → ℝ) (x : E) :
    Disjoint (negIneqSet h x) (zeroIneqSet h x) ∧
      Disjoint (negIneqSet h x ∪ zeroIneqSet h x) (posIneqSet h x) ∧
      (negIneqSet h x ∪ zeroIneqSet h x) ∪ posIneqSet h x = Finset.univ := by
  refine ⟨Finset.disjoint_left.2 fun j h1 h2 ↦ by simp at h1 h2; linarith,
    Finset.disjoint_left.2 fun j h1 h2 ↦ by
      simp only [Finset.mem_union, mem_negIneqSet_iff, mem_zeroIneqSet_iff,
        mem_posIneqSet_iff] at h1 h2
      rcases h1 with h1 | h1 <;> linarith, ?_⟩
  ext j; simp only [Finset.mem_union, mem_negIneqSet_iff, mem_zeroIneqSet_iff, mem_posIneqSet_iff,
    Finset.mem_univ, iff_true]
  rcases lt_trichotomy (h j x) 0 with h' | h' | h' <;> simp [h']

private lemma activeMultipliersOn_eq [DecidableEq ιEq] [DecidableEq ιIneq]
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {N_E Z_E P_E : Finset ιEq}
    {N_I Z_I P_I : Finset ιIneq} {ρ : ℝ} {x : EuclideanSpace ℝ ι}
    {s : ιEq → ℝ} {t : ιIneq → ℝ}
    (hstat : IsPathStationary f g h ρ x s t)
    (hrank : (activeJacMatrixOn Z_E Z_I g h x).HasFullRowRank)
    (hNE : N_E ⊆ negEqSet g x) (hPE : P_E ⊆ posEqSet g x)
    (hNI : N_I ⊆ negIneqSet h x) (hPI : P_I ⊆ posIneqSet h x)
    (hpartEq : Disjoint N_E Z_E ∧ Disjoint (N_E ∪ Z_E) P_E ∧ (N_E ∪ Z_E) ∪ P_E = Finset.univ)
    (hpartIn : Disjoint N_I Z_I ∧ Disjoint (N_I ∪ Z_I) P_I ∧ (N_I ∪ Z_I) ∪ P_I = Finset.univ) :
    Sum.elim (fun i : ↥Z_E ↦ ρ * s i.1) (fun j : ↥Z_I ↦ ρ * t j.1) =
      -((activeJacMatrixOn Z_E Z_I g h x * (activeJacMatrixOn Z_E Z_I g h x)ᵀ)⁻¹ *ᵥ
        (activeJacMatrixOn Z_E Z_I g h x *ᵥ
          (gradient f x + ρ • inactiveGradSumOn N_E P_E P_I g h x).ofLp)) := by
  let U := activeJacMatrixOn Z_E Z_I g h x
  let μ : ↥Z_E ⊕ ↥Z_I → ℝ := Sum.elim (fun i ↦ ρ * s i.1) (fun j ↦ ρ * t j.1)
  have hsum_eq : (gradient f x + ρ • inactiveGradSumOn N_E P_E P_I g h x).ofLp + Uᵀ *ᵥ μ = 0 := by
    have hst := sum_eq_inactive_add_active_on f g h ρ x s t hstat hNE hPE hNI hPI hpartEq hpartIn
    have hUμ : Uᵀ *ᵥ μ = (∑ i : ↥Z_E, (ρ * s i.1) • gradient (g i.1) x +
        ∑ j : ↥Z_I, (ρ * t j.1) • gradient (h j.1) x).ofLp := by
      ext l
      simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul,
        Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, μ, U,
        activeJacMatrixOn_inl, activeJacMatrixOn_inr, mul_comm]
    ext l
    have hl := congrArg (fun v : EuclideanSpace ℝ ι ↦ v.ofLp l) hst
    simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply] at hl ⊢
    have hUμl := congr_fun hUμ l
    simp only [WithLp.ofLp_add, Pi.add_apply] at hUμl
    linarith
  have hlin : (U * Uᵀ) *ᵥ μ =
      -(U *ᵥ (gradient f x + ρ • inactiveGradSumOn N_E P_E P_I g h x).ofLp) := by
    have h1 := congrArg (U *ᵥ ·) hsum_eq
    simp only [Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_mulVec] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hu : IsUnit (U * Uᵀ) := hrank.posDef_mul_transpose.isUnit
  have hmul : (U * Uᵀ)⁻¹ *ᵥ ((U * Uᵀ) *ᵥ μ) = μ := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
      Matrix.one_mulVec]
  change μ = -((U * Uᵀ)⁻¹ *ᵥ (U *ᵥ (gradient f x + ρ • inactiveGradSumOn N_E P_E P_I g h x).ofLp))
  rw [← hmul, hlin, Matrix.mulVec_neg]

/-- **Active multiplier formula (Eq. (7))**: when `U_Z(x)` has full row rank, any
stationary multiplier pair `(s, t)` satisfies
`[λ_{Z_E}; ω_{Z_I}] = -(U_Z U_Zᵀ)⁻¹ U_Z (∇f(x) + ρ u_{\bar Z}(x))`. -/
theorem activeMultipliers_eq_short_stationaryeq
    [DecidableEq ιEq] [DecidableEq ιIneq]
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ ι}
    {s : ιEq → ℝ} {t : ιIneq → ℝ}
    (hstat : IsPathStationary f g h ρ x s t)
    (hrank : (activeJacMatrix g h x).HasFullRowRank) :
    Sum.elim (fun i : ↥(zeroEqSet g x) ↦ ρ * s i.1)
        (fun j : ↥(zeroIneqSet h x) ↦ ρ * t j.1) =
      -((activeJacMatrix g h x * (activeJacMatrix g h x)ᵀ)⁻¹ *ᵥ
        (activeJacMatrix g h x *ᵥ (gradient f x + ρ • inactiveGradSum g h x).ofLp)) :=
  activeMultipliersOn_eq hstat hrank Subset.rfl Subset.rfl Subset.rfl Subset.rfl
    (part_eq_of_point g x) (part_ineq_of_point h x)

/-- **Uniqueness of subdifferential multipliers**: for `ρ > 0`, if `U_Z(x)` has full row rank,
then at most one coefficient pair `(s, t)` satisfies `IsPathStationary f g h ρ x s t`. -/
theorem unique_coeffs_of_hasFullRowRank
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {x : EuclideanSpace ℝ ι}
    {s₁ s₂ : ιEq → ℝ} {t₁ t₂ : ιIneq → ℝ}
    (hstat₁ : IsPathStationary f g h ρ x s₁ t₁) (hstat₂ : IsPathStationary f g h ρ x s₂ t₂)
    (hrank : (activeJacMatrix g h x).HasFullRowRank) :
    s₁ = s₂ ∧ t₁ = t₂ := by
  classical
  have h1 := activeMultipliers_eq_short_stationaryeq hstat₁ hrank
  have h2 := activeMultipliers_eq_short_stationaryeq hstat₂ hrank
  have heq := h1.trans h2.symm
  constructor
  · ext i
    rcases lt_trichotomy (g i x) 0 with hi | hi | hi
    · exact (hstat₁.1 i hi).trans (hstat₂.1 i hi).symm
    · exact mul_left_cancel₀ hρ.ne' (congr_fun heq (Sum.inl ⟨i, mem_zeroEqSet_iff.2 hi⟩))
    · exact (hstat₁.2.2.1 i hi).trans (hstat₂.2.2.1 i hi).symm
  · ext j
    rcases lt_trichotomy (h j x) 0 with hj | hj | hj
    · exact (hstat₁.2.2.2.1 j hj).trans (hstat₂.2.2.2.1 j hj).symm
    · exact mul_left_cancel₀ hρ.ne' (congr_fun heq (Sum.inr ⟨j, mem_zeroIneqSet_iff.2 hj⟩))
    · exact (hstat₁.2.2.2.2.2.1 j hj).trans (hstat₂.2.2.2.2.2.1 j hj).symm

private lemma continuousOn_sum {α X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] {U : Set X}
    (s : Finset α) (φ : α → X → E) (hφ : ∀ a ∈ s, ContinuousOn (φ a) U) :
    ContinuousOn (fun x ↦ ∑ a ∈ s, φ a x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simpa only [Finset.sum_insert ha] using (hφ a (Finset.mem_insert_self a s)).fun_add
      (ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_prod {α X : Type*} [TopologicalSpace X] {U : Set X}
    (s : Finset α) (φ : α → X → ℝ) (hφ : ∀ a ∈ s, ContinuousOn (φ a) U) :
    ContinuousOn (fun x ↦ ∏ a ∈ s, φ a x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using (hφ a (Finset.mem_insert_self a s)).fun_mul
      (ih fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))

private lemma continuousOn_matrix_inv_of_isUnit {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Type*} [TopologicalSpace X] {M : X → Matrix κ κ ℝ} {U : Set X}
    (hM : ∀ i j, ContinuousOn (fun x ↦ M x i j) U) (hunit : ∀ x ∈ U, IsUnit (M x)) :
    ∀ i j, ContinuousOn (fun x ↦ (M x)⁻¹ i j) U := by
  have hdet_cont : ContinuousOn (fun x ↦ (M x).det) U := by
    simp_rw [Matrix.det_apply']
    exact continuousOn_sum Finset.univ _ fun σ _ ↦
      continuousOn_const.mul (continuousOn_prod Finset.univ _ fun i _ ↦ hM (σ i) i)
  have hdet_ne : ∀ x ∈ U, (M x).det ≠ 0 := fun x hx ↦
    ((Matrix.isUnit_iff_isUnit_det _).1 (hunit x hx)).ne_zero
  intro i j
  have hadj_cont : ContinuousOn (fun x ↦ (M x).adjugate i j) U := by
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine continuousOn_sum Finset.univ _ fun σ _ ↦ continuousOn_const.mul
      (continuousOn_prod Finset.univ _ fun k _ ↦ ?_)
    simp only [Matrix.updateRow_apply]
    split_ifs <;> [exact continuousOn_const; exact hM _ k]
  rw [show (fun x ↦ (M x)⁻¹ i j) = fun x ↦ ((M x).det)⁻¹ * (M x).adjugate i j from
    funext fun x ↦ by simp [Matrix.inv_def]]
  exact (hdet_cont.inv₀ hdet_ne).mul hadj_cont

private lemma hasFullRowRank_submatrix_rows {α β : Type*} [Finite α] [Finite β]
    {M : Matrix β ι ℝ} (hM : M.HasFullRowRank) {e : α → β} (he : Function.Injective e) :
    (M.submatrix e id).HasFullRowRank := by
  classical
  have := Fintype.ofFinite α; have := Fintype.ofFinite β
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective] at hM ⊢
  intro c₁ c₂ h
  suffices hsub : c₁ - c₂ = 0 from sub_eq_zero.1 hsub
  let d : β → ℝ := fun b ↦ ∑ a : α, if e a = b then (c₁ - c₂) a else (0 : ℝ)
  have hd : Mᵀ *ᵥ d = 0 := by
    ext k
    have hhk := congr_fun (show (M.submatrix e id)ᵀ *ᵥ (c₁ - c₂) = 0 by
      rw [Matrix.mulVec_sub, h, sub_self]) k
    simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, Matrix.submatrix_apply,
      id_eq, Pi.zero_apply] at hhk ⊢
    calc ∑ b : β, d b * M b k
        = ∑ b : β, ∑ a : α, if e a = b then (c₁ - c₂) a * M (e a) k else (0 : ℝ) :=
            Finset.sum_congr rfl fun b _ ↦ by
              simp only [d, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              split_ifs with hab <;> simp [hab]
      _ = ∑ a : α, ∑ b : β, if e a = b then (c₁ - c₂) a * M (e a) k else (0 : ℝ) :=
            Finset.sum_comm
      _ = 0 := by simpa [Pi.sub_apply] using hhk
  have hd0 : d = 0 := hM (by simpa [Matrix.mulVec_zero] using hd)
  ext a; simpa [d, he.eq_iff] using congr_fun hd0 (e a)

private lemma eventually_finset_open_pred {α X : Type*} [TopologicalSpace X] {x₀ : X}
    (S : Finset α) (φ : α → X → ℝ) (hφ : ∀ a ∈ S, ContinuousAt (φ a) x₀)
    (p : ℝ → Prop) (hp : IsOpen {r : ℝ | p r}) (hS : ∀ a ∈ S, p (φ a x₀)) :
    ∀ᶠ x in 𝓝 x₀, ∀ a ∈ S, p (φ a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)
  | insert a s ha ih =>
    filter_upwards [(hφ a (Finset.mem_insert_self a s)).eventually
        (hp.mem_nhds (hS a (Finset.mem_insert_self a s))),
      ih (fun b hb ↦ hφ b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hS b (Finset.mem_insert_of_mem hb))] with x hx hxs b hb
    rcases Finset.mem_insert.1 hb with rfl | hbs <;> [exact hx; exact hxs b hbs]

/-- **Local uniqueness and continuity of multiplier paths**: if `0 < ρ₀`, `x` is continuous near
`ρ₀` and minimizes `E_ρ` near `ρ₀`, `f` and `h_j` are `C¹` at `x(ρ₀)`, `g_i` are affine, and the
active constraint gradients at `x(ρ₀)` are linearly independent, then there is an open
neighborhood `U ⊆ (0, ∞)` of `ρ₀` and continuous functions `s, t` on `U` that are the unique
stationary multipliers for every `ρ ∈ U`. -/
theorem existsUnique_continuousOn_coeffs_near
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {x : ℝ → EuclideanSpace ℝ ι} {V : Set ℝ} {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hV : V ∈ 𝓝 ρ₀) (hx_cont : ContinuousOn x V)
    (hf_conv : ConvexOn ℝ Set.univ f) (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i)) (hh_conv : ∀ j, ConvexOn ℝ Set.univ (h j))
    (hf_c1 : ContDiffAt ℝ 1 f (x ρ₀)) (hg_diff : ∀ i, DifferentiableAt ℝ (g i) (x ρ₀))
    (hh_c1 : ∀ j, ContDiffAt ℝ 1 (h j) (x ρ₀))
    (hmin : ∀ᶠ ρ in 𝓝 ρ₀,
      IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ (x ρ))
    (hrank : (activeJacMatrix g h (x ρ₀)).HasFullRowRank) :
    ∃ U : Set ℝ, IsOpen U ∧ ρ₀ ∈ U ∧ U ⊆ Set.Ioi 0 ∧
      ∃ (s : ℝ → ιEq → ℝ) (t : ℝ → ιIneq → ℝ),
        (∀ i, ContinuousOn (fun ρ ↦ s ρ i) U) ∧ (∀ j, ContinuousOn (fun ρ ↦ t ρ j) U) ∧
        (∀ ρ ∈ U, IsPathStationary f g h ρ (x ρ) (s ρ) (t ρ) ∧
          ∀ s' t', IsPathStationary f g h ρ (x ρ) s' t' → s' = s ρ ∧ t' = t ρ) := by
  classical
  have hx_at : ContinuousAt x ρ₀ := hx_cont.continuousAt hV
  let N_E₀ := negEqSet g (x ρ₀); let Z_E₀ := zeroEqSet g (x ρ₀); let P_E₀ := posEqSet g (x ρ₀)
  let N_I₀ := negIneqSet h (x ρ₀); let Z_I₀ := zeroIneqSet h (x ρ₀); let P_I₀ := posIneqSet h (x ρ₀)
  have hg_aff (i : ιEq) := affine_regularity_of_differentiableAt (hg_conv i) (hg_conc i) (hg_diff i)
  have hg_cont : ∀ i, Continuous (g i) := fun i ↦ (hg_aff i).1.continuous
  have hg_grad_const : ∀ i y, gradient (g i) y = gradient (g i) (x ρ₀) := fun i y ↦
    gradient_eq_of_affine (hg_conv i) (hg_conc i) (hg_diff i) y
  have hli₀ := (hasFullRowRank_activeJacMatrixOn_iff_linearIndependent Z_E₀ Z_I₀ g h (x ρ₀)).1 hrank
  let Φ : ℝ → (↥Z_E₀ ⊕ ↥Z_I₀) → EuclideanSpace ℝ ι := fun ρ ↦
    Sum.elim (fun i ↦ gradient (g i.1) (x ρ)) (fun j ↦ gradient (h j.1) (x ρ))
  have hΦ_cont : ContinuousAt Φ ρ₀ := continuousAt_pi.2 fun k ↦ match k with
    | Sum.inl i => by simp only [Φ, Sum.elim_inl, hg_grad_const i.1]; exact continuousAt_const
    | Sum.inr j =>
      (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.continuousAt).comp
        ((hh_c1 j.1).continuousAt_fderiv one_ne_zero)).comp hx_at
  have hNE_ev : ∀ᶠ ρ in 𝓝 ρ₀, ∀ i ∈ N_E₀, g i (x ρ) < 0 :=
    hx_at.eventually (eventually_finset_open_pred N_E₀ g (fun i _ ↦ (hg_cont i).continuousAt)
      (· < 0) isOpen_Iio fun _ hi ↦ mem_negEqSet_iff.1 hi)
  have hPE_ev : ∀ᶠ ρ in 𝓝 ρ₀, ∀ i ∈ P_E₀, 0 < g i (x ρ) :=
    hx_at.eventually (eventually_finset_open_pred P_E₀ g (fun i _ ↦ (hg_cont i).continuousAt)
      (0 < ·) isOpen_Ioi fun _ hi ↦ mem_posEqSet_iff.1 hi)
  have hNI_ev : ∀ᶠ ρ in 𝓝 ρ₀, ∀ j ∈ N_I₀, h j (x ρ) < 0 :=
    hx_at.eventually (eventually_finset_open_pred N_I₀ h (fun j _ ↦ (hh_c1 j).continuousAt)
      (· < 0) isOpen_Iio fun _ hj ↦ mem_negIneqSet_iff.1 hj)
  have hPI_ev : ∀ᶠ ρ in 𝓝 ρ₀, ∀ j ∈ P_I₀, 0 < h j (x ρ) :=
    hx_at.eventually (eventually_finset_open_pred P_I₀ h (fun j _ ↦ (hh_c1 j).continuousAt)
      (0 < ·) isOpen_Ioi fun _ hj ↦ mem_posIneqSet_iff.1 hj)
  have hf_ev : ∀ᶠ ρ in 𝓝 ρ₀, ContDiffAt ℝ 1 f (x ρ) :=
    hx_at.eventually (hf_c1.eventually (by simp))
  have hh_ev : ∀ᶠ ρ in 𝓝 ρ₀, ∀ j, ContDiffAt ℝ 1 (h j) (x ρ) :=
    eventually_all.2 fun j ↦ hx_at.eventually ((hh_c1 j).eventually (by simp))
  have hΦ_ev : ∀ᶠ ρ in 𝓝 ρ₀, LinearIndependent ℝ (Φ ρ) :=
    hΦ_cont.eventually (isOpen_setOfPred_linearIndependent.mem_nhds hli₀)
  have hev : ∀ᶠ ρ in 𝓝 ρ₀, ρ ∈ V ∧ 0 < ρ ∧
      IsMinOn (fun y ↦ f y + ρ * ∑ i, |g i y| + ρ * ∑ j, max 0 (h j y)) Set.univ (x ρ) ∧
      ContDiffAt ℝ 1 f (x ρ) ∧ (∀ j, ContDiffAt ℝ 1 (h j) (x ρ)) ∧
      (∀ i ∈ N_E₀, g i (x ρ) < 0) ∧ (∀ i ∈ P_E₀, 0 < g i (x ρ)) ∧
      (∀ j ∈ N_I₀, h j (x ρ) < 0) ∧ (∀ j ∈ P_I₀, 0 < h j (x ρ)) ∧
      LinearIndependent ℝ (Φ ρ) := by
    filter_upwards [hV, Ioi_mem_nhds hρ₀, hmin, hf_ev, hh_ev, hNE_ev, hPE_ev, hNI_ev, hPI_ev,
      hΦ_ev] with ρ hρV hρpos hρmin hfc1 hhc1 hNE hPE hNI hPI hΦ
    exact ⟨hρV, hρpos, hρmin, hfc1, hhc1, hNE, hPE, hNI, hPI, hΦ⟩
  rcases _root_.mem_nhds_iff.1 hev with ⟨U, hU_sub, hU_open, hρ₀_U⟩
  have hstat_exists : ∀ ρ ∈ U, ∃ s t, IsPathStationary f g h ρ (x ρ) s t := fun ρ hρ ↦ by
    obtain ⟨_, hρ_pos, hρ_min, hfc1, hhc1, _⟩ := hU_sub hρ
    exact (isMinOn_penalized_iff_exists_isPathStationary hρ_pos.le hf_conv hg_conv hg_conc hh_conv
      hfc1.differentiableAt_one (fun i ↦ (hg_aff i).1.differentiable (by simp) (x ρ))
      (fun j ↦ (hhc1 j).differentiableAt_one)).1 hρ_min
  let s : ℝ → ιEq → ℝ := fun ρ ↦
    if hρ : ρ ∈ U then Classical.choose (hstat_exists ρ hρ) else 0
  let t : ℝ → ιIneq → ℝ := fun ρ ↦
    if hρ : ρ ∈ U then Classical.choose (Classical.choose_spec (hstat_exists ρ hρ)) else 0
  have hst_spec : ∀ ρ ∈ U, IsPathStationary f g h ρ (x ρ) (s ρ) (t ρ) := fun ρ hρ ↦ by
    dsimp only [s, t]; split_ifs
    exact Classical.choose_spec (Classical.choose_spec (hstat_exists ρ hρ))
  have hrankU : ∀ ρ ∈ U, (activeJacMatrixOn Z_E₀ Z_I₀ g h (x ρ)).HasFullRowRank := fun ρ hρ ↦
    (hasFullRowRank_activeJacMatrixOn_iff_linearIndependent Z_E₀ Z_I₀ g h (x ρ)).2
      (hU_sub hρ).2.2.2.2.2.2.2.2.2
  have hrank_act : ∀ ρ ∈ U, (activeJacMatrix g h (x ρ)).HasFullRowRank := fun ρ hρ ↦ by
    obtain ⟨_, _, _, _, _, hNE, hPE, hNI, hPI, _⟩ := hU_sub hρ
    let e : ↥(zeroEqSet g (x ρ)) ⊕ ↥(zeroIneqSet h (x ρ)) → ↥Z_E₀ ⊕ ↥Z_I₀ := Sum.map
      (fun i ↦ ⟨i.1, by
        have h0 : g i.1 (x ρ) = 0 := mem_zeroEqSet_iff.1 i.2
        rcases lt_trichotomy (g i.1 (x ρ₀)) 0 with hlt | heq | hgt
        · exact absurd (hNE i.1 (mem_negEqSet_iff.2 hlt)) (by linarith)
        · exact mem_zeroEqSet_iff.2 heq
        · exact absurd (hPE i.1 (mem_posEqSet_iff.2 hgt)) (by linarith)⟩)
      (fun j ↦ ⟨j.1, by
        have h0 : h j.1 (x ρ) = 0 := mem_zeroIneqSet_iff.1 j.2
        rcases lt_trichotomy (h j.1 (x ρ₀)) 0 with hlt | heq | hgt
        · exact absurd (hNI j.1 (mem_negIneqSet_iff.2 hlt)) (by linarith)
        · exact mem_zeroIneqSet_iff.2 heq
        · exact absurd (hPI j.1 (mem_posIneqSet_iff.2 hgt)) (by linarith)⟩)
    have he_inj : Function.Injective e := fun a b hab ↦ by
      rcases a with i₁ | j₁ <;> rcases b with i₂ | j₂
      · exact congrArg Sum.inl (Subtype.ext (by simpa [e] using hab))
      · simp [e] at hab
      · simp [e] at hab
      · exact congrArg Sum.inr (Subtype.ext (by simpa [e] using hab))
    have hsub : activeJacMatrix g h (x ρ) =
        (activeJacMatrixOn Z_E₀ Z_I₀ g h (x ρ)).submatrix e id := by ext (i | j) k <;> rfl
    rw [hsub]; exact hasFullRowRank_submatrix_rows (hrankU ρ hρ) he_inj
  have hxU : ContinuousOn x U := hx_cont.mono fun ρ hρ ↦ (hU_sub hρ).1
  have hgradfU : ContinuousOn (fun ρ ↦ gradient f (x ρ)) U := fun ρ hρ ↦
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.continuousAt).comp
      ((hU_sub hρ).2.2.2.1.continuousAt_fderiv one_ne_zero)).tendsto.comp (hxU ρ hρ)
  have hgradhU : ∀ j, ContinuousOn (fun ρ ↦ gradient (h j) (x ρ)) U := fun j ρ hρ ↦
    (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.continuous.continuousAt).comp
      (((hU_sub hρ).2.2.2.2.1 j).continuousAt_fderiv one_ne_zero)).tendsto.comp (hxU ρ hρ)
  let U₀ : ℝ → Matrix (↥Z_E₀ ⊕ ↥Z_I₀) ι ℝ := fun ρ ↦ activeJacMatrixOn Z_E₀ Z_I₀ g h (x ρ)
  let G₀ : ℝ → Matrix (↥Z_E₀ ⊕ ↥Z_I₀) (↥Z_E₀ ⊕ ↥Z_I₀) ℝ := fun ρ ↦ U₀ ρ * (U₀ ρ)ᵀ
  have hU₀_cont : ∀ r k, ContinuousOn (fun ρ ↦ U₀ ρ r k) U := fun r k ↦ by
    rcases r with i | j
    · simp only [U₀, activeJacMatrixOn_inl, hg_grad_const i.1]; exact continuousOn_const
    · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).comp_continuousOn (hgradhU j.1)
  have hG₀_cont : ∀ r₁ r₂, ContinuousOn (fun ρ ↦ G₀ ρ r₁ r₂) U := fun r₁ r₂ ↦ by
    simp only [G₀, Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousOn_sum Finset.univ _ fun k _ ↦ (hU₀_cont r₁ k).mul (hU₀_cont r₂ k)
  have hG₀_inv_cont : ∀ r₁ r₂, ContinuousOn (fun ρ ↦ (G₀ ρ)⁻¹ r₁ r₂) U :=
    continuousOn_matrix_inv_of_isUnit hG₀_cont fun ρ hρ ↦ (hrankU ρ hρ).posDef_mul_transpose.isUnit
  let rhs : ℝ → ι → ℝ := fun ρ k ↦
    (gradient f (x ρ) + ρ • inactiveGradSumOn N_E₀ P_E₀ P_I₀ g h (x ρ)).ofLp k
  have hrhs_cont : ∀ k, ContinuousOn (fun ρ ↦ rhs ρ k) U := fun k ↦ by
    have hu_cont : ContinuousOn (fun ρ ↦ inactiveGradSumOn N_E₀ P_E₀ P_I₀ g h (x ρ)) U := by
      simp only [inactiveGradSumOn_def]
      exact ((ContinuousOn.neg (continuousOn_sum N_E₀ _ fun i _ ↦ by
          rw [show (fun ρ ↦ gradient (g i) (x ρ)) = fun _ ↦ gradient (g i) (x ρ₀) from
            funext fun ρ ↦ hg_grad_const i (x ρ)]
          exact continuousOn_const)).add
        (continuousOn_sum P_E₀ _ fun i _ ↦ by
          rw [show (fun ρ ↦ gradient (g i) (x ρ)) = fun _ ↦ gradient (g i) (x ρ₀) from
            funext fun ρ ↦ hg_grad_const i (x ρ)]
          exact continuousOn_const)).add
        (continuousOn_sum P_I₀ _ fun j _ ↦ hgradhU j)
    exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).comp_continuousOn
      (hgradfU.add (continuousOn_id.smul hu_cont))
  let μ₀ : ℝ → ↥Z_E₀ ⊕ ↥Z_I₀ → ℝ := fun ρ ↦ -((G₀ ρ)⁻¹ *ᵥ (U₀ ρ *ᵥ rhs ρ))
  have hμ₀_cont : ∀ r, ContinuousOn (fun ρ ↦ μ₀ ρ r) U := fun r ↦ by
    simp only [μ₀, Pi.neg_apply, Matrix.mulVec, dotProduct]
    exact (continuousOn_sum Finset.univ _ fun r' _ ↦ (hG₀_inv_cont r r').mul
      (continuousOn_sum Finset.univ _ fun k _ ↦ (hU₀_cont r' k).mul (hrhs_cont k))).neg
  have hμ_eq : ∀ ρ ∈ U, Sum.elim (fun i : ↥Z_E₀ ↦ ρ * s ρ i.1) (fun j : ↥Z_I₀ ↦ ρ * t ρ j.1) =
      μ₀ ρ := fun ρ hρ ↦ by
    obtain ⟨_, _, _, _, _, hNE, hPE, hNI, hPI, _⟩ := hU_sub hρ
    exact activeMultipliersOn_eq (hst_spec ρ hρ) (hrankU ρ hρ)
      (fun i hi ↦ mem_negEqSet_iff.2 (hNE i hi)) (fun i hi ↦ mem_posEqSet_iff.2 (hPE i hi))
      (fun j hj ↦ mem_negIneqSet_iff.2 (hNI j hj)) (fun j hj ↦ mem_posIneqSet_iff.2 (hPI j hj))
      (part_eq_of_point g (x ρ₀)) (part_ineq_of_point h (x ρ₀))
  refine ⟨U, hU_open, hρ₀_U, fun ρ hρ ↦ (hU_sub hρ).2.1, s, t, fun i ↦ ?_, fun j ↦ ?_,
    fun ρ hρ ↦ ⟨hst_spec ρ hρ, fun s' t' hst' ↦
      unique_coeffs_of_hasFullRowRank (hU_sub hρ).2.1 hst' (hst_spec ρ hρ) (hrank_act ρ hρ)⟩⟩
  · rcases lt_trichotomy (g i (x ρ₀)) 0 with hi | hi | hi
    · exact continuousOn_const.congr fun ρ hρ ↦
        (hst_spec ρ hρ).1 i ((hU_sub hρ).2.2.2.2.2.1 i (mem_negEqSet_iff.2 hi))
    · have hiZ : i ∈ Z_E₀ := mem_zeroEqSet_iff.2 hi
      refine ((hμ₀_cont (Sum.inl ⟨i, hiZ⟩)).div continuousOn_id
          fun ρ hρ ↦ (hU_sub hρ).2.1.ne').congr fun ρ hρ ↦ ?_
      have hμi := congr_fun (hμ_eq ρ hρ) (Sum.inl ⟨i, hiZ⟩)
      dsimp only [Sum.elim_inl] at hμi
      change s ρ i = μ₀ ρ (Sum.inl ⟨i, hiZ⟩) / ρ
      exact eq_div_of_mul_eq (hU_sub hρ).2.1.ne' ((mul_comm (s ρ i) ρ).trans hμi)
    · exact continuousOn_const.congr fun ρ hρ ↦
        (hst_spec ρ hρ).2.2.1 i ((hU_sub hρ).2.2.2.2.2.2.1 i (mem_posEqSet_iff.2 hi))
  · rcases lt_trichotomy (h j (x ρ₀)) 0 with hj | hj | hj
    · exact continuousOn_const.congr fun ρ hρ ↦
        (hst_spec ρ hρ).2.2.2.1 j ((hU_sub hρ).2.2.2.2.2.2.2.1 j (mem_negIneqSet_iff.2 hj))
    · have hjZ : j ∈ Z_I₀ := mem_zeroIneqSet_iff.2 hj
      refine ((hμ₀_cont (Sum.inr ⟨j, hjZ⟩)).div continuousOn_id
          fun ρ hρ ↦ (hU_sub hρ).2.1.ne').congr fun ρ hρ ↦ ?_
      have hμj := congr_fun (hμ_eq ρ hρ) (Sum.inr ⟨j, hjZ⟩)
      dsimp only [Sum.elim_inr] at hμj
      change t ρ j = μ₀ ρ (Sum.inr ⟨j, hjZ⟩) / ρ
      exact eq_div_of_mul_eq (hU_sub hρ).2.1.ne' ((mul_comm (t ρ j) ρ).trans hμj)
    · exact continuousOn_const.congr fun ρ hρ ↦
        (hst_spec ρ hρ).2.2.2.2.2.1 j
          ((hU_sub hρ).2.2.2.2.2.2.2.2.1 j (mem_posIneqSet_iff.2 hj))

end ActiveMultipliers

end ActiveSetsAndMultipliers

end Papers.arxiv_1201_3593

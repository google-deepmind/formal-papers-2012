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

public import PaperLib.Optimization.Convex.FenchelRockafellar
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Order.LocalExtr

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Variational.InfimalConvolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Convex.AffineOn

/-!
# Exact Penalty Methods for Convex and Smooth Optimization

Formalization under standard Lean axioms of Section 2 of
Hua Zhou and Kenneth Lange, *Path Following in the Exact Penalty Method of Convex Programming*
(`arXiv:1201.3593`).

## Main declarations

- `Papers.arxiv_1201_3593.ConvProgram`, `ConvProgram.IsFeasible`, `ConvProgram.feasibleSet`,
  `ConvProgram.activeIneq`, `ConvProgram.exactPenalty`, `ConvProgram.convLagrangian`,
  `ConvProgram.IsConvexProgram`, and convexity / monotonicity / sandwich inequalities.
- `ConvProgram.hasFDerivAt_convLagrangian`, `ConvProgram.fderiv_convLagrangian`,
  `ConvProgram.hasGradientAt_convLagrangian`, `ConvProgram.gradient_convLagrangian`,
  `ConvProgram.exists_quadratic_growth_exactPenalty_of_secondOrder`,
  `ConvProgram.isStrictLocalMinOn_exactPenalty_of_secondOrder`,
  `ConvProgram.isLocalMin_exactPenalty_of_secondOrder`,
  `ConvProgram.isLocalMin_exactPenalty_of_secondOrder_matrix`,
  `ConvProgram.isLocalMinOn_of_isLocalMin_exactPenalty`: calculus rules, unconstrained
  quadratic growth, and local optimality of `exactPenalty` (no convexity).
- `ConvProgram.exists_kkt_saddle_of_slater`, `ConvProgram.isMinOn_exactPenalty_iff_of_saddle`,
  `ConvProgram.isMinOn_exactPenalty_iff_of_slater`,
  `ConvProgram.exists_threshold_exactPenalty_iff_of_slater`: non-differentiable global equivalence
  between minimizing `exactPenalty` and constrained minimization under Slater's qualification.
- `strictConvexOn_sum_mul_iff`, `ConvProgram.strictConvexOn_exactPenalty_iff_of_pos`,
  `ConvProgram.strictConvexOn_exactPenalty_of_strictConvexOn`,
  `convexOn_tendsto_cocompact_atTop_iff_ray`, `ConvProgram.isCoercive_exactPenalty_mono`,
  `ConvProgram.isCoercive_exactPenalty_of_isCoercive_obj`,
  `ConvProgram.isCoercive_exactPenalty_iff_of_bddBelow_obj`,
  `ConvProgram.isCoercive_exactPenalty_iff_of_bddBelow_ray`,
  `exists_nondegenerate_exactPenalty_witness_fin2`, and
  `exists_convexProgram_coercive_exactPenalty_not_coercive`: monotonicity, strict convexity
  invariance, coercivity equivalences, positive witness, and sharpness counterexample.

## Source correspondence

Anchored to `path-convprog.tex` (Section 2, lines 147–213):

- Eq. (1): `ConvProgram.exactPenalty`, `ConvProgram.convLagrangian`,
  `ConvProgram.convexOn_exactPenalty`.
- Eq. (2): `ConvProgram.exactPenalty_sub_convLagrangian_ge`,
  `ConvProgram.convLagrangian_le_exactPenalty`, `ConvProgram.convLagrangian_le_obj_of_isFeasible`,
  `ConvProgram.convLagrangian_eq_obj_eq_exactPenalty`.
- Proposition 2.1: `ConvProgram.exists_quadratic_growth_exactPenalty_of_secondOrder`,
  `ConvProgram.isLocalMin_exactPenalty_of_secondOrder`, `ConvProgram.exists_kkt_saddle_of_slater`,
  `ConvProgram.isMinOn_exactPenalty_iff_of_slater`,
  `ConvProgram.exists_threshold_exactPenalty_iff_of_slater`.
- Proposition 2.2 (Eq. (3)): `ConvProgram.exactPenalty_mono_rho`,
  `strictConvexOn_sum_mul_iff`, `ConvProgram.strictConvexOn_exactPenalty_iff_of_pos`,
  `ConvProgram.strictConvexOn_exactPenalty_of_strictConvexOn`,
  `convexOn_tendsto_cocompact_atTop_iff_ray`, `ConvProgram.isCoercive_exactPenalty_mono`,
  `ConvProgram.isCoercive_exactPenalty_of_isCoercive_obj`,
  `ConvProgram.isCoercive_exactPenalty_iff_of_bddBelow_obj`,
  `ConvProgram.isCoercive_exactPenalty_iff_of_bddBelow_ray`.

## Formalization notes

- In Proposition 2.2 (`arXiv:1201.3593v1`, lines 199 and 211), the claim that
  `exactPenalty P ρ` is coercive for one `ρ > 0` if and only if it is coercive for all `ρ > 0`
  holds unconditionally for increasing `ρ` (`ρ₁ ≤ ρ₂`) and holds across all `ρ₁, ρ₂ > 0` when
  `P.obj` is bounded below globally or along every ray, but fails in general for convex programs
  whose objective is unbounded below along an infeasible ray: see
  `exists_convexProgram_coercive_exactPenalty_not_coercive` for `f(x) = exp (-x) - x`, `h₁(x) = x`,
  where `E_2` is coercive while `E_{1/2}` tends to `-∞` as `x → +∞`.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_1201_3593

/-! ### 1. Program Model, Exact Penalty Objective, Lagrangian, and Threshold Sandwich -/

/-- A constrained optimization program over `E` with equality constraints `eqCon i x = 0`
(`i : ιEq`) and inequality constraints `ineqCon j x ≤ 0` (`j : ιIneq`). -/
@[ext]
structure ConvProgram (E ιEq ιIneq : Type*) where
  /-- Objective function to be minimized. -/
  obj : E → ℝ
  /-- Equality constraint functions (`eqCon i x = 0`). -/
  eqCon : ιEq → E → ℝ
  /-- Inequality constraint functions (`ineqCon j x ≤ 0`). -/
  ineqCon : ιIneq → E → ℝ

namespace ConvProgram

section Basic

variable {E ιEq ιIneq : Type*}

/-- Feasibility predicate: all equalities vanish and all inequalities are nonpositive. -/
def IsFeasible (P : ConvProgram E ιEq ιIneq) (x : E) : Prop :=
  (∀ i, P.eqCon i x = 0) ∧ (∀ j, P.ineqCon j x ≤ 0)

/-- Definitional unfolding of `ConvProgram.IsFeasible`. -/
theorem isFeasible_def (P : ConvProgram E ιEq ιIneq) (x : E) :
    P.IsFeasible x = ((∀ i, P.eqCon i x = 0) ∧ (∀ j, P.ineqCon j x ≤ 0)) := rfl

@[simp, grind =] theorem isFeasible_iff (P : ConvProgram E ιEq ιIneq) (x : E) :
    P.IsFeasible x ↔ (∀ i, P.eqCon i x = 0) ∧ (∀ j, P.ineqCon j x ≤ 0) := Iff.rfl

/-- The feasible set `{x | P.IsFeasible x}` of `P`. -/
def feasibleSet (P : ConvProgram E ιEq ιIneq) : Set E := {x | P.IsFeasible x}

/-- Definitional unfolding of `ConvProgram.feasibleSet`. -/
theorem feasibleSet_def (P : ConvProgram E ιEq ιIneq) :
    P.feasibleSet = {x | P.IsFeasible x} := rfl

@[simp, grind =] theorem mem_feasibleSet_iff (P : ConvProgram E ιEq ιIneq) {x : E} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := Iff.rfl

/-- Compatibility between `ConvProgram.feasibleSet` and `TauCeti.ineqFeasibleSet`. -/
theorem feasibleSet_eq_ineqFeasibleSet (P : ConvProgram E ιEq ιIneq) :
    P.feasibleSet = TauCeti.ineqFeasibleSet {x : E | ∀ i, P.eqCon i x = 0} P.ineqCon := by
  ext x; simp [TauCeti.mem_ineqFeasibleSet_iff]

/-- The set of active inequality indices `{j | P.ineqCon j x = 0}` at `x`. -/
def activeIneq (P : ConvProgram E ιEq ιIneq) (x : E) : Set ιIneq := {j | P.ineqCon j x = 0}

/-- Definitional unfolding of `ConvProgram.activeIneq`. -/
theorem activeIneq_def (P : ConvProgram E ιEq ιIneq) (x : E) :
    P.activeIneq x = {j | P.ineqCon j x = 0} := rfl

@[simp, grind =] theorem mem_activeIneq_iff (P : ConvProgram E ιEq ιIneq) {x : E} {j : ιIneq} :
    j ∈ P.activeIneq x ↔ P.ineqCon j x = 0 := Iff.rfl

/-- At a feasible point `x`, every inactive inequality constraint is strictly negative. -/
theorem IsFeasible.ineqCon_lt_zero_of_not_mem_activeIneq {P : ConvProgram E ιEq ιIneq} {x : E}
    (hx : P.IsFeasible x) {j : ιIneq} (hj : j ∉ P.activeIneq x) : P.ineqCon j x < 0 :=
  lt_of_le_of_ne (hx.2 j) hj

end Basic

section PenaltyAndLagrangian

variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- The exact $\ell_1$ penalty surrogate objective
`E_ρ(x) = f(x) + ρ ∑ |g_i(x)| + ρ ∑ max 0 (h_j(x))`. -/
def exactPenalty (P : ConvProgram E ιEq ιIneq) (ρ : ℝ) (x : E) : ℝ :=
  P.obj x + ρ * (∑ i, |P.eqCon i x|) + ρ * (∑ j, max 0 (P.ineqCon j x))

/-- Definitional unfolding of `ConvProgram.exactPenalty`. -/
theorem exactPenalty_def (P : ConvProgram E ιEq ιIneq) :
    P.exactPenalty = fun ρ x ↦
      P.obj x + ρ * (∑ i, |P.eqCon i x|) + ρ * (∑ j, max 0 (P.ineqCon j x)) := rfl

@[simp, grind =] theorem exactPenalty_apply (P : ConvProgram E ιEq ιIneq) (ρ : ℝ) (x : E) :
    P.exactPenalty ρ x =
      P.obj x + ρ * (∑ i, |P.eqCon i x|) + ρ * (∑ j, max 0 (P.ineqCon j x)) := rfl

@[grind =] theorem exactPenalty_zero (P : ConvProgram E ιEq ιIneq) (x : E) :
    P.exactPenalty 0 x = P.obj x := by simp [exactPenalty_apply]

/-- At any feasible point, `exactPenalty P ρ` coincides with `P.obj` for every `ρ`. -/
theorem exactPenalty_eq_obj_of_isFeasible (P : ConvProgram E ιEq ιIneq) (ρ : ℝ) {x : E}
    (hx : P.IsFeasible x) : P.exactPenalty ρ x = P.obj x := by
  have h1 : ∑ i, |P.eqCon i x| = 0 := Finset.sum_eq_zero fun i _ ↦ by simp [hx.1 i]
  have h2 : ∑ j, max 0 (P.ineqCon j x) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ max_eq_left (hx.2 j)
  simp [exactPenalty_apply, h1, h2]

/-- For `0 ≤ ρ`, `P.obj x ≤ P.exactPenalty ρ x` everywhere. -/
theorem obj_le_exactPenalty (P : ConvProgram E ιEq ιIneq) {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) :
    P.obj x ≤ P.exactPenalty ρ x := by
  have h1 : 0 ≤ ∑ i, |P.eqCon i x| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have h2 : 0 ≤ ∑ j, max 0 (P.ineqCon j x) := Finset.sum_nonneg fun j _ ↦ le_max_left _ _
  rw [exactPenalty_apply]
  nlinarith

/-- Monotonicity of `exactPenalty P ρ x` with respect to `ρ` (for all real `ρ₁ ≤ ρ₂`). -/
theorem exactPenalty_mono_rho (P : ConvProgram E ιEq ιIneq) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (x : E) :
    P.exactPenalty ρ₁ x ≤ P.exactPenalty ρ₂ x := by
  have h1 : 0 ≤ ∑ i, |P.eqCon i x| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have h2 : 0 ≤ ∑ j, max 0 (P.ineqCon j x) := Finset.sum_nonneg fun j _ ↦ le_max_left _ _
  simp only [exactPenalty_apply]
  nlinarith

/-- The Lagrangian `L(x, λ, μ) = f(x) + ∑ λ_i g_i(x) + ∑ μ_j h_j(x)`. -/
def convLagrangian (P : ConvProgram E ιEq ιIneq) (x : E) (lam : ιEq → ℝ) (mu : ιIneq → ℝ) : ℝ :=
  P.obj x + (∑ i, lam i * P.eqCon i x) + (∑ j, mu j * P.ineqCon j x)

/-- Definitional unfolding of `ConvProgram.convLagrangian`. -/
theorem convLagrangian_def (P : ConvProgram E ιEq ιIneq) :
    P.convLagrangian = fun x lam mu ↦
      P.obj x + (∑ i, lam i * P.eqCon i x) + (∑ j, mu j * P.ineqCon j x) := rfl

@[simp, grind =] theorem convLagrangian_apply (P : ConvProgram E ιEq ιIneq) (x : E)
    (lam : ιEq → ℝ) (mu : ιIneq → ℝ) :
    P.convLagrangian x lam mu =
      P.obj x + (∑ i, lam i * P.eqCon i x) + (∑ j, mu j * P.ineqCon j x) := rfl

/-- Bridge expressing `ConvProgram.convLagrangian` via `TauCeti.ineqLagrangian`. -/
theorem convLagrangian_eq_ineqLagrangian (P : ConvProgram E ιEq ιIneq) (x : E)
    (lam : ιEq → ℝ) (mu : ιIneq → ℝ) :
    P.convLagrangian x lam mu =
      TauCeti.ineqLagrangian P.obj P.ineqCon x mu + ∑ i, lam i * P.eqCon i x := by
  simp only [convLagrangian_apply, TauCeti.ineqLagrangian_def]; ring

end PenaltyAndLagrangian

section Convexity

variable {E ιEq ιIneq : Type*}

/-- Convex program predicate: convex objective, affine equality constraints (`ConvexOn` and
`ConcaveOn`), and convex inequality constraints on `Set.univ`. -/
def IsConvexProgram [AddCommMonoid E] [SMul ℝ E] (P : ConvProgram E ιEq ιIneq) : Prop :=
  ConvexOn ℝ Set.univ P.obj ∧
  (∀ i, ConvexOn ℝ Set.univ (P.eqCon i) ∧ ConcaveOn ℝ Set.univ (P.eqCon i)) ∧
  (∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))

/-- Definitional unfolding of `ConvProgram.IsConvexProgram`. -/
theorem isConvexProgram_def [AddCommMonoid E] [SMul ℝ E] (P : ConvProgram E ιEq ιIneq) :
    P.IsConvexProgram = (ConvexOn ℝ Set.univ P.obj ∧
      (∀ i, ConvexOn ℝ Set.univ (P.eqCon i) ∧ ConcaveOn ℝ Set.univ (P.eqCon i)) ∧
      (∀ j, ConvexOn ℝ Set.univ (P.ineqCon j))) := rfl

@[simp, grind =] theorem isConvexProgram_iff [AddCommMonoid E] [SMul ℝ E]
    (P : ConvProgram E ιEq ιIneq) :
    P.IsConvexProgram ↔ ConvexOn ℝ Set.univ P.obj ∧
      (∀ i, ConvexOn ℝ Set.univ (P.eqCon i) ∧ ConcaveOn ℝ Set.univ (P.eqCon i)) ∧
      (∀ j, ConvexOn ℝ Set.univ (P.ineqCon j)) := Iff.rfl

private lemma exists_affineMap_of_convexOn_and_concaveOn [AddCommGroup E] [Module ℝ E]
    {g : E → ℝ} (hconv : ConvexOn ℝ Set.univ g) (hconc : ConcaveOn ℝ Set.univ g) :
    ∃ φ : E →ᵃ[ℝ] ℝ, ∀ x, g x = φ x := by
  have haff := (Convex.convexOn_and_concaveOn_iff (s := (Set.univ : Set E)) convex_univ).1
    ⟨hconv, hconc⟩
  let L0 : E → ℝ := fun x ↦ g x - g 0
  have hunit : ∀ (x : E) {t : ℝ}, 0 ≤ t → t ≤ 1 → L0 (t • x) = t * L0 x := fun x t ht0 ht1 ↦ by
    have hg := haff x (mem_univ x) 0 (mem_univ 0) t (1 - t) ht0 (sub_nonneg.2 ht1) (by ring)
    rw [smul_zero, add_zero] at hg
    simp only [L0, smul_eq_mul] at hg ⊢
    linarith
  have hpos : ∀ (x : E) {t : ℝ}, 0 < t → L0 (t • x) = t * L0 x := fun x t ht ↦ by
    by_cases ht1 : t ≤ 1
    · exact hunit x ht.le ht1
    · have ht1' : 1 < t := lt_of_not_ge ht1
      have hinv : L0 (t⁻¹ • (t • x)) = t⁻¹ * L0 (t • x) :=
        hunit (t • x) (inv_nonneg.2 ht.le) (inv_le_one_of_one_le₀ ht1'.le)
      rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at hinv
      have hmul := congr_arg (t * ·) hinv
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul] at hmul
      exact hmul.symm
  have hsmul : ∀ (t : ℝ) (x : E), L0 (t • x) = t * L0 x := fun t x ↦ by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · let a : ℝ := (1 - t)⁻¹
      let b : ℝ := (-t) * (1 - t)⁻¹
      have hden : 0 < 1 - t := by linarith
      have ha0 : 0 ≤ a := inv_nonneg.2 hden.le
      have hb0 : 0 ≤ b := mul_nonneg (by linarith) ha0
      have hab : a + b = 1 := by simp only [a, b]; field_simp [hden.ne']; ring
      have hpt : a • (t • x) + b • x = 0 := by
        rw [smul_smul, ← add_smul, show a * t + b = 0 by
          simp only [a, b]; field_simp [hden.ne']; ring, zero_smul]
      have hg := haff (t • x) (mem_univ _) x (mem_univ _) a b ha0 hb0 hab
      rw [hpt] at hg
      simp only [smul_eq_mul] at hg
      have h0 : 0 = a * L0 (t • x) + b * L0 x := by
        dsimp only [L0]; linarith [show g 0 = a * g 0 + b * g 0 by rw [← add_mul, hab, one_mul]]
      have hmul := congr_arg ((1 - t) * ·) h0
      simp only [mul_zero, mul_add, a, b] at hmul
      have h1 : (1 - t) * ((1 - t)⁻¹ * L0 (t • x)) = L0 (t • x) := by field_simp [hden.ne']
      have h2 : (1 - t) * ((-t * (1 - t)⁻¹) * L0 x) = -t * L0 x := by field_simp [hden.ne']
      rw [h1, h2] at hmul; linarith
    · simp [L0]
    · exact hpos x ht
  have hadd : ∀ x y : E, L0 (x + y) = L0 x + L0 y := fun x y ↦ by
    have hg := haff x (mem_univ x) y (mem_univ y) (1 / 2) (1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
    have hhalf : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y) := by
      rw [smul_add]
    rw [hhalf] at hg
    have hl := hsmul (1 / 2) (x + y)
    simp only [L0, smul_eq_mul] at hg hl ⊢
    linarith
  let L : E →ₗ[ℝ] ℝ := { toFun := L0, map_add' := hadd, map_smul' := hsmul }
  refine ⟨{ toFun := g, linear := L, map_vadd' := fun p v ↦ ?_ }, fun _ ↦ rfl⟩
  simp only [vadd_eq_add, L, LinearMap.coe_mk, AddHom.coe_mk, L0]
  have hdiff : L0 (v + p) = L0 v + L0 p := hadd v p
  dsimp only [L0] at hdiff; linarith

/-- Constructing `IsConvexProgram` from `AffineMap` equality constraints. -/
theorem isConvexProgram_of_affineMap [AddCommGroup E] [Module ℝ E]
    (P : ConvProgram E ιEq ιIneq) (hf : ConvexOn ℝ Set.univ P.obj)
    (hEq : ∀ i, ∃ φ : E →ᵃ[ℝ] ℝ, ∀ x, P.eqCon i x = φ x)
    (hIneq : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j)) : P.IsConvexProgram := by
  refine ⟨hf, fun i ↦ ?_, hIneq⟩
  obtain ⟨φ, hφ⟩ := hEq i
  have haff : ∀ x ∈ (Set.univ : Set E), ∀ y ∈ (Set.univ : Set E), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 → P.eqCon i (a • x + b • y) = a • P.eqCon i x + b • P.eqCon i y :=
    fun x _ y _ a b _ _ hab ↦ by
      simp only [hφ, smul_eq_mul]
      have hcomb := φ.apply_lineMap x y b
      simp only [AffineMap.lineMap_apply_module, smul_eq_mul] at hcomb
      rw [show 1 - b = a by linarith] at hcomb
      exact hcomb
  exact (Convex.convexOn_and_concaveOn_iff convex_univ).2 haff

/-- Extracting `AffineMap` representations from `IsConvexProgram` equality constraints. -/
theorem IsConvexProgram.exists_affineMap [AddCommGroup E] [Module ℝ E]
    {P : ConvProgram E ιEq ιIneq} (hP : P.IsConvexProgram) (i : ιEq) :
    ∃ φ : E →ᵃ[ℝ] ℝ, ∀ x, P.eqCon i x = φ x :=
  exists_affineMap_of_convexOn_and_concaveOn (hP.2.1 i).1 (hP.2.1 i).2

/-- The equality zero set `{x | ∀ i, P.eqCon i x = 0}` of a convex program is convex. -/
theorem IsConvexProgram.convex_eqCon_zeroSet [AddCommMonoid E] [Module ℝ E]
    {P : ConvProgram E ιEq ιIneq} (hP : P.IsConvexProgram) :
    Convex ℝ {x : E | ∀ i, P.eqCon i x = 0} := by
  intro x hx y hy a b ha hb hab i
  have haff := (Convex.convexOn_and_concaveOn_iff convex_univ).1 (hP.2.1 i) x (mem_univ _)
    y (mem_univ _) a b ha hb hab
  rw [hx i, hy i, smul_zero, smul_zero, add_zero] at haff
  exact haff

/-- The feasible set of a convex program is convex. -/
theorem IsConvexProgram.convex_feasibleSet [AddCommMonoid E] [Module ℝ E]
    {P : ConvProgram E ιEq ιIneq} (hP : P.IsConvexProgram) : Convex ℝ P.feasibleSet := by
  rw [P.feasibleSet_eq_ineqFeasibleSet]
  exact TauCeti.convex_ineqFeasibleSet hP.convex_eqCon_zeroSet
    fun j ↦ (hP.2.2 j).subset (subset_univ _) hP.convex_eqCon_zeroSet

private lemma convexOn_add_univ [AddCommMonoid E] [Module ℝ E] {f g : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hg : ConvexOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x ↦ f x + g x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 (mem_univ x) (mem_univ y) ha hb hab
  have h2 := hg.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢; linarith

private lemma convexOn_const_mul_univ [AddCommMonoid E] [Module ℝ E] {c : ℝ} (hc : 0 ≤ c)
    {g : E → ℝ} (hg : ConvexOn ℝ Set.univ g) : ConvexOn ℝ Set.univ (fun x ↦ c * g x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := mul_le_mul_of_nonneg_left (hg.2 (mem_univ x) (mem_univ y) ha hb hab) hc
  simp only [smul_eq_mul] at h ⊢; linarith

private lemma convexOn_sum_univ [AddCommMonoid E] [Module ℝ E] {κ : Type*} [Fintype κ]
    {g : κ → E → ℝ} (hg : ∀ k, ConvexOn ℝ Set.univ (g k)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ k, g k x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ by
    simpa only [smul_eq_mul] using (hg k).2 (mem_univ x) (mem_univ y) ha hb hab

private lemma convexOn_abs_univ [AddCommMonoid E] [Module ℝ E] {g : E → ℝ}
    (h1 : ConvexOn ℝ Set.univ g) (h2 : ConcaveOn ℝ Set.univ g) :
    ConvexOn ℝ Set.univ (fun x ↦ |g x|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : g (a • x + b • y) = a * g x + b * g y :=
    (Convex.convexOn_and_concaveOn_iff convex_univ).1 ⟨h1, h2⟩ x (mem_univ x) y (mem_univ y)
      a b ha hb hab
  simp only [smul_eq_mul, hlin]
  calc |a * g x + b * g y| ≤ |a * g x| + |b * g y| := abs_add_le _ _
    _ = a * |g x| + b * |g y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma convexOn_max_zero_univ [AddCommMonoid E] [Module ℝ E] {g : E → ℝ}
    (hg : ConvexOn ℝ Set.univ g) : ConvexOn ℝ Set.univ (fun x ↦ max 0 (g x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h1 := hg.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h1 ⊢
  refine max_le (add_nonneg (mul_nonneg ha (le_max_left _ _)) (mul_nonneg hb (le_max_left _ _))) ?_
  exact h1.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

/-- Convexity of `P.exactPenalty ρ` for a convex program and `0 ≤ ρ`. -/
theorem convexOn_exactPenalty [AddCommMonoid E] [Module ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {P : ConvProgram E ιEq ιIneq} (hP : P.IsConvexProgram) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (P.exactPenalty ρ) := by
  have h1 := convexOn_const_mul_univ hρ (convexOn_sum_univ fun i ↦
    convexOn_abs_univ (hP.2.1 i).1 (hP.2.1 i).2)
  have h2 := convexOn_const_mul_univ hρ (convexOn_sum_univ fun j ↦
    convexOn_max_zero_univ (hP.2.2 j))
  simpa only [exactPenalty_def] using convexOn_add_univ (convexOn_add_univ hP.1 h1) h2

/-- Convexity of `x ↦ P.convLagrangian x lam mu` for a convex program when `0 ≤ mu`. -/
theorem convexOn_convLagrangian [AddCommMonoid E] [Module ℝ E] [Fintype ιEq] [Fintype ιIneq]
    {P : ConvProgram E ιEq ιIneq} (hP : P.IsConvexProgram) (lam : ιEq → ℝ) {mu : ιIneq → ℝ}
    (hmu : ∀ j, 0 ≤ mu j) : ConvexOn ℝ Set.univ (fun x ↦ P.convLagrangian x lam mu) := by
  have heq : ∀ i, ConvexOn ℝ Set.univ (fun x ↦ lam i * P.eqCon i x) := fun i ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hlin := (Convex.convexOn_and_concaveOn_iff convex_univ).1 (hP.2.1 i) x (mem_univ x)
      y (mem_univ y) a b ha hb hab
    simp only [smul_eq_mul] at hlin ⊢; rw [hlin]; exact le_of_eq (by ring)
  have hineq : ∀ j, ConvexOn ℝ Set.univ (fun x ↦ mu j * P.ineqCon j x) := fun j ↦
    convexOn_const_mul_univ (hmu j) (hP.2.2 j)
  simpa only [convLagrangian_def] using
    convexOn_add_univ (convexOn_add_univ hP.1 (convexOn_sum_univ heq)) (convexOn_sum_univ hineq)

end Convexity

section ThresholdSandwich

variable {E ιEq ιIneq : Type*} [Fintype ιEq] [Fintype ιIneq]

/-- Exact algebraic lower bound on the penalty–Lagrangian gap `E_ρ(x) - L(x, λ, μ)`. -/
theorem exactPenalty_sub_convLagrangian_ge (P : ConvProgram E ιEq ιIneq) (ρ : ℝ)
    (lam : ιEq → ℝ) (mu : ιIneq → ℝ) (x : E) :
    (∑ i, (ρ - |lam i|) * |P.eqCon i x|) +
      (∑ j, (ρ - mu j) * max 0 (P.ineqCon j x)) +
      (∑ j, mu j * max 0 (-P.ineqCon j x)) ≤
      P.exactPenalty ρ x - P.convLagrangian x lam mu := by
  have hEq : ∑ i, (ρ - |lam i|) * |P.eqCon i x| ≤
      ρ * (∑ i, |P.eqCon i x|) - ∑ i, lam i * P.eqCon i x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h := (le_abs_self (lam i * P.eqCon i x)).trans (abs_mul (lam i) (P.eqCon i x)).le
    linarith
  have hIneq : (∑ j, (ρ - mu j) * max 0 (P.ineqCon j x)) +
      (∑ j, mu j * max 0 (-P.ineqCon j x)) =
      ρ * (∑ j, max 0 (P.ineqCon j x)) - ∑ j, mu j * P.ineqCon j x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases le_total (P.ineqCon j x) 0 with hj | hj
    · rw [max_eq_left hj, max_eq_right (neg_nonneg.2 hj)]; ring
    · rw [max_eq_right hj, max_eq_left (neg_nonpos.2 hj)]; ring
  simp only [exactPenalty_apply, convLagrangian_apply]
  linarith

/-- Whenever `|lam i| ≤ ρ` and `0 ≤ mu j ≤ ρ`, the Lagrangian lies below `exactPenalty P ρ`. -/
theorem convLagrangian_le_exactPenalty (P : ConvProgram E ιEq ιIneq) {ρ : ℝ}
    {lam : ιEq → ℝ} {mu : ιIneq → ℝ} (hρEq : ∀ i, |lam i| ≤ ρ)
    (hmu : ∀ j, 0 ≤ mu j) (hρIneq : ∀ j, mu j ≤ ρ) (x : E) :
    P.convLagrangian x lam mu ≤ P.exactPenalty ρ x := by
  have hgap := P.exactPenalty_sub_convLagrangian_ge ρ lam mu x
  have h1 : 0 ≤ ∑ i, (ρ - |lam i|) * |P.eqCon i x| :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.2 (hρEq i)) (abs_nonneg _)
  have h2 : 0 ≤ ∑ j, (ρ - mu j) * max 0 (P.ineqCon j x) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.2 (hρIneq j)) (le_max_left _ _)
  have h3 : 0 ≤ ∑ j, mu j * max 0 (-P.ineqCon j x) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmu j) (le_max_left _ _)
  linarith

/-- For any feasible point `z` and `0 ≤ mu`, `L(z, lam, mu) ≤ f(z) = E_ρ(z)`. -/
theorem convLagrangian_le_obj_of_isFeasible (P : ConvProgram E ιEq ιIneq) (ρ : ℝ)
    {lam : ιEq → ℝ} {mu : ιIneq → ℝ} (hmu : ∀ j, 0 ≤ mu j) {z : E} (hz : P.IsFeasible z) :
    P.convLagrangian z lam mu ≤ P.obj z ∧ P.obj z = P.exactPenalty ρ z := by
  have h1 : ∑ i, lam i * P.eqCon i z = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hz.1 i, mul_zero]
  have h2 : ∑ j, mu j * P.ineqCon j z ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hmu j) (hz.2 j)
  refine ⟨?_, (P.exactPenalty_eq_obj_of_isFeasible ρ hz).symm⟩
  rw [convLagrangian_apply, h1, add_zero]
  linarith

/-- At a feasible point `y` satisfying complementary slackness `mu j * h_j(y) = 0`,
`L(y, lam, mu) = f(y) = E_ρ(y)`. -/
theorem convLagrangian_eq_obj_eq_exactPenalty (P : ConvProgram E ιEq ιIneq) (ρ : ℝ)
    {lam : ιEq → ℝ} {mu : ιIneq → ℝ} {y : E} (hy : P.IsFeasible y)
    (hcompl : ∀ j, mu j * P.ineqCon j y = 0) :
    P.convLagrangian y lam mu = P.obj y ∧ P.obj y = P.exactPenalty ρ y := by
  have h1 : ∑ i, lam i * P.eqCon i y = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hy.1 i, mul_zero]
  have h2 : ∑ j, mu j * P.ineqCon j y = 0 := Finset.sum_eq_zero fun j _ ↦ hcompl j
  exact ⟨by rw [convLagrangian_apply, h1, h2, add_zero, add_zero],
    (P.exactPenalty_eq_obj_of_isFeasible ρ hy).symm⟩

/-- Under strict threshold bounds `|lam i| < ρ` and `0 ≤ mu j < ρ`, `E_ρ(x) ≤ L(x, lam, mu)`
forces feasibility of `x` and complementary slackness. -/
theorem isFeasible_of_exactPenalty_le_convLagrangian (P : ConvProgram E ιEq ιIneq) {ρ : ℝ}
    {lam : ιEq → ℝ} {mu : ιIneq → ℝ} (hρEq : ∀ i, |lam i| < ρ)
    (hmu : ∀ j, 0 ≤ mu j) (hρIneq : ∀ j, mu j < ρ) {x : E}
    (hle : P.exactPenalty ρ x ≤ P.convLagrangian x lam mu) :
    P.IsFeasible x ∧ ∀ j, mu j * P.ineqCon j x = 0 := by
  have hgap := P.exactPenalty_sub_convLagrangian_ge ρ lam mu x
  have ht1 : ∀ i ∈ (Finset.univ : Finset ιEq), 0 ≤ (ρ - |lam i|) * |P.eqCon i x| := fun i _ ↦
    mul_nonneg (sub_nonneg.2 (hρEq i).le) (abs_nonneg _)
  have ht2 : ∀ j ∈ (Finset.univ : Finset ιIneq), 0 ≤ (ρ - mu j) * max 0 (P.ineqCon j x) :=
    fun j _ ↦ mul_nonneg (sub_nonneg.2 (hρIneq j).le) (le_max_left _ _)
  have ht3 : ∀ j ∈ (Finset.univ : Finset ιIneq), 0 ≤ mu j * max 0 (-P.ineqCon j x) :=
    fun j _ ↦ mul_nonneg (hmu j) (le_max_left _ _)
  have hs1 : ∑ i, (ρ - |lam i|) * |P.eqCon i x| = 0 :=
    le_antisymm (by linarith [Finset.sum_nonneg ht2, Finset.sum_nonneg ht3])
      (Finset.sum_nonneg ht1)
  have hs2 : ∑ j, (ρ - mu j) * max 0 (P.ineqCon j x) = 0 :=
    le_antisymm (by linarith [Finset.sum_nonneg ht1, Finset.sum_nonneg ht3])
      (Finset.sum_nonneg ht2)
  have hs3 : ∑ j, mu j * max 0 (-P.ineqCon j x) = 0 :=
    le_antisymm (by linarith [Finset.sum_nonneg ht1, Finset.sum_nonneg ht2])
      (Finset.sum_nonneg ht3)
  have heq : ∀ i, P.eqCon i x = 0 := fun i ↦ by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg ht1).1 hs1 i (Finset.mem_univ i)
    exact abs_eq_zero.1 ((mul_eq_zero.1 hi).resolve_left (sub_pos.2 (hρEq i)).ne')
  have hineq : ∀ j, P.ineqCon j x ≤ 0 := fun j ↦ by
    have hj := (Finset.sum_eq_zero_iff_of_nonneg ht2).1 hs2 j (Finset.mem_univ j)
    exact max_eq_left_iff.1 ((mul_eq_zero.1 hj).resolve_left (sub_pos.2 (hρIneq j)).ne')
  refine ⟨⟨heq, hineq⟩, fun j ↦ ?_⟩
  have hj := (Finset.sum_eq_zero_iff_of_nonneg ht3).1 hs3 j (Finset.mem_univ j)
  rw [max_eq_right (neg_nonneg.2 (hineq j)), mul_neg, neg_eq_zero] at hj
  exact hj

end ThresholdSandwich

/-! ### 2. Smooth Calculus and Second-Order Local Optimality of `exactPenalty` -/

section SmoothCalculus

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Fréchet derivative rule for `ConvProgram.convLagrangian` with respect to `x`. -/
theorem hasFDerivAt_convLagrangian (P : ConvProgram E ιEq ιIneq) {x : E} {lam : ιEq → ℝ}
    {mu : ιIneq → ℝ} {f' : StrongDual ℝ E} {g' : ιEq → StrongDual ℝ E}
    {h' : ιIneq → StrongDual ℝ E} (hf : HasFDerivAt P.obj f' x)
    (hEq : ∀ i, HasFDerivAt (P.eqCon i) (g' i) x)
    (hIneq : ∀ j, HasFDerivAt (P.ineqCon j) (h' j) x) :
    HasFDerivAt (fun z ↦ P.convLagrangian z lam mu)
      (f' + (∑ i, lam i • g' i) + (∑ j, mu j • h' j)) x :=
  (hf.fun_add (HasFDerivAt.fun_sum fun i _ ↦ (hEq i).const_mul (lam i))).fun_add
    (HasFDerivAt.fun_sum fun j _ ↦ (hIneq j).const_mul (mu j))

/-- Formula for `fderiv ℝ (fun z ↦ P.convLagrangian z lam mu) x`. -/
theorem fderiv_convLagrangian (P : ConvProgram E ιEq ιIneq) {x : E} (lam : ιEq → ℝ)
    (mu : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    fderiv ℝ (fun z ↦ P.convLagrangian z lam mu) x =
      fderiv ℝ P.obj x + (∑ i, lam i • fderiv ℝ (P.eqCon i) x) +
        (∑ j, mu j • fderiv ℝ (P.ineqCon j) x) :=
  (P.hasFDerivAt_convLagrangian hf.hasFDerivAt (fun i ↦ (hEq i).hasFDerivAt)
    (fun j ↦ (hIneq j).hasFDerivAt)).fderiv

/-- `C^n` regularity of `z ↦ P.convLagrangian z lam mu` at `x`. -/
theorem contDiffAt_convLagrangian {n : WithTop ℕ∞} (P : ConvProgram E ιEq ιIneq) {x : E}
    (lam : ιEq → ℝ) (mu : ιIneq → ℝ) (hf : ContDiffAt ℝ n P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ n (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ n (P.ineqCon j) x) :
    ContDiffAt ℝ n (fun z ↦ P.convLagrangian z lam mu) x :=
  (hf.add (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hEq i))).add
    (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul (hIneq j))

private lemma hasFDerivAt_fderiv_of_contDiffAt {g : E → ℝ} {x : E} (hg : ContDiffAt ℝ 2 g x) :
    HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x :=
  ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt

/-- Second Fréchet derivative decomposition for `ConvProgram.convLagrangian` under `C^2`. -/
theorem fderiv_fderiv_convLagrangian_eq_add (P : ConvProgram E ιEq ιIneq) {x : E}
    (lam : ιEq → ℝ) (mu : ιIneq → ℝ) (hf : ContDiffAt ℝ 2 P.obj x)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) x) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) x) :
    fderiv ℝ (fderiv ℝ (fun z ↦ P.convLagrangian z lam mu)) x =
      fderiv ℝ (fderiv ℝ P.obj) x +
        (∑ i, lam i • fderiv ℝ (fderiv ℝ (P.eqCon i)) x) +
        (∑ j, mu j • fderiv ℝ (fderiv ℝ (P.ineqCon j)) x) := by
  have heq : fderiv ℝ (fun z ↦ P.convLagrangian z lam mu) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ P.obj y + (∑ i, lam i • fderiv ℝ (P.eqCon i) y) +
        (∑ j, mu j • fderiv ℝ (P.ineqCon j) y) := by
    filter_upwards [(hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun i ↦
        ((hEq i).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun j ↦
        ((hIneq j).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with y hyf hyeq hyineq using P.fderiv_convLagrangian lam mu hyf hyeq hyineq
  rw [heq.fderiv_eq]
  exact (((hasFDerivAt_fderiv_of_contDiffAt hf).fun_add (HasFDerivAt.fun_sum fun i _ ↦
    (hasFDerivAt_fderiv_of_contDiffAt (hEq i)).const_smul (lam i))).fun_add
    (HasFDerivAt.fun_sum fun j _ ↦
      (hasFDerivAt_fderiv_of_contDiffAt (hIneq j)).const_smul (mu j))).fderiv

end SmoothCalculus

section SmoothGradient

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Fintype ιEq] [Fintype ιIneq]

/-- Gradient rule for `ConvProgram.convLagrangian` with respect to `x`. -/
theorem hasGradientAt_convLagrangian (P : ConvProgram E ιEq ιIneq) {x : E} {lam : ιEq → ℝ}
    {mu : ιIneq → ℝ} {gf : E} {gg : ιEq → E} {gh : ιIneq → E}
    (hf : HasGradientAt P.obj gf x) (hEq : ∀ i, HasGradientAt (P.eqCon i) (gg i) x)
    (hIneq : ∀ j, HasGradientAt (P.ineqCon j) (gh j) x) :
    HasGradientAt (fun z ↦ P.convLagrangian z lam mu)
      (gf + (∑ i, lam i • gg i) + (∑ j, mu j • gh j)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_sum, map_sum]
  simp only [map_smul]
  exact P.hasFDerivAt_convLagrangian hf.hasFDerivAt (fun i ↦ (hEq i).hasFDerivAt)
    (fun j ↦ (hIneq j).hasFDerivAt)

/-- Formula for `∇ (fun z ↦ P.convLagrangian z lam mu) x`. -/
theorem gradient_convLagrangian (P : ConvProgram E ιEq ιIneq) {x : E} (lam : ιEq → ℝ)
    (mu : ιIneq → ℝ) (hf : DifferentiableAt ℝ P.obj x)
    (hEq : ∀ i, DifferentiableAt ℝ (P.eqCon i) x)
    (hIneq : ∀ j, DifferentiableAt ℝ (P.ineqCon j) x) :
    ∇ (fun z ↦ P.convLagrangian z lam mu) x =
      ∇ P.obj x + (∑ i, lam i • ∇ (P.eqCon i) x) + (∑ j, mu j • ∇ (P.ineqCon j) x) :=
  (P.hasGradientAt_convLagrangian hf.hasGradientAt (fun i ↦ (hEq i).hasGradientAt)
    (fun j ↦ (hIneq j).hasGradientAt)).gradient

end SmoothGradient

section SecondOrderLocalMin

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma second_order_taylor_bound {h : E → ℝ} {x : E}
    (hdiff : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ h z) (hdiff2 : DifferentiableAt ℝ (fderiv ℝ h) x)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 x, |h y - h x - fderiv ℝ h x (y - x) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ h) x (y - x) (y - x)| ≤ ε * ‖y - x‖ ^ 2 := by
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 hdiff2.hasFDerivAt.isLittleO hε)
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
  let v := y - x; let H := fderiv ℝ (fderiv ℝ h) x
  have hvn : ‖v‖ < min r₁ r₂ := by rwa [dist_eq_norm] at hy
  let φ : ℝ → ℝ := fun t ↦ h (x + t • v) - h x - t * fderiv ℝ h x v - (t ^ 2 / 2) * H v v
  let φ' : ℝ → ℝ := fun t ↦ (fderiv ℝ h (x + t • v) - fderiv ℝ h x - H (t • v)) v
  have hdt : ∀ {t r : ℝ}, 0 ≤ t → t ≤ 1 → min r₁ r₂ ≤ r → dist (x + t • v) x < r := by
    intro t r h0 h1 hr
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg v) h1).trans_lt (hvn.trans_le hr)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
    have hlin : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ h x v) (fderiv ℝ h x v) t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const (fderiv ℝ h x v)
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
      convert ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).div_const 2 using 1
      · ext s; ring
      · ring
    exact ((((hb₁ (hdt ht.1 ht.2 (min_le_left _ _))).hasFDerivAt.comp_hasDerivAt t hline).sub_const
      (h x)).fun_sub hlin).fun_sub (hsq.mul_const (H v v)) |>.congr_deriv (by simp [φ', map_smul])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hφ1 : φ 1 - φ 0 = h y - h x - fderiv ℝ h x v - (1 / 2 : ℝ) * H v v := by simp [φ, v]
  rw [sub_zero, div_one, hφ1] at hslope
  have hbd : ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ ≤ ε * ‖c • v‖ := by
    simpa only [add_sub_cancel_left] using hb₂ (hdt hc.1.le hc.2.le (min_le_right _ _))
  have hcv : ‖c • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1.le]
    exact mul_le_of_le_one_left (norm_nonneg v) hc.2.le
  rw [← hslope, ← Real.norm_eq_abs]
  calc ‖φ' c‖
      ≤ ‖fderiv ℝ h (x + c • v) - fderiv ℝ h x - H (c • v)‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (ε * ‖c • v‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg v)
    _ ≤ (ε * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcv hε.le) (norm_nonneg v)
    _ = ε * ‖v‖ ^ 2 := by ring

private lemma tendsto_slope_along_seq {g : E → ℝ} {x u : E} {y : ℕ → E}
    (hg : DifferentiableAt ℝ g x) (hy : Tendsto y atTop (𝓝 x)) (hne : ∀ k, y k ≠ x)
    (hu : Tendsto (fun k ↦ ‖y k - x‖⁻¹ • (y k - x)) atTop (𝓝 u)) :
    Tendsto (fun k ↦ (g (y k) - g x) / ‖y k - x‖) atTop (𝓝 (fderiv ℝ g x u)) := by
  have h1 : Tendsto (fun k ↦ (g (y k) - g x - fderiv ℝ g x (y k - x)) / ‖y k - x‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hy.eventually (Asymptotics.isLittleO_iff.1 hg.hasFDerivAt.isLittleO (half_pos hε)))
    refine ⟨N, fun k hk ↦ ?_⟩
    have ht : 0 < ‖y k - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne k))
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos ht, div_lt_iff₀ ht]
    have := hN k hk; rw [Real.norm_eq_abs] at this
    linarith [mul_lt_mul_of_pos_right (half_lt_self hε) ht]
  simpa only [zero_add] using (h1.add (((fderiv ℝ g x).continuous.tendsto u).comp hu)).congr
    fun k ↦ by
      have ht : ‖y k - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 (hne k))
      dsimp only [Function.comp_apply]; rw [map_smul, smul_eq_mul]; field_simp [ht]; ring

/-- **Second-order quadratic growth of `exactPenalty` (no convexity assumed)**: at a feasible
$C^2$ KKT point `y` satisfying `|lam i| < ρ`, `0 ≤ mu j < ρ`, complementary slackness, and strict
positivity of `d²L(y)[v, v]` along nonzero critical directions (`dg_i(y) v = 0` and
`dh_j(y) v ≤ 0` for active `j`), `P.exactPenalty ρ` has quadratic growth around `y`. -/
theorem exists_quadratic_growth_exactPenalty_of_secondOrder [FiniteDimensional ℝ E]
    [Fintype ιEq] [Fintype ιIneq] (P : ConvProgram E ιEq ιIneq) {y : E} {lam : ιEq → ℝ}
    {mu : ιIneq → ℝ} {ρ : ℝ} (hfeas : P.IsFeasible y) (hf : ContDiffAt ℝ 2 P.obj y)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) y) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) y)
    (hmu : ∀ j, 0 ≤ mu j) (hcompl : ∀ j, mu j * P.ineqCon j y = 0)
    (hstat : fderiv ℝ (fun z ↦ P.convLagrangian z lam mu) y = 0)
    (hρEq : ∀ i, |lam i| < ρ) (hρIneq : ∀ j, mu j < ρ)
    (hpd : ∀ v : E, v ≠ 0 → (∀ i, fderiv ℝ (P.eqCon i) y v = 0) →
      (∀ j ∈ P.activeIneq y, fderiv ℝ (P.ineqCon j) y v ≤ 0) →
      0 < fderiv ℝ (fderiv ℝ (fun z ↦ P.convLagrangian z lam mu)) y v v) :
    ∃ c > 0, ∀ᶠ x in 𝓝 y, P.exactPenalty ρ y + c * ‖x - y‖ ^ 2 ≤ P.exactPenalty ρ x := by
  by_contra hnot; push Not at hnot
  have hseq : ∀ n : ℕ, ∃ x : E, dist x y < 1 / (n + 1 : ℝ) ∧
      P.exactPenalty ρ x < P.exactPenalty ρ y + (1 / (n + 1 : ℝ)) * ‖x - y‖ ^ 2 := fun n ↦ by
    have hp : (0 : ℝ) < 1 / (n + 1 : ℝ) := one_div_pos.2 (Nat.cast_add_one_pos n)
    obtain ⟨x, hxlt, hxb⟩ := ((hnot _ hp).and_eventually (Metric.ball_mem_nhds y hp)).exists
    exact ⟨x, Metric.mem_ball.1 hxb, hxlt⟩
  choose x hdist hlt using hseq
  have hx_ne : ∀ n, x n ≠ y := fun n h0 ↦ by
    have := hlt n; rw [h0, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero] at this
    exact lt_irrefl _ this
  have hx_tend : Tendsto x atTop (𝓝 y) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let uSeq : ℕ → E := fun n ↦ ‖x n - y‖⁻¹ • (x n - y)
  obtain ⟨u, hu_mem, φ, hφ_mono, hu_tend⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := uSeq) fun n ↦ by
      simp [uSeq, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hx_ne n)))]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [Metric.mem_sphere, h0, dist_self] at hu_mem; norm_num at hu_mem
  have hx'_tend : Tendsto (fun k ↦ x (φ k)) atTop (𝓝 y) := hx_tend.comp hφ_mono.tendsto_atTop
  let L : E → ℝ := fun z ↦ P.convLagrangian z lam mu
  have hL_cd : ContDiffAt ℝ 2 L y := P.contDiffAt_convLagrangian lam mu hf hEq hIneq
  have hL_diff : DifferentiableAt ℝ L y := hL_cd.differentiableAt (by norm_num)
  have hLy : L y = P.exactPenalty ρ y := by
    have heq := P.convLagrangian_eq_obj_eq_exactPenalty ρ (lam := lam) hfeas hcompl
    exact heq.1.trans heq.2
  have hD_nonneg : ∀ z : E, 0 ≤
      (∑ i, (ρ - |lam i|) * |P.eqCon i z|) + (∑ j, (ρ - mu j) * max 0 (P.ineqCon j z)) :=
    fun z ↦ add_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_pos.2 (hρEq i)).le (abs_nonneg _))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_pos.2 (hρIneq j)).le (le_max_left _ _))
  have hLD_lt : ∀ k, (L (x (φ k)) - L y) +
      ((∑ i, (ρ - |lam i|) * |P.eqCon i (x (φ k))|) +
        (∑ j, (ρ - mu j) * max 0 (P.ineqCon j (x (φ k))))) <
      (1 / ((φ k : ℝ) + 1)) * ‖x (φ k) - y‖ ^ 2 := fun k ↦ by
    have hgap := P.exactPenalty_sub_convLagrangian_ge ρ lam mu (x (φ k))
    have h3 : 0 ≤ ∑ j, mu j * max 0 (-P.ineqCon j (x (φ k))) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hmu j) (le_max_left _ _)
    linarith [hlt (φ k)]
  have hL_slope : Tendsto (fun k ↦ (L (x (φ k)) - L y) / ‖x (φ k) - y‖) atTop (𝓝 0) := by
    have hl := tendsto_slope_along_seq hL_diff hx'_tend (fun k ↦ hx_ne (φ k)) hu_tend
    rwa [hstat, zero_apply] at hl
  have hrhs_tend : Tendsto (fun k ↦ (1 / ((φ k : ℝ) + 1)) * ‖x (φ k) - y‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have h2 : Tendsto (fun k ↦ ‖x (φ k) - y‖) atTop (𝓝 0) := by
      simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.1 hx'_tend
    simpa only [mul_zero] using h1.mul h2
  have hupper_tend : Tendsto (fun k ↦
      (1 / ((φ k : ℝ) + 1)) * ‖x (φ k) - y‖ - (L (x (φ k)) - L y) / ‖x (φ k) - y‖)
      atTop (𝓝 0) := by simpa only [sub_zero] using hrhs_tend.sub hL_slope
  have hD_bound : ∀ k, ((∑ i, (ρ - |lam i|) * |P.eqCon i (x (φ k))|) +
      (∑ j, (ρ - mu j) * max 0 (P.ineqCon j (x (φ k))))) / ‖x (φ k) - y‖ ≤
      (1 / ((φ k : ℝ) + 1)) * ‖x (φ k) - y‖ - (L (x (φ k)) - L y) / ‖x (φ k) - y‖ := fun k ↦ by
    have ht : 0 < ‖x (φ k) - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx_ne (φ k)))
    have hk := hLD_lt k
    rw [div_le_iff₀ ht, sub_mul, div_mul_cancel₀ _ ht.ne']
    nlinarith
  have heq_zero : ∀ i, fderiv ℝ (P.eqCon i) y u = 0 := fun i ↦ by
    have hlim := (tendsto_slope_along_seq ((hEq i).differentiableAt (by norm_num)) hx'_tend
      (fun k ↦ hx_ne (φ k)) hu_tend).abs
    have hlim' : Tendsto (fun k ↦ (ρ - |lam i|) * (|P.eqCon i (x (φ k))| / ‖x (φ k) - y‖))
        atTop (𝓝 ((ρ - |lam i|) * |fderiv ℝ (P.eqCon i) y u|)) :=
      tendsto_const_nhds.mul <| hlim.congr fun k ↦ by
        rw [hfeas.1 i, sub_zero, abs_div, abs_of_nonneg (norm_nonneg _)]
    have hle : ∀ k, (ρ - |lam i|) * (|P.eqCon i (x (φ k))| / ‖x (φ k) - y‖) ≤
        (1 / ((φ k : ℝ) + 1)) * ‖x (φ k) - y‖ - (L (x (φ k)) - L y) / ‖x (φ k) - y‖ := fun k ↦ by
      have hterm : (ρ - |lam i|) * |P.eqCon i (x (φ k))| ≤
          (∑ i', (ρ - |lam i'|) * |P.eqCon i' (x (φ k))|) +
          (∑ j, (ρ - mu j) * max 0 (P.ineqCon j (x (φ k)))) :=
        le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun i' ↦ (ρ - |lam i'|) *
          |P.eqCon i' (x (φ k))|) (fun i' _ ↦ mul_nonneg (sub_pos.2 (hρEq i')).le (abs_nonneg _))
          (Finset.mem_univ i))
          (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_pos.2 (hρIneq j)).le (le_max_left _ _))
      have hdiv := (div_le_div_of_nonneg_right hterm (norm_nonneg (x (φ k) - y))).trans (hD_bound k)
      rwa [mul_div_assoc']
    have h0 := le_of_tendsto_of_tendsto hlim' hupper_tend (Eventually.of_forall hle)
    have hnn : 0 ≤ (ρ - |lam i|) * |fderiv ℝ (P.eqCon i) y u| :=
      mul_nonneg (sub_pos.2 (hρEq i)).le (abs_nonneg _)
    exact abs_eq_zero.1 ((mul_eq_zero.1 (le_antisymm h0 hnn)).resolve_left (sub_pos.2 (hρEq i)).ne')
  have hineq_np : ∀ j ∈ P.activeIneq y, fderiv ℝ (P.ineqCon j) y u ≤ 0 := fun j hj ↦ by
    have hlim := (((continuous_const (y := (0 : ℝ))).max continuous_id).tendsto _).comp
      (tendsto_slope_along_seq ((hIneq j).differentiableAt (by norm_num)) hx'_tend
        (fun k ↦ hx_ne (φ k)) hu_tend)
    have hlim' : Tendsto
        (fun k ↦ (ρ - mu j) * (max 0 (P.ineqCon j (x (φ k))) / ‖x (φ k) - y‖))
        atTop (𝓝 ((ρ - mu j) * max 0 (fderiv ℝ (P.ineqCon j) y u))) :=
      tendsto_const_nhds.mul <| hlim.congr fun k ↦ by
        dsimp only [Function.comp_apply, id_eq]
        rw [(P.mem_activeIneq_iff).1 hj, sub_zero]
        rcases le_total (P.ineqCon j (x (φ k))) 0 with hk | hk
        · have hk' : P.ineqCon j (x (φ k)) / ‖x (φ k) - y‖ ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hk (norm_nonneg _)
          rw [max_eq_left hk, max_eq_left hk', zero_div]
        · have hk' : 0 ≤ P.ineqCon j (x (φ k)) / ‖x (φ k) - y‖ :=
            div_nonneg hk (norm_nonneg _)
          rw [max_eq_right hk, max_eq_right hk']
    have hle : ∀ k, (ρ - mu j) * (max 0 (P.ineqCon j (x (φ k))) / ‖x (φ k) - y‖) ≤
        (1 / ((φ k : ℝ) + 1)) * ‖x (φ k) - y‖ - (L (x (φ k)) - L y) / ‖x (φ k) - y‖ := fun k ↦ by
      have hterm : (ρ - mu j) * max 0 (P.ineqCon j (x (φ k))) ≤
          (∑ i, (ρ - |lam i|) * |P.eqCon i (x (φ k))|) +
          (∑ j', (ρ - mu j') * max 0 (P.ineqCon j' (x (φ k)))) :=
        le_add_of_nonneg_of_le
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_pos.2 (hρEq i)).le (abs_nonneg _))
          (Finset.single_le_sum (f := fun j' ↦ (ρ - mu j') * max 0 (P.ineqCon j' (x (φ k))))
            (fun j' _ ↦ mul_nonneg (sub_pos.2 (hρIneq j')).le (le_max_left _ _))
            (Finset.mem_univ j))
      have hdiv := (div_le_div_of_nonneg_right hterm (norm_nonneg (x (φ k) - y))).trans (hD_bound k)
      rwa [mul_div_assoc']
    have h0 := le_of_tendsto_of_tendsto hlim' hupper_tend (Eventually.of_forall hle)
    have hnn : 0 ≤ (ρ - mu j) * max 0 (fderiv ℝ (P.ineqCon j) y u) :=
      mul_nonneg (sub_pos.2 (hρIneq j)).le (le_max_left _ _)
    exact max_eq_left_iff.1 ((mul_eq_zero.1 (le_antisymm h0 hnn)).resolve_left
      (sub_pos.2 (hρIneq j)).ne')
  set α : ℝ := fderiv ℝ (fderiv ℝ L) y u u
  have hα : 0 < α := hpd u hu_ne heq_zero hineq_np
  have hT_ev := hx'_tend.eventually <| second_order_taylor_bound
    ((hL_cd.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
    ((hL_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    (by positivity : 0 < α / 8)
  have hH_ev : ∀ᶠ k in atTop, α / 2 < fderiv ℝ (fderiv ℝ L) y (uSeq (φ k)) (uSeq (φ k)) :=
    (((fderiv ℝ (fderiv ℝ L) y).isBoundedBilinearMap.continuous.comp
      (continuous_id.prodMk continuous_id)).tendsto u |>.comp hu_tend).eventually
        (Ioi_mem_nhds (half_lt_self hα))
  have hc_ev : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < α / 8 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < α / 8))
  obtain ⟨k, hTk, hHk, hck⟩ := (hT_ev.and (hH_ev.and hc_ev)).exists
  rw [hstat, zero_apply, sub_zero] at hTk
  have ht : 0 < ‖x (φ k) - y‖ := norm_pos_iff.2 (sub_ne_zero.2 (hx_ne (φ k)))
  have hx_eq : x (φ k) - y = ‖x (φ k) - y‖ • uSeq (φ k) := by
    simp only [uSeq, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hsc : fderiv ℝ (fderiv ℝ L) y (x (φ k) - y) (x (φ k) - y) =
      ‖x (φ k) - y‖ ^ 2 * fderiv ℝ (fderiv ℝ L) y (uSeq (φ k)) (uSeq (φ k)) := by
    conv_lhs => rw [hx_eq]
    simp only [map_smul, smul_apply, smul_eq_mul]; ring
  rw [hsc, abs_le] at hTk
  have hL_lt : L (x (φ k)) - L y < (1 / ((φ k : ℝ) + 1)) * ‖x (φ k) - y‖ ^ 2 := by
    linarith [hLD_lt k, hD_nonneg (x (φ k))]
  have ht2 : 0 < ‖x (φ k) - y‖ ^ 2 := sq_pos_of_pos ht
  nlinarith [hTk.1, hHk, hck, hL_lt]

/-- **Strict unconstrained local optimality of `exactPenalty`** under second-order sufficient
conditions (no convexity assumed). -/
theorem isStrictLocalMinOn_exactPenalty_of_secondOrder [FiniteDimensional ℝ E]
    [Fintype ιEq] [Fintype ιIneq] (P : ConvProgram E ιEq ιIneq) {y : E} {lam : ιEq → ℝ}
    {mu : ιIneq → ℝ} {ρ : ℝ} (hfeas : P.IsFeasible y) (hf : ContDiffAt ℝ 2 P.obj y)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) y) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) y)
    (hmu : ∀ j, 0 ≤ mu j) (hcompl : ∀ j, mu j * P.ineqCon j y = 0)
    (hstat : fderiv ℝ (fun z ↦ P.convLagrangian z lam mu) y = 0)
    (hρEq : ∀ i, |lam i| < ρ) (hρIneq : ∀ j, mu j < ρ)
    (hpd : ∀ v : E, v ≠ 0 → (∀ i, fderiv ℝ (P.eqCon i) y v = 0) →
      (∀ j ∈ P.activeIneq y, fderiv ℝ (P.ineqCon j) y v ≤ 0) →
      0 < fderiv ℝ (fderiv ℝ (fun z ↦ P.convLagrangian z lam mu)) y v v) :
    Optimization.IsStrictLocalMinOn (P.exactPenalty ρ) Set.univ y := by
  obtain ⟨c, hc, hgrow⟩ :=
    P.exists_quadratic_growth_exactPenalty_of_secondOrder hfeas hf hEq hIneq hmu hcompl hstat
      hρEq hρIneq hpd
  exact Optimization.isStrictLocalMinOn_of_quadratic_growth (mem_univ y) hc
    (hgrow.mono fun _ h _ ↦ h)

/-- **Unconstrained local optimality of `exactPenalty`** (`IsLocalMin`) under second-order
sufficient conditions (no convexity assumed). -/
theorem isLocalMin_exactPenalty_of_secondOrder [FiniteDimensional ℝ E]
    [Fintype ιEq] [Fintype ιIneq] (P : ConvProgram E ιEq ιIneq) {y : E} {lam : ιEq → ℝ}
    {mu : ιIneq → ℝ} {ρ : ℝ} (hfeas : P.IsFeasible y) (hf : ContDiffAt ℝ 2 P.obj y)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) y) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) y)
    (hmu : ∀ j, 0 ≤ mu j) (hcompl : ∀ j, mu j * P.ineqCon j y = 0)
    (hstat : fderiv ℝ (fun z ↦ P.convLagrangian z lam mu) y = 0)
    (hρEq : ∀ i, |lam i| < ρ) (hρIneq : ∀ j, mu j < ρ)
    (hpd : ∀ v : E, v ≠ 0 → (∀ i, fderiv ℝ (P.eqCon i) y v = 0) →
      (∀ j ∈ P.activeIneq y, fderiv ℝ (P.ineqCon j) y v ≤ 0) →
      0 < fderiv ℝ (fderiv ℝ (fun z ↦ P.convLagrangian z lam mu)) y v v) :
    IsLocalMin (P.exactPenalty ρ) y := by
  have hs := (P.isStrictLocalMinOn_exactPenalty_of_secondOrder hfeas hf hEq hIneq hmu hcompl hstat
    hρEq hρIneq hpd).isLocalMinOn
  rwa [IsLocalMinOn, nhdsWithin_univ] at hs

/-- Euclidean coordinate matrix specialization of `isLocalMin_exactPenalty_of_secondOrder`. -/
theorem isLocalMin_exactPenalty_of_secondOrder_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype ιEq] [Fintype ιIneq] (P : ConvProgram (EuclideanSpace ℝ ι) ιEq ιIneq)
    {y : EuclideanSpace ℝ ι} {lam : ιEq → ℝ} {mu : ιIneq → ℝ} {ρ : ℝ}
    (hfeas : P.IsFeasible y) (hf : ContDiffAt ℝ 2 P.obj y)
    (hEq : ∀ i, ContDiffAt ℝ 2 (P.eqCon i) y) (hIneq : ∀ j, ContDiffAt ℝ 2 (P.ineqCon j) y)
    (hmu : ∀ j, 0 ≤ mu j) (hcompl : ∀ j, mu j * P.ineqCon j y = 0)
    (hgrad : ∇ (fun z ↦ P.convLagrangian z lam mu) y = 0)
    (hρEq : ∀ i, |lam i| < ρ) (hρIneq : ∀ j, mu j < ρ)
    (hpd : ∀ v : EuclideanSpace ℝ ι, v ≠ 0 →
      (∀ i, ⟪∇ (P.eqCon i) y, v⟫_ℝ = 0) →
      (∀ j ∈ P.activeIneq y, ⟪∇ (P.ineqCon j) y, v⟫_ℝ ≤ 0) →
      0 < v.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun z ↦ P.convLagrangian z lam mu) y *ᵥ v.ofLp)) :
    IsLocalMin (P.exactPenalty ρ) y := by
  have hL_diff : DifferentiableAt ℝ (fun z ↦ P.convLagrangian z lam mu) y :=
    (P.contDiffAt_convLagrangian lam mu hf hEq hIneq).differentiableAt (by norm_num)
  have hstat : fderiv ℝ (fun z ↦ P.convLagrangian z lam mu) y = 0 := by
    rw [hL_diff.hasGradientAt.hasFDerivAt.fderiv, hgrad, map_zero]
  refine P.isLocalMin_exactPenalty_of_secondOrder hfeas hf hEq hIneq hmu hcompl hstat
    hρEq hρIneq fun v hv hveq hvineq ↦ ?_
  have h1 : ∀ i, ⟪∇ (P.eqCon i) y, v⟫_ℝ = 0 := fun i ↦ by
    have hd := ((hEq i).differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt.fderiv
    rw [← InnerProductSpace.toDual_apply_apply, ← hd]
    exact hveq i
  have h2 : ∀ j ∈ P.activeIneq y, ⟪∇ (P.ineqCon j) y, v⟫_ℝ ≤ 0 := fun j hj ↦ by
    have hd := ((hIneq j).differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt.fderiv
    rw [← InnerProductSpace.toDual_apply_apply, ← hd]
    exact hvineq j hj
  rw [Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
  exact hpd v hv h1 h2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Any unconstrained local minimizer of `P.exactPenalty ρ` that is primal feasible is a
constrained local minimizer of `P.obj` on `P.feasibleSet`. -/
theorem isLocalMinOn_of_isLocalMin_exactPenalty [TopologicalSpace E] [Fintype ιEq] [Fintype ιIneq]
    (P : ConvProgram E ιEq ιIneq) {ρ : ℝ} {y : E} (hfeas : P.IsFeasible y)
    (hloc : IsLocalMin (P.exactPenalty ρ) y) : IsLocalMinOn P.obj P.feasibleSet y := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [hloc] with z hz hzm
  change P.obj y ≤ P.obj z
  rwa [← P.exactPenalty_eq_obj_of_isFeasible ρ hfeas,
    ← P.exactPenalty_eq_obj_of_isFeasible ρ hzm]

end SecondOrderLocalMin

/-! ### 3. Global Equivalence for Convex Programs under Slater's Qualification -/

section ConvexSlaterEquivalence

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Saddle/KKT multiplier existence without differentiability**: for a convex program on a
finite-dimensional space satisfying Slater's condition on the affine equality subspace, every
constrained minimizer `y₀` admits multipliers `(lam, mu)` (`0 ≤ mu`, `mu_j h_j(y₀) = 0`) for
which `y₀` globally minimizes `convLagrangian P · lam mu`. -/
theorem exists_kkt_saddle_of_slater [FiniteDimensional ℝ E]
    (P : ConvProgram E ιEq ιIneq) (hP : P.IsConvexProgram)
    (hsl : TauCeti.HasSlaterCondition {x : E | ∀ i, P.eqCon i x = 0} P.ineqCon)
    {y₀ : E} (hfeas : P.IsFeasible y₀) (hmin : IsMinOn P.obj P.feasibleSet y₀) :
    ∃ (lam : ιEq → ℝ) (mu : ιIneq → ℝ),
      (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * P.ineqCon j y₀ = 0) ∧
      IsMinOn (fun x ↦ P.convLagrangian x lam mu) Set.univ y₀ := by
  let C : Set E := {x : E | ∀ i, P.eqCon i x = 0}
  have hC : Convex ℝ C := hP.convex_eqCon_zeroSet
  have hy₀C : y₀ ∈ C := hfeas.1
  have hfeas' : y₀ ∈ TauCeti.ineqFeasibleSet C P.ineqCon :=
    TauCeti.mem_ineqFeasibleSet_iff.2 hfeas
  have hmin' : IsMinOn P.obj (TauCeti.ineqFeasibleSet C P.ineqCon) y₀ :=
    P.feasibleSet_eq_ineqFeasibleSet ▸ hmin
  obtain ⟨mu, hsad⟩ := TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition hC
    (hP.1.subset (subset_univ C) hC)
    (fun j ↦ (hP.2.2 j).subset (subset_univ C) hC) hsl hfeas' hmin'
  obtain ⟨-, hmu, hcompl, hminC⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  let u : E → ℝ := fun x ↦ TauCeti.ineqLagrangian P.obj P.ineqCon x mu
  have hu_conv : ConvexOn ℝ Set.univ u := by
    have hineq : ∀ j, ConvexOn ℝ Set.univ (fun x ↦ mu j * P.ineqCon j x) := fun j ↦
      convexOn_const_mul_univ (hmu j) (hP.2.2 j)
    simpa only [u, TauCeti.ineqLagrangian_def] using
      convexOn_add_univ hP.1 (convexOn_sum_univ hineq)
  have hu_cont : Continuous u := continuousOn_univ.1 (hu_conv.continuousOn isOpen_univ)
  let φ : E → EReal := TauCeti.erealIndicator C
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_erealIndicator_iff.2 ⟨y₀, hy₀C⟩
  have hφ_conv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_erealIndicator_iff.2 hC
  have hψ_prop : TauCeti.IsProper (fun z ↦ φ z + (u z : EReal)) := by
    refine TauCeti.isProper_iff.2 ⟨fun z ↦ EReal.add_ne_bot_iff.2
      ⟨TauCeti.erealIndicator_ne_bot C z, EReal.coe_ne_bot (u z)⟩, y₀, ?_⟩
    rw [show φ y₀ = 0 from TauCeti.erealIndicator_of_mem hy₀C, zero_add]
    exact EReal.coe_ne_top (u y₀)
  have hψ_min : IsMinOn (fun z ↦ φ z + (u z : EReal)) Set.univ y₀ := fun z _ ↦ by
    dsimp only [Set.mem_ofPred_eq]
    by_cases hz : z ∈ C
    · rw [show φ y₀ = 0 from TauCeti.erealIndicator_of_mem hy₀C,
        show φ z = 0 from TauCeti.erealIndicator_of_mem hz, zero_add, zero_add,
        EReal.coe_le_coe_iff]
      exact hminC z hz
    · rw [show φ z = ⊤ from TauCeti.erealIndicator_of_notMem hz,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  have hzero : (0 : StrongDual ℝ E) ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
      (fun z ↦ φ z + (u z : EReal)) y₀ :=
    (TauCeti.zero_mem_subdifferential_iff_isMinOn _ hψ_prop y₀).2 hψ_min
  rw [TauCeti.subdifferential_add_coe_of_continuous hφ_prop hφ_conv hu_conv hu_cont y₀] at hzero
  obtain ⟨η, hη, ξ, hξ, hsum0⟩ := Set.mem_add.1 hzero
  have hξ_neg : ξ = -η := eq_neg_of_add_eq_zero_right hsum0
  have hC_nonneg : ∀ x' ∈ C, 0 ≤ ξ (x' - y₀) := fun x' hx' ↦ by
    have hsub := TauCeti.add_le_of_mem_subdifferential (topDualPairing ℝ E).flip hη x'
    rw [show φ y₀ = 0 from TauCeti.erealIndicator_of_mem hy₀C,
      show φ x' = 0 from TauCeti.erealIndicator_of_mem hx', zero_add,
      LinearMap.flip_apply, topDualPairing_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hsub
    rw [hξ_neg, neg_apply]
    linarith
  choose A hA using fun i ↦ hP.exists_affineMap i
  let L : ιEq → StrongDual ℝ E := fun i ↦ (A i).linear.toContinuousLinearMap
  have hEq_diff : ∀ i (x z : E), P.eqCon i x - P.eqCon i z = L i (x - z) := fun i x z ↦ by
    rw [hA i x, hA i z]
    have hv := (A i).map_vadd z (x - z)
    rw [vadd_eq_add, sub_add_cancel] at hv
    simp only [L, LinearMap.coe_toContinuousLinearMap', vadd_eq_add] at hv ⊢
    linarith
  have hmem_C : ∀ d : E, (∀ i, L i d = 0) → y₀ + d ∈ C := fun d hd i ↦ by
    have h := hEq_diff i (y₀ + d) y₀
    rw [add_sub_cancel_left, hd i, hfeas.1 i, sub_zero] at h
    exact h
  let f : ιEq ⊕ ιEq → StrongDual ℝ E := Sum.elim L (-L)
  have hf_farkas : ∀ d : E, (∀ k, 0 ≤ f k d) → 0 ≤ ξ d := fun d hd ↦ by
    have hd0 : ∀ i, L i d = 0 := fun i ↦ by
      have h1 := hd (Sum.inl i); have h2 := hd (Sum.inr i)
      simp only [f, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_apply] at h1 h2
      linarith
    simpa only [add_sub_cancel_left] using hC_nonneg (y₀ + d) (hmem_C d hd0)
  obtain ⟨c, -, hcsum⟩ := Optimization.exists_nonneg_sum_smul_eq_of_forall_nonneg f ξ hf_farkas
  let lam : ιEq → ℝ := fun i ↦ -(c (Sum.inl i) - c (Sum.inr i))
  have hξ_eq : ξ = - ∑ i, lam i • L i := by
    rw [← hcsum, Fintype.sum_sum_type]
    ext v
    simp only [f, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_apply, add_apply,
      FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, lam, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  refine ⟨lam, mu, hmu, hcompl, fun x _ ↦ ?_⟩
  have hsub := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ E).flip u).1 hξ x
  rw [LinearMap.flip_apply, topDualPairing_apply, hξ_eq, neg_apply,
    FunLike.coe_sum, Finset.sum_apply] at hsub
  have hsum_eq : ∑ i, (lam i • L i) (x - y₀) = ∑ i, lam i * P.eqCon i x :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp only [smul_apply, smul_eq_mul, ← hEq_diff i x y₀, hfeas.1 i, sub_zero]
  have hsum_y₀ : ∑ i, lam i * P.eqCon i y₀ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hfeas.1 i, mul_zero]
  rw [hsum_eq] at hsub
  simp only [u, TauCeti.ineqLagrangian_def] at hsub
  change P.convLagrangian y₀ lam mu ≤ P.convLagrangian x lam mu
  simp only [convLagrangian_apply, hsum_y₀]
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Global exact penalty equivalence given saddle multipliers**: if `(y₀, lam, mu)` is a
primal-feasible Lagrangian minimizer with `|lam i| < ρ` and `0 ≤ mu j < ρ`, then a point `y`
globally minimizes `P.exactPenalty ρ` if and only if `y` is feasible and globally minimizes `P.obj`
over `P.feasibleSet`. -/
theorem isMinOn_exactPenalty_iff_of_saddle (P : ConvProgram E ιEq ιIneq) {y₀ : E}
    {lam : ιEq → ℝ} {mu : ιIneq → ℝ} {ρ : ℝ} (hfeas₀ : P.IsFeasible y₀)
    (hmu : ∀ j, 0 ≤ mu j) (hcompl₀ : ∀ j, mu j * P.ineqCon j y₀ = 0)
    (hminL : IsMinOn (fun x ↦ P.convLagrangian x lam mu) Set.univ y₀)
    (hρEq : ∀ i, |lam i| < ρ) (hρIneq : ∀ j, mu j < ρ) (y : E) :
    IsMinOn (P.exactPenalty ρ) Set.univ y ↔ P.IsFeasible y ∧ IsMinOn P.obj P.feasibleSet y := by
  have hsand : ∀ x, P.convLagrangian x lam mu ≤ P.exactPenalty ρ x := fun x ↦
    P.convLagrangian_le_exactPenalty (fun i ↦ (hρEq i).le) hmu (fun j ↦ (hρIneq j).le) x
  have hy₀_eq := P.convLagrangian_eq_obj_eq_exactPenalty ρ (lam := lam) hfeas₀ hcompl₀
  constructor
  · intro hminE
    have hLy₀_le : P.convLagrangian y₀ lam mu ≤ P.convLagrangian y lam mu := hminL (mem_univ y)
    have hEy_le : P.exactPenalty ρ y ≤ P.exactPenalty ρ y₀ := hminE (mem_univ y₀)
    have hEL : P.exactPenalty ρ y ≤ P.convLagrangian y lam mu := by linarith [hy₀_eq.1, hy₀_eq.2]
    have hfeas_y := (P.isFeasible_of_exactPenalty_le_convLagrangian hρEq hmu hρIneq hEL).1
    refine ⟨hfeas_y, fun z hz ↦ ?_⟩
    calc P.obj y = P.exactPenalty ρ y := (P.exactPenalty_eq_obj_of_isFeasible ρ hfeas_y).symm
      _ ≤ P.exactPenalty ρ z := hminE (mem_univ z)
      _ = P.obj z := P.exactPenalty_eq_obj_of_isFeasible ρ hz
  · rintro ⟨hfeas_y, hmin_f⟩ x _
    have hfy_le : P.obj y ≤ P.obj y₀ := hmin_f hfeas₀
    calc P.exactPenalty ρ y = P.obj y := P.exactPenalty_eq_obj_of_isFeasible ρ hfeas_y
      _ ≤ P.obj y₀ := hfy_le
      _ = P.convLagrangian y₀ lam mu := hy₀_eq.1.symm
      _ ≤ P.convLagrangian x lam mu := hminL (mem_univ x)
      _ ≤ P.exactPenalty ρ x := hsand x

/-- **Global equivalence for convex programs under Slater's qualification (no differentiability)**:
if a convex program satisfies Slater's condition and `(lam, mu)` is any multiplier tuple satisfying
saddle optimality at a constrained minimizer `y₀` and the threshold inequalities `|lam i| < ρ`,
`mu j < ρ`, then `y` minimizes `P.exactPenalty ρ` iff `y` minimizes `P.obj` over `P.feasibleSet`. -/
theorem isMinOn_exactPenalty_iff_of_slater [FiniteDimensional ℝ E]
    (P : ConvProgram E ιEq ιIneq) (hP : P.IsConvexProgram)
    (hsl : TauCeti.HasSlaterCondition {x : E | ∀ i, P.eqCon i x = 0} P.ineqCon)
    {y₀ : E} (hfeas₀ : P.IsFeasible y₀) (hmin₀ : IsMinOn P.obj P.feasibleSet y₀) :
    ∃ (lam : ιEq → ℝ) (mu : ιIneq → ℝ),
      (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * P.ineqCon j y₀ = 0) ∧
      IsMinOn (fun x ↦ P.convLagrangian x lam mu) Set.univ y₀ ∧
      ∀ ρ : ℝ, (∀ i, |lam i| < ρ) → (∀ j, mu j < ρ) → ∀ y : E,
        IsMinOn (P.exactPenalty ρ) Set.univ y ↔ P.IsFeasible y ∧ IsMinOn P.obj P.feasibleSet y := by
  obtain ⟨lam, mu, hmu, hcompl, hminL⟩ := P.exists_kkt_saddle_of_slater hP hsl hfeas₀ hmin₀
  exact ⟨lam, mu, hmu, hcompl, hminL, fun ρ hρEq hρIneq y ↦
    P.isMinOn_exactPenalty_iff_of_saddle hfeas₀ hmu hcompl hminL hρEq hρIneq y⟩

/-- **Threshold form of convex global equivalence under Slater's condition**: there exists
`ρ₀ ≥ 0` such that for all `ρ > ρ₀`, global minimizers of `P.exactPenalty ρ` coincide exactly with
constrained minimizers of `P`. -/
theorem exists_threshold_exactPenalty_iff_of_slater [FiniteDimensional ℝ E]
    (P : ConvProgram E ιEq ιIneq) (hP : P.IsConvexProgram)
    (hsl : TauCeti.HasSlaterCondition {x : E | ∀ i, P.eqCon i x = 0} P.ineqCon)
    (hopt : ∃ y₀ : E, P.IsFeasible y₀ ∧ IsMinOn P.obj P.feasibleSet y₀) :
    ∃ ρ₀ ≥ 0, ∀ ρ : ℝ, ρ₀ < ρ → ∀ y : E,
      IsMinOn (P.exactPenalty ρ) Set.univ y ↔ P.IsFeasible y ∧ IsMinOn P.obj P.feasibleSet y := by
  obtain ⟨y₀, hfeas₀, hmin₀⟩ := hopt
  obtain ⟨lam, mu, hmu, hcompl, hminL, heqv⟩ :=
    P.isMinOn_exactPenalty_iff_of_slater hP hsl hfeas₀ hmin₀
  let ρ₀ : ℝ := max 0 ((∑ i, |lam i|) + (∑ j, mu j))
  refine ⟨ρ₀, le_max_left _ _, fun ρ hρ y ↦ heqv ρ (fun i ↦ ?_) (fun j ↦ ?_) y⟩
  · have hi : |lam i| ≤ ∑ i', |lam i'| :=
      Finset.single_le_sum (f := fun i' ↦ |lam i'|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    have hs : 0 ≤ ∑ j, mu j := Finset.sum_nonneg fun j _ ↦ hmu j
    exact lt_of_le_of_lt (hi.trans (by linarith [le_max_right (0 : ℝ) ((∑ i', |lam i'|) +
      ∑ j, mu j)])) hρ
  · have hj : mu j ≤ ∑ j', mu j' :=
      Finset.single_le_sum (f := fun j' ↦ mu j') (fun j' _ ↦ hmu j') (Finset.mem_univ j)
    have hs : 0 ≤ ∑ i, |lam i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact lt_of_le_of_lt (hj.trans (by linarith [le_max_right (0 : ℝ) ((∑ i, |lam i|) +
      ∑ j', mu j')])) hρ

end ConvexSlaterEquivalence

end ConvProgram

/-! ### 4. Monotonicity, Strict Convexity Invariance, and Coercivity -/

section StrictConvexityInvariance

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A positive linear combination of convex functions is strictly convex on `s` if and only if
every other strictly positive linear combination of the same family is strictly convex on `s`. -/
theorem strictConvexOn_sum_mul_iff {κ : Type*} [Fintype κ] {s : Set E}
    {u : κ → E → ℝ} (hu : ∀ k, ConvexOn ℝ s (u k)) {c b : κ → ℝ}
    (hc : ∀ k, 0 < c k) (hb : ∀ k, 0 < b k) :
    StrictConvexOn ℝ s (fun x ↦ ∑ k, c k * u k x) ↔
      StrictConvexOn ℝ s (fun x ↦ ∑ k, b k * u k x) := by
  have dir : ∀ {c' b' : κ → ℝ}, (∀ k, 0 < c' k) → (∀ k, 0 < b' k) →
      StrictConvexOn ℝ s (fun x ↦ ∑ k, c' k * u k x) →
      StrictConvexOn ℝ s (fun x ↦ ∑ k, b' k * u k x) := fun {c' b'} hc' hb' hsc ↦ by
    refine ⟨hsc.1, fun x hx y hy hxy α β hα hβ hαβ ↦ ?_⟩
    have hlt := hsc.2 hx hy hxy hα hβ hαβ
    simp only [smul_eq_mul, Finset.mul_sum] at hlt ⊢
    rw [← Finset.sum_add_distrib] at hlt ⊢
    have hle_k : ∀ k : κ, u k (α • x + β • y) ≤ α * u k x + β * u k y := fun k ↦ by
      simpa only [smul_eq_mul] using (hu k).2 hx hy hα.le hβ.le hαβ
    have hex_k : ∃ k : κ, u k (α • x + β • y) < α * u k x + β * u k y := by
      by_contra hall; push Not at hall
      have hsum_ge : ∑ k : κ, (α * (c' k * u k x) + β * (c' k * u k y)) ≤
          ∑ k : κ, c' k * u k (α • x + β • y) := Finset.sum_le_sum fun k _ ↦ by
        have hk := mul_le_mul_of_nonneg_left (hall k) (hc' k).le
        linarith
      linarith
    obtain ⟨k₀, hk₀⟩ := hex_k
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (hle_k k) (hb' k).le).trans_eq (by ring)
    · exact (mul_lt_mul_of_pos_left hk₀ (hb' k₀)).trans_eq (by ring)
  exact ⟨dir hc hb, dir hb hc⟩

end StrictConvexityInvariance

section CoercivityHalfLine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Half-line coercivity characterization for convex functions (Bertsekas Prop. 3.2.2)**: on a
finite-dimensional real normed space, a globally convex function `φ : E → ℝ` tends to `+∞` along
`cocompact E` if and only if its restriction to every half-line `t ↦ x₀ + t • v` (`v ≠ 0`) tends to
`+∞` as `t → +∞` (equivalently for any single basepoint `x₀`). -/
theorem convexOn_tendsto_cocompact_atTop_iff_ray [FiniteDimensional ℝ E] {φ : E → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) (x₀ : E) :
    Tendsto φ (cocompact E) atTop ↔
      ∀ v : E, v ≠ 0 → Tendsto (fun t : ℝ ↦ φ (x₀ + t • v)) atTop atTop := by
  constructor
  · intro hco v hv
    have hnorm : Tendsto (fun t : ℝ ↦ ‖x₀ + t • v‖) atTop atTop := by
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hlin : Tendsto (fun t : ℝ ↦ t * ‖v‖ - ‖x₀‖) atTop atTop :=
        (tendsto_id.atTop_mul_const hv_pos).atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' atTop ?_ hlin
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have htri := norm_sub_le (x₀ + t • v) x₀
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht] at htri
      linarith
    have hray : Tendsto (fun t : ℝ ↦ x₀ + t • v) atTop (cocompact E) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact hnorm
    exact hco.comp hray
  · intro hray
    by_contra hnot
    rw [tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨M, hM⟩ := hnot
    have hseq : ∀ n : ℕ, ∃ x : E, (n + 1 : ℝ) ≤ ‖x - x₀‖ ∧ φ x ≤ M := fun n ↦ by
      have hsub : (Metric.closedBall x₀ (n + 1 : ℝ))ᶜ ∈ cocompact E :=
        (isCompact_closedBall x₀ (n + 1 : ℝ)).compl_mem_cocompact
      obtain ⟨x, hxM, hxC⟩ := (hM.and_eventually hsub).exists
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hxC
      exact ⟨x, hxC.le, hxM.le⟩
    choose x hnorm hle using hseq
    have hx_ne : ∀ n, x n ≠ x₀ := fun n h0 ↦ by
      have hn := hnorm n; rw [h0, sub_self, norm_zero] at hn
      have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    let uSeq : ℕ → E := fun n ↦ ‖x n - x₀‖⁻¹ • (x n - x₀)
    obtain ⟨u, hu_mem, ψ, hφ_mono, hu_tend⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
      (x := uSeq) fun n ↦ by
        simp [uSeq, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 (hx_ne n)))]
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, h0, dist_self] at hu_mem; norm_num at hu_mem
    have hcont : Continuous φ := continuousOn_univ.1 (hφ.continuousOn isOpen_univ)
    have hbound : ∀ t : ℝ, 0 < t → φ (x₀ + t • u) ≤ max (φ x₀) M := fun t ht ↦ by
      have hψ_tend : Tendsto (fun k ↦ ‖x (ψ k) - x₀‖) atTop atTop := by
        refine tendsto_atTop_mono (fun k ↦ hnorm (ψ k)) ?_
        exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp
          hφ_mono.tendsto_atTop
      have hy_tend : Tendsto (fun k ↦ x₀ + t • uSeq (ψ k)) atTop (𝓝 (x₀ + t • u)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.smul hu_tend)
      have hφy_tend : Tendsto (fun k ↦ φ (x₀ + t • uSeq (ψ k))) atTop (𝓝 (φ (x₀ + t • u))) :=
        (hcont.tendsto _).comp hy_tend
      have hev : ∀ᶠ k in atTop, φ (x₀ + t • uSeq (ψ k)) ≤ max (φ x₀) M := by
        filter_upwards [hψ_tend.eventually_ge_atTop t] with k hk
        have hpos : 0 < ‖x (ψ k) - x₀‖ := lt_of_lt_of_le ht hk
        let α : ℝ := t / ‖x (ψ k) - x₀‖
        have hα0 : 0 ≤ α := div_nonneg ht.le hpos.le
        have hα1 : α ≤ 1 := (div_le_one hpos).2 hk
        have hpt : x₀ + t • uSeq (ψ k) = (1 - α) • x₀ + α • x (ψ k) := by
          simp only [uSeq, α, smul_smul, smul_sub, sub_smul, one_smul]
          rw [show t * ‖x (ψ k) - x₀‖⁻¹ = t / ‖x (ψ k) - x₀‖ by ring]
          abel
        rw [hpt]
        have hcv := hφ.2 (mem_univ x₀) (mem_univ (x (ψ k))) (sub_nonneg.2 hα1) hα0 (by ring)
        simp only [smul_eq_mul] at hcv
        have h1 : (1 - α) * φ x₀ + α * φ (x (ψ k)) ≤
            (1 - α) * max (φ x₀) M + α * max (φ x₀) M :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 hα1))
            (mul_le_mul_of_nonneg_left ((hle (ψ k)).trans (le_max_right _ _)) hα0)
        linarith [show (1 - α) * max (φ x₀) M + α * max (φ x₀) M = max (φ x₀) M by ring]
      exact le_of_tendsto hφy_tend hev
    obtain ⟨t, ht1, ht2⟩ :=
      ((hray u hu_ne).eventually (eventually_gt_atTop (max (φ x₀) M))).and
        (eventually_gt_atTop (0 : ℝ)) |>.exists
    exact absurd (hbound t ht2) (not_le_of_gt ht1)

end CoercivityHalfLine

namespace ConvProgram

section Prop22

variable {E ιEq ιIneq : Type*}

/-- **Strict convexity equivalence for `exactPenalty` across positive penalties**: for a convex
program, `P.exactPenalty ρ₁` is strictly convex on `Set.univ` for one `ρ₁ > 0` if and only if
`P.exactPenalty ρ₂` is strictly convex on `Set.univ` for every `ρ₂ > 0`. -/
theorem strictConvexOn_exactPenalty_iff_of_pos [AddCommMonoid E] [Module ℝ E]
    [Fintype ιEq] [Fintype ιIneq] (P : ConvProgram E ιEq ιIneq) (hP : P.IsConvexProgram)
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    StrictConvexOn ℝ Set.univ (P.exactPenalty ρ₁) ↔
      StrictConvexOn ℝ Set.univ (P.exactPenalty ρ₂) := by
  let u : Fin 3 → E → ℝ := ![P.obj, fun x ↦ ∑ i, |P.eqCon i x|, fun x ↦ ∑ j, max 0 (P.ineqCon j x)]
  have hu : ∀ k : Fin 3, ConvexOn ℝ Set.univ (u k) := fun k ↦ by
    fin_cases k
    · exact hP.1
    · exact convexOn_sum_univ fun i ↦ convexOn_abs_univ (hP.2.1 i).1 (hP.2.1 i).2
    · exact convexOn_sum_univ fun j ↦ convexOn_max_zero_univ (hP.2.2 j)
  let c : Fin 3 → ℝ := ![1, ρ₁, ρ₁]
  let b : Fin 3 → ℝ := ![1, ρ₂, ρ₂]
  have hc : ∀ k, 0 < c k := fun k ↦ by fin_cases k <;> [exact zero_lt_one; exact hρ₁; exact hρ₁]
  have hb : ∀ k, 0 < b k := fun k ↦ by fin_cases k <;> [exact zero_lt_one; exact hρ₂; exact hρ₂]
  have heq₁ : P.exactPenalty ρ₁ = fun x ↦ ∑ k : Fin 3, c k * u k x := by
    ext x; simp only [exactPenalty_apply, Fin.sum_univ_three, u, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul]
  have heq₂ : P.exactPenalty ρ₂ = fun x ↦ ∑ k : Fin 3, b k * u k x := by
    ext x; simp only [exactPenalty_apply, Fin.sum_univ_three, u, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul]
  rw [heq₁, heq₂]
  exact strictConvexOn_sum_mul_iff hu hc hb

/-- If `P.obj` is strictly convex, `eqCon` is affine, `ineqCon` is convex, and `0 ≤ ρ`, then
`P.exactPenalty ρ` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_exactPenalty_of_strictConvexOn [AddCommMonoid E] [Module ℝ E]
    [Fintype ιEq] [Fintype ιIneq] (P : ConvProgram E ιEq ιIneq)
    (hf : StrictConvexOn ℝ Set.univ P.obj)
    (hEq : ∀ i, ConvexOn ℝ Set.univ (P.eqCon i) ∧ ConcaveOn ℝ Set.univ (P.eqCon i))
    (hIneq : ∀ j, ConvexOn ℝ Set.univ (P.ineqCon j)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    StrictConvexOn ℝ Set.univ (P.exactPenalty ρ) := by
  have h1 := convexOn_const_mul_univ hρ (convexOn_sum_univ fun i ↦
    convexOn_abs_univ (hEq i).1 (hEq i).2)
  have h2 := convexOn_const_mul_univ hρ (convexOn_sum_univ fun j ↦
    convexOn_max_zero_univ (hIneq j))
  have hpen := convexOn_add_univ h1 h2
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have h1' := hf.2 (mem_univ x) (mem_univ y) hxy ha hb hab
  have h2' := hpen.2 (mem_univ x) (mem_univ y) ha.le hb.le hab
  simp only [exactPenalty_apply, smul_eq_mul] at h1' h2' ⊢
  linarith

private lemma convex_combo_exactPenalty [Fintype ιEq] [Fintype ιIneq]
    (P : ConvProgram E ιEq ιIneq) {a b : ℝ} (ha : a ≠ 0) (z : E) :
    (1 - b / a) * P.obj z + (b / a) * P.exactPenalty a z = P.exactPenalty b z := by
  simp only [exactPenalty_apply]; field_simp [ha]; ring

end Prop22

section Prop22Coercive

variable {E ιEq ιIneq : Type*} [TopologicalSpace E] [Fintype ιEq] [Fintype ιIneq]

/-- Coercivity monotonicity: if `ρ₁ ≤ ρ₂` and `P.exactPenalty ρ₁` is coercive along `cocompact E`,
then `P.exactPenalty ρ₂` is also coercive along `cocompact E`. -/
theorem isCoercive_exactPenalty_mono (P : ConvProgram E ιEq ιIneq) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂)
    (hco : Tendsto (P.exactPenalty ρ₁) (cocompact E) atTop) :
    Tendsto (P.exactPenalty ρ₂) (cocompact E) atTop :=
  tendsto_atTop_mono (fun x ↦ P.exactPenalty_mono_rho hρ x) hco

/-- If `P.obj` is coercive along `cocompact E` and `0 ≤ ρ`, then `P.exactPenalty ρ` is coercive
along `cocompact E`. -/
theorem isCoercive_exactPenalty_of_isCoercive_obj (P : ConvProgram E ιEq ιIneq) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hco : Tendsto P.obj (cocompact E) atTop) :
    Tendsto (P.exactPenalty ρ) (cocompact E) atTop :=
  tendsto_atTop_mono (fun x ↦ P.obj_le_exactPenalty hρ x) hco

/-- **Repaired coercivity equivalence across positive penalties**: if `P.obj` is bounded below on
`Set.univ`, then `P.exactPenalty ρ₁` is coercive along `cocompact E` for one `ρ₁ > 0` if and only
if `P.exactPenalty ρ₂` is coercive along `cocompact E` for every `ρ₂ > 0`. -/
theorem isCoercive_exactPenalty_iff_of_bddBelow_obj (P : ConvProgram E ιEq ιIneq)
    (hbdd : BddBelow (Set.range P.obj)) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    Tendsto (P.exactPenalty ρ₁) (cocompact E) atTop ↔
      Tendsto (P.exactPenalty ρ₂) (cocompact E) atTop := by
  obtain ⟨m, hm⟩ := hbdd
  have dir : ∀ {a b : ℝ}, 0 < a → 0 < b → Tendsto (P.exactPenalty a) (cocompact E) atTop →
      Tendsto (P.exactPenalty b) (cocompact E) atTop := fun {a b} ha hb hco ↦ by
    rcases le_total a b with hab | hba
    · exact P.isCoercive_exactPenalty_mono hab hco
    · refine tendsto_atTop_mono (fun x ↦ ?_) ((hco.const_mul_atTop (div_pos hb ha)).atTop_add
        (tendsto_const_nhds (x := (1 - b / a) * m)))
      have hmx := mul_le_mul_of_nonneg_left (hm ⟨x, rfl⟩) (sub_nonneg.2 ((div_le_one ha).2 hba))
      linarith [P.convex_combo_exactPenalty ha.ne' (b := b) x]
  exact ⟨dir hρ₁ hρ₂, dir hρ₂ hρ₁⟩

end Prop22Coercive

section Prop22Ray

variable {E ιEq ιIneq : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ιEq] [Fintype ιIneq]

/-- **Raywise-bounded repaired coercivity equivalence for convex programs**: on a
finite-dimensional real normed space, if `P` is a convex program whose objective is bounded below
along every half-line from a basepoint `x₀`, then `P.exactPenalty ρ₁` is coercive iff
`P.exactPenalty ρ₂` is coercive for all `ρ₁, ρ₂ > 0`. -/
theorem isCoercive_exactPenalty_iff_of_bddBelow_ray (P : ConvProgram E ιEq ιIneq)
    (hP : P.IsConvexProgram) (x₀ : E)
    (hbdd : ∀ v : E, v ≠ 0 → ∃ m : ℝ, ∀ t : ℝ, 0 ≤ t → m ≤ P.obj (x₀ + t • v))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    Tendsto (P.exactPenalty ρ₁) (cocompact E) atTop ↔
      Tendsto (P.exactPenalty ρ₂) (cocompact E) atTop := by
  have dir : ∀ {a b : ℝ}, 0 < a → 0 < b → Tendsto (P.exactPenalty a) (cocompact E) atTop →
      Tendsto (P.exactPenalty b) (cocompact E) atTop := fun {a b} ha hb hco ↦ by
    rcases le_total a b with hab | hba
    · exact P.isCoercive_exactPenalty_mono hab hco
    · rw [convexOn_tendsto_cocompact_atTop_iff_ray (convexOn_exactPenalty hP hb.le) x₀]
      rw [convexOn_tendsto_cocompact_atTop_iff_ray (convexOn_exactPenalty hP ha.le) x₀] at hco
      intro v hv
      obtain ⟨m, hm⟩ := hbdd v hv
      refine tendsto_atTop_mono' atTop ?_ (((hco v hv).const_mul_atTop (div_pos hb ha)).atTop_add
        (tendsto_const_nhds (x := (1 - b / a) * m)))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hmt := mul_le_mul_of_nonneg_left (hm t ht) (sub_nonneg.2 ((div_le_one ha).2 hba))
      linarith [P.convex_combo_exactPenalty ha.ne' (b := b) (x₀ + t • v)]
  exact ⟨dir hρ₁ hρ₂, dir hρ₂ hρ₁⟩

end Prop22Ray

end ConvProgram

/-! ### 5. Sharpness Counterexample and Non-Vacuity Witness -/

/-- **Counterexample to unguarded coercivity equivalence**: for the strictly convex smooth program
`min {exp (-x) - x | x ≤ 0}` on `ℝ` (`Slater` holds at `-1`, unique constrained minimizer `0`),
`E_2(x) = exp (-x) + |x|` is coercive (`→ +∞` along `cocompact ℝ`), whereas
`E_{1/2}(x) = exp (-x) - (1/2) x` on `[0, ∞)` tends to `-∞` as `x → +∞`, so `E_{1/2}` is not
coercive. -/
theorem exists_convexProgram_coercive_exactPenalty_not_coercive :
    ∃ (P : ConvProgram ℝ Empty (Fin 1)),
      ContDiff ℝ ⊤ P.obj ∧ (∀ j, ContDiff ℝ ⊤ (P.ineqCon j)) ∧
      P.IsConvexProgram ∧
      TauCeti.HasSlaterCondition {x : ℝ | ∀ i : Empty, P.eqCon i x = 0} P.ineqCon ∧
      P.IsFeasible 0 ∧ IsMinOn P.obj P.feasibleSet 0 ∧
      Tendsto (P.exactPenalty 2) (cocompact ℝ) atTop ∧
      ¬ Tendsto (P.exactPenalty (1 / 2)) (cocompact ℝ) atTop := by
  let P : ConvProgram ℝ Empty (Fin 1) :=
    ⟨fun x ↦ Real.exp (-x) - x, isEmptyElim, fun _ x ↦ x⟩
  have hobj_smooth : ContDiff ℝ ⊤ P.obj :=
    (Real.contDiff_exp.comp contDiff_neg).sub contDiff_id
  have hineq_smooth : ∀ j : Fin 1, ContDiff ℝ ⊤ (P.ineqCon j) := fun _ ↦ contDiff_id
  have hobj_conv : ConvexOn ℝ Set.univ P.obj := by
    have he : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (-x)) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simpa [smul_eq_mul, neg_add, mul_neg, add_comm] using
        (convexOn_exp.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab)
    exact he.sub (concaveOn_id convex_univ)
  have hP : P.IsConvexProgram := ⟨hobj_conv, isEmptyElim, fun _ ↦ convexOn_id convex_univ⟩
  have hsl : TauCeti.HasSlaterCondition {x : ℝ | ∀ i : Empty, P.eqCon i x = 0} P.ineqCon :=
    TauCeti.hasSlaterCondition_iff.2 ⟨-1, fun i ↦ i.elim, fun _ ↦ by norm_num [P]⟩
  have hfeas0 : P.IsFeasible 0 := ⟨isEmptyElim, fun _ ↦ by simp [P]⟩
  have hmin0 : IsMinOn P.obj P.feasibleSet 0 := fun x hx ↦ by
    have hx0 : x ≤ 0 := hx.2 0
    have hexp : 1 ≤ Real.exp (-x) := Real.one_le_exp (neg_nonneg.2 hx0)
    change Real.exp (-0) - 0 ≤ Real.exp (-x) - x
    rw [neg_zero, Real.exp_zero, sub_zero]; linarith
  have hco2 : Tendsto (P.exactPenalty 2) (cocompact ℝ) atTop := by
    have hlow : ∀ x : ℝ, |x| ≤ P.exactPenalty 2 x := fun x ↦ by
      simp only [ConvProgram.exactPenalty_apply, P, Fintype.sum_empty, mul_zero, add_zero,
        Fintype.sum_unique]
      rcases le_total x 0 with hx | hx
      · rw [max_eq_left hx, abs_of_nonpos hx]; linarith [Real.exp_pos (-x)]
      · rw [max_eq_right hx, abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    exact tendsto_atTop_mono hlow (tendsto_norm_cocompact_atTop (E := ℝ))
  have hnot : ¬ Tendsto (P.exactPenalty (1 / 2)) (cocompact ℝ) atTop := fun hco ↦ by
    obtain ⟨t, hval, ht4⟩ := (((hco.mono_left atTop_le_cocompact).eventually
      (eventually_ge_atTop (2 : ℝ))).and (eventually_ge_atTop (4 : ℝ))).exists
    have h0 : 0 ≤ t := by linarith
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    simp only [ConvProgram.exactPenalty_apply, P, Fintype.sum_empty, mul_zero, add_zero,
      Fintype.sum_unique, max_eq_right h0] at hval
    linarith
  exact ⟨P, hobj_smooth, hineq_smooth, hP, hsl, hfeas0, hmin0, hco2, hnot⟩

/-- Non-degenerate `Fin 2 → ℝ` positive witness with both an active equality constraint
`x 0 - x 1 = 0` and an active inequality constraint `x 0 + x 1 - 1 ≤ 0`: at `y = (1/2, 1/2)`,
Slater's condition holds at `0`, multipliers `lam = 1`, `mu = 2` witness Lagrangian saddle
optimality, and `y` is both the constrained minimizer and the strict global minimizer of
`exactPenalty P 3`. -/
theorem exists_nondegenerate_exactPenalty_witness_fin2 :
    ∃ (P : ConvProgram (Fin 2 → ℝ) (Fin 1) (Fin 1)) (y : Fin 2 → ℝ)
      (lam : Fin 1 → ℝ) (mu : Fin 1 → ℝ),
      P.IsConvexProgram ∧
      TauCeti.HasSlaterCondition {x : Fin 2 → ℝ | ∀ i, P.eqCon i x = 0} P.ineqCon ∧
      P.IsFeasible y ∧ IsMinOn P.obj P.feasibleSet y ∧
      (∀ j, 0 ≤ mu j) ∧ (∀ j, mu j * P.ineqCon j y = 0) ∧
      (∀ i, |lam i| < 3) ∧ (∀ j, mu j < 3) ∧
      IsMinOn (P.exactPenalty 3) Set.univ y ∧
      (∀ x ≠ y, P.exactPenalty 3 y < P.exactPenalty 3 x) := by
  let P : ConvProgram (Fin 2 → ℝ) (Fin 1) (Fin 1) :=
    ⟨fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 - 4 * x 0 - 2 * x 1, fun _ x ↦ x 0 - x 1,
      fun _ x ↦ x 0 + x 1 - 1⟩
  let y : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let lam : Fin 1 → ℝ := fun _ ↦ 1
  let mu : Fin 1 → ℝ := fun _ ↦ 2
  have hP : P.IsConvexProgram := ⟨⟨convex_univ, fun x _ y' _ a b ha hb hab ↦ by
      simp only [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [sq_nonneg (x 0 - y' 0), sq_nonneg (x 1 - y' 1), mul_nonneg ha hb]⟩,
    fun _ ↦ (Convex.convexOn_and_concaveOn_iff convex_univ).2 fun x _ y' _ a b _ _ hab ↦ by
      simp only [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith,
    fun _ ↦ ⟨convex_univ, fun x _ y' _ a b _ _ hab ↦ by
      simp only [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith⟩⟩
  have hsl : TauCeti.HasSlaterCondition {x : Fin 2 → ℝ | ∀ i, P.eqCon i x = 0} P.ineqCon :=
    TauCeti.hasSlaterCondition_iff.2 ⟨0, fun _ ↦ by simp [P], fun _ ↦ by norm_num [P]⟩
  have hfeas : P.IsFeasible y := ⟨fun _ ↦ by norm_num [P, y], fun _ ↦ by norm_num [P, y]⟩
  have hL_id : ∀ x : Fin 2 → ℝ,
      P.convLagrangian x lam mu = (x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2 - 5 / 2 := fun x ↦ by
    simp only [ConvProgram.convLagrangian_apply, P, lam, mu, Fintype.sum_unique]; ring
  have hminL : IsMinOn (fun x ↦ P.convLagrangian x lam mu) Set.univ y := fun x _ ↦ by
    change P.convLagrangian y lam mu ≤ P.convLagrangian x lam mu
    rw [hL_id y, hL_id x]; dsimp [y]; nlinarith [sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1 - 1 / 2)]
  have hx_sand : ∀ x, P.convLagrangian x lam mu ≤ P.exactPenalty 3 x := fun x ↦
    P.convLagrangian_le_exactPenalty (fun _ ↦ by norm_num [lam])
      (fun _ ↦ by norm_num [mu]) (fun _ ↦ by norm_num [mu]) x
  have hyE : P.exactPenalty 3 y = -5 / 2 := by
    rw [P.exactPenalty_eq_obj_of_isFeasible 3 hfeas]; norm_num [P, y]
  have hminE : IsMinOn (P.exactPenalty 3) Set.univ y := fun x _ ↦ by
    change P.exactPenalty 3 y ≤ P.exactPenalty 3 x
    have hLx := hx_sand x; rw [hL_id x] at hLx
    linarith [hyE, sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1 - 1 / 2)]
  have hstrict : ∀ x ≠ y, P.exactPenalty 3 y < P.exactPenalty 3 x := fun x hne ↦ by
    have hneq : x 0 ≠ 1 / 2 ∨ x 1 ≠ 1 / 2 := by
      by_contra h; push Not at h
      exact hne (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    have hpos : 0 < (x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2 := by
      rcases hneq with h0 | h1
      · linarith [sq_pos_iff.2 (sub_ne_zero.2 h0), sq_nonneg (x 1 - 1 / 2)]
      · linarith [sq_pos_iff.2 (sub_ne_zero.2 h1), sq_nonneg (x 0 - 1 / 2)]
    have hLx := hx_sand x; rw [hL_id x] at hLx; linarith [hyE]
  have hmin_obj : IsMinOn P.obj P.feasibleSet y :=
    ((P.isMinOn_exactPenalty_iff_of_saddle hfeas (fun _ ↦ by norm_num [mu])
      (fun _ ↦ by norm_num [P, y, mu]) hminL (fun _ ↦ by norm_num [lam])
      (fun _ ↦ by norm_num [mu]) y).1 hminE).2
  exact ⟨P, y, lam, mu, hP, hsl, hfeas, hmin_obj, fun _ ↦ by norm_num [mu],
    fun _ ↦ by norm_num [P, y, mu], fun _ ↦ by norm_num [lam],
    fun _ ↦ by norm_num [mu], hminE, hstrict⟩

end Papers.arxiv_1201_3593

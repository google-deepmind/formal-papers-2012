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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_1201_3593.PathAlgorithm

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Papers.arxiv_1201_3593.ExactPenalty

/-!
# Path System Map and Block Saddle-Point Jacobian Infrastructure

Path stationarity vector equation `pathSystemMap`, bidirectional equivalence with
`IsPathStationary`, block saddle-point Jacobian `pathJacobianMatrix`, nonsingularity under a
positive-definite Hessian and full row rank active Jacobian, and Fréchet/scalar differentiability
(`ContDiffAt` and `HasFDerivAt`) supporting Section 3 of Hua Zhou and Kenneth Lange, *Path
Following in the Exact Penalty Method of Convex Programming* (`arXiv:1201.3593`).

## Main declarations

* `Papers.arxiv_1201_3593.pathSystemMap`,
  `Papers.arxiv_1201_3593.isPathStationary_of_pathSystemMap_eq_zero`,
  `Papers.arxiv_1201_3593.isPathStationary_interior_of_pathSystemMap_eq_zero`,
  `Papers.arxiv_1201_3593.pathSystemMap_eq_zero_of_isPathStationary`
* `Papers.arxiv_1201_3593.pathHessianMatrix`, `Papers.arxiv_1201_3593.pathJacobianMatrix`,
  `Papers.arxiv_1201_3593.isUnit_pathJacobianMatrix_of_posDef_of_hasFullRowRank`,
  `Papers.arxiv_1201_3593.hasFullRowRank_activeJacMatrixOn_of_isUnit_pathJacobianMatrix`,
  `Papers.arxiv_1201_3593.pathStateEquiv`, `Papers.arxiv_1201_3593.matrixToPathCLM`,
  `Papers.arxiv_1201_3593.inverse_matrixToPathCLM_eq`
* `Papers.arxiv_1201_3593.hasDerivAt_pathSystemMap_rho`,
  `Papers.arxiv_1201_3593.hasFDerivAt_pathSystemMap_state`,
  `Papers.arxiv_1201_3593.contDiffAt_pathSystemMap`,
  `Papers.arxiv_1201_3593.hasFDerivAt_pathSystemMap`,
  `Papers.arxiv_1201_3593.fderiv_pathSystemMap_comp_inl`,
  `Papers.arxiv_1201_3593.fderiv_pathSystemMap_comp_inr`

## Source correspondence

Corresponds to `path-convprog.tex`, Section 3 (lines 295–301):
the stationarity system `0 = k(x, λ, ω, ρ)`, its block Jacobian `∂_{x,λ,ω} k` and `∂_ρ k`, and
the block-matrix nonsingularity criterion.

-/

@[expose] public section
noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators ContDiff Gradient InnerProductSpace

namespace Papers.arxiv_1201_3593

/-! ### 1. Path System Map and Stationarity Bridge -/

section PathSystemMap

variable {ι ιEq ιIneq : Type*} [Fintype ι]

/-- Active-set nonlinear stationarity and constraint system
`k(ρ, x, λ, ω) = (∇f(x) + ρ u_{N_E,P_E,P_I}(x) + ∑ λ_i ∇g_i(x) + ∑ ω_j ∇h_j(x), g_{Z_E}, h_{Z_I})`.
-/
def pathSystemMap (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ) :
    ℝ × (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)) →
      (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)) :=
  fun p ↦
    (gradient f p.2.1 + p.1 • inactiveGradSumOn N_E P_E P_I g h p.2.1 +
        ∑ i : ↥Z_E, p.2.2.1 i • gradient (g i.1) p.2.1 +
        ∑ j : ↥Z_I, p.2.2.2 j • gradient (h j.1) p.2.1,
      fun i : ↥Z_E ↦ g i.1 p.2.1,
      fun j : ↥Z_I ↦ h j.1 p.2.1)

/-- Definitional unfolding of `pathSystemMap`. -/
theorem pathSystemMap_def (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ) :
    pathSystemMap N_E Z_E P_E Z_I P_I f g h = fun p ↦
      (gradient f p.2.1 + p.1 • inactiveGradSumOn N_E P_E P_I g h p.2.1 +
          ∑ i : ↥Z_E, p.2.2.1 i • gradient (g i.1) p.2.1 +
          ∑ j : ↥Z_I, p.2.2.2 j • gradient (h j.1) p.2.1,
        fun i : ↥Z_E ↦ g i.1 p.2.1,
        fun j : ↥Z_I ↦ h j.1 p.2.1) := rfl

/-- Evaluation of `pathSystemMap` at `(ρ, x, lam, omega)`. -/
@[simp, grind =]
theorem pathSystemMap_apply (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ ι)
    (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    pathSystemMap N_E Z_E P_E Z_I P_I f g h (ρ, x, lam, omega) =
      (gradient f x + ρ • inactiveGradSumOn N_E P_E P_I g h x +
          ∑ i : ↥Z_E, lam i • gradient (g i.1) x +
          ∑ j : ↥Z_I, omega j • gradient (h j.1) x,
        fun i : ↥Z_E ↦ g i.1 x,
        fun j : ↥Z_I ↦ h j.1 x) := rfl

/-- Characterization of `pathSystemMap ... = 0`. -/
theorem pathSystemMap_eq_zero_iff (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ ι)
    (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    pathSystemMap N_E Z_E P_E Z_I P_I f g h (ρ, x, lam, omega) = 0 ↔
      (gradient f x + ρ • inactiveGradSumOn N_E P_E P_I g h x +
          ∑ i : ↥Z_E, lam i • gradient (g i.1) x +
          ∑ j : ↥Z_I, omega j • gradient (h j.1) x = 0) ∧
        (∀ i : ↥Z_E, g i.1 x = 0) ∧ (∀ j : ↥Z_I, h j.1 x = 0) := by
  simp only [pathSystemMap_apply, Prod.mk_eq_zero, funext_iff, Pi.zero_apply]

private lemma sum_eq_partition_inactive_add_active [Fintype ιEq] [Fintype ιIneq]
    [DecidableEq ιEq] [DecidableEq ιIneq]
    {N_E Z_E P_E : Finset ιEq} {N_I Z_I P_I : Finset ιIneq}
    (g : ιEq → EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (s : ιEq → ℝ) (t : ιIneq → ℝ)
    (hsN : ∀ i ∈ N_E, s i = -1) (hsP : ∀ i ∈ P_E, s i = 1)
    (htN : ∀ j ∈ N_I, t j = 0) (htP : ∀ j ∈ P_I, t j = 1)
    (hpartEq : Disjoint N_E Z_E ∧ Disjoint (N_E ∪ Z_E) P_E ∧ (N_E ∪ Z_E) ∪ P_E = Finset.univ)
    (hpartIn : Disjoint N_I Z_I ∧ Disjoint (N_I ∪ Z_I) P_I ∧ (N_I ∪ Z_I) ∪ P_I = Finset.univ) :
    ρ • (∑ i : ιEq, s i • gradient (g i) x) + ρ • (∑ j : ιIneq, t j • gradient (h j) x) =
      ρ • inactiveGradSumOn N_E P_E P_I g h x +
        (∑ i : ↥Z_E, (ρ * s i.1) • gradient (g i.1) x) +
        (∑ j : ↥Z_I, (ρ * t j.1) • gradient (h j.1) x) := by
  have hsplitEq : ρ • (∑ i : ιEq, s i • gradient (g i) x) =
      ρ • (-∑ i ∈ N_E, gradient (g i) x + ∑ i ∈ P_E, gradient (g i) x) +
        ∑ i : ↥Z_E, (ρ * s i.1) • gradient (g i.1) x := by
    have h1 : ∑ i ∈ N_E, s i • gradient (g i) x = -∑ i ∈ N_E, gradient (g i) x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hsN i hi, neg_one_smul]
    have h2 : ∑ i ∈ P_E, s i • gradient (g i) x = ∑ i ∈ P_E, gradient (g i) x :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hsP i hi, one_smul]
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
      rw [htN j hj, zero_smul]
    have h2 : ∑ j ∈ P_I, t j • gradient (h j) x = ∑ j ∈ P_I, gradient (h j) x :=
      Finset.sum_congr rfl fun j hj ↦ by rw [htP j hj, one_smul]
    have h3 : ρ • ∑ j ∈ Z_I, t j • gradient (h j) x =
        ∑ j : ↥Z_I, (ρ * t j.1) • gradient (h j.1) x := by
      rw [Finset.smul_sum]; simp_rw [smul_smul]
      exact (Finset.sum_attach Z_I fun j ↦ (ρ * t j) • gradient (h j) x).symm
    conv_lhs => rw [← hpartIn.2.2, Finset.sum_union hpartIn.2.1, Finset.sum_union hpartIn.1,
      h1, zero_add, h2, smul_add, h3]
    abel
  rw [hsplitEq, hsplitIn, inactiveGradSumOn_def]
  simp only [smul_add]
  abel

/-- **Bridge from `pathSystemMap ... = 0` to `IsPathStationary`**: given a root `(x, lam, omega)`
at `0 < ρ` with closed multiplier bounds `-ρ ≤ lam i ≤ ρ`, `0 ≤ omega j ≤ ρ` and strict inactive
signs on `N_E, P_E, N_I, P_I`, the scaled multipliers `s_i = lam_i / ρ`, `t_j = omega_j / ρ`
satisfy `IsPathStationary f g h ρ x s t`. -/
theorem isPathStationary_of_pathSystemMap_eq_zero [Fintype ιEq] [Fintype ιIneq]
    [DecidableEq ιEq] [DecidableEq ιIneq]
    {N_E Z_E P_E : Finset ιEq} {N_I Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ ι} {lam : ↥Z_E → ℝ} {omega : ↥Z_I → ℝ}
    (hpartEq : Disjoint N_E Z_E ∧ Disjoint (N_E ∪ Z_E) P_E ∧ (N_E ∪ Z_E) ∪ P_E = Finset.univ)
    (hpartIn : Disjoint N_I Z_I ∧ Disjoint (N_I ∪ Z_I) P_I ∧ (N_I ∪ Z_I) ∪ P_I = Finset.univ)
    (hNE : ∀ i ∈ N_E, g i x < 0) (hPE : ∀ i ∈ P_E, 0 < g i x)
    (hNI : ∀ j ∈ N_I, h j x < 0) (hPI : ∀ j ∈ P_I, 0 < h j x)
    (hlam : ∀ i : ↥Z_E, lam i ∈ Set.Icc (-ρ) ρ)
    (homega : ∀ j : ↥Z_I, omega j ∈ Set.Icc 0 ρ)
    (hk : pathSystemMap N_E Z_E P_E Z_I P_I f g h (ρ, x, lam, omega) = 0) :
    let s : ιEq → ℝ := fun i ↦
      if i ∈ N_E then -1 else if hi : i ∈ Z_E then lam ⟨i, hi⟩ / ρ else 1
    let t : ιIneq → ℝ := fun j ↦
      if j ∈ N_I then 0 else if hj : j ∈ Z_I then omega ⟨j, hj⟩ / ρ else 1
    IsPathStationary f g h ρ x s t := by
  classical
  intro s t
  rw [pathSystemMap_eq_zero_iff] at hk
  rcases hk with ⟨hstat, hgZ, hhZ⟩
  have hmemEq : ∀ i : ιEq, i ∈ N_E ∨ i ∈ Z_E ∨ i ∈ P_E := fun i ↦ by
    have hu : i ∈ (N_E ∪ Z_E) ∪ P_E := hpartEq.2.2 ▸ Finset.mem_univ i
    simpa only [Finset.mem_union, or_assoc] using hu
  have hmemIn : ∀ j : ιIneq, j ∈ N_I ∨ j ∈ Z_I ∨ j ∈ P_I := fun j ↦ by
    have hu : j ∈ (N_I ∪ Z_I) ∪ P_I := hpartIn.2.2 ▸ Finset.mem_univ j
    simpa only [Finset.mem_union, or_assoc] using hu
  have hsN_val : ∀ i ∈ N_E, s i = -1 := fun i hi ↦ by simp [s, hi]
  have hsZ_val : ∀ (i : ιEq) (hi : i ∈ Z_E), s i = lam ⟨i, hi⟩ / ρ := fun i hi ↦ by
    have hnotN : i ∉ N_E := Finset.disjoint_right.1 hpartEq.1 hi
    simp [s, hnotN, hi]
  have hsP_val : ∀ i ∈ P_E, s i = 1 := fun i hi ↦ by
    have hnot : i ∉ N_E ∪ Z_E := Finset.disjoint_right.1 hpartEq.2.1 hi
    rw [Finset.mem_union, not_or] at hnot
    simp [s, hnot.1, hnot.2]
  have htN_val : ∀ j ∈ N_I, t j = 0 := fun j hj ↦ by simp [t, hj]
  have htZ_val : ∀ (j : ιIneq) (hj : j ∈ Z_I), t j = omega ⟨j, hj⟩ / ρ := fun j hj ↦ by
    have hnotN : j ∉ N_I := Finset.disjoint_right.1 hpartIn.1 hj
    simp [t, hnotN, hj]
  have htP_val : ∀ j ∈ P_I, t j = 1 := fun j hj ↦ by
    have hnot : j ∉ N_I ∪ Z_I := Finset.disjoint_right.1 hpartIn.2.1 hj
    rw [Finset.mem_union, not_or] at hnot
    simp [t, hnot.1, hnot.2]
  refine (isPathStationary_iff f g h ρ x s t).2 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rcases hmemEq i with h1 | h2 | h3
    · exact hsN_val i h1
    · exact absurd (hgZ ⟨i, h2⟩) (ne_of_lt hi)
    · exact absurd (hPE i h3) (not_lt_of_gt hi)
  · intro i hi
    rcases hmemEq i with h1 | h2 | h3
    · exact absurd (hNE i h1) (by linarith)
    · rw [hsZ_val i h2]
      exact ⟨(le_div_iff₀ hρ).2 (by linarith [(hlam ⟨i, h2⟩).1]),
        (div_le_iff₀ hρ).2 (by linarith [(hlam ⟨i, h2⟩).2])⟩
    · exact absurd (hPE i h3) (by linarith)
  · intro i hi
    rcases hmemEq i with h1 | h2 | h3
    · exact absurd (hNE i h1) (not_lt_of_gt hi)
    · exact absurd (hgZ ⟨i, h2⟩) (ne_of_gt hi)
    · exact hsP_val i h3
  · intro j hj
    rcases hmemIn j with h1 | h2 | h3
    · exact htN_val j h1
    · exact absurd (hhZ ⟨j, h2⟩) (ne_of_lt hj)
    · exact absurd (hPI j h3) (not_lt_of_gt hj)
  · intro j hj
    rcases hmemIn j with h1 | h2 | h3
    · exact absurd (hNI j h1) (by linarith)
    · rw [htZ_val j h2]
      exact ⟨div_nonneg (homega ⟨j, h2⟩).1 hρ.le, (div_le_one hρ).2 (homega ⟨j, h2⟩).2⟩
    · exact absurd (hPI j h3) (by linarith)
  · intro j hj
    rcases hmemIn j with h1 | h2 | h3
    · exact absurd (hNI j h1) (not_lt_of_gt hj)
    · exact absurd (hhZ ⟨j, h2⟩) (ne_of_gt hj)
    · exact htP_val j h3
  · have hpart := sum_eq_partition_inactive_add_active g h ρ x s t hsN_val hsP_val
      htN_val htP_val hpartEq hpartIn
    have hlam' : ∀ i : ↥Z_E, ρ * s i.1 = lam i := fun i ↦ by
      rw [hsZ_val i.1 i.2, mul_div_cancel₀ _ hρ.ne']
    have homega' : ∀ j : ↥Z_I, ρ * t j.1 = omega j := fun j ↦ by
      rw [htZ_val j.1 j.2, mul_div_cancel₀ _ hρ.ne']
    simp_rw [hlam', homega'] at hpart
    rw [add_assoc (gradient f x), hpart]
    simpa only [← add_assoc] using hstat

/-- Strict interior variant of `isPathStationary_of_pathSystemMap_eq_zero`: when
`-ρ < lam i < ρ` and `0 < omega j < ρ`, the resulting multipliers lie in `(-1, 1)` on `Z_E` and
`(0, 1)` on `Z_I`, and the active/inactive index sets at `x` coincide with `(N_E, Z_E, P_E)` and
`(N_I, Z_I, P_I)`. -/
theorem isPathStationary_interior_of_pathSystemMap_eq_zero [Fintype ιEq] [Fintype ιIneq]
    [DecidableEq ιEq] [DecidableEq ιIneq]
    {N_E Z_E P_E : Finset ιEq} {N_I Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {x : EuclideanSpace ℝ ι} {lam : ↥Z_E → ℝ} {omega : ↥Z_I → ℝ}
    (hpartEq : Disjoint N_E Z_E ∧ Disjoint (N_E ∪ Z_E) P_E ∧ (N_E ∪ Z_E) ∪ P_E = Finset.univ)
    (hpartIn : Disjoint N_I Z_I ∧ Disjoint (N_I ∪ Z_I) P_I ∧ (N_I ∪ Z_I) ∪ P_I = Finset.univ)
    (hNE : ∀ i ∈ N_E, g i x < 0) (hPE : ∀ i ∈ P_E, 0 < g i x)
    (hNI : ∀ j ∈ N_I, h j x < 0) (hPI : ∀ j ∈ P_I, 0 < h j x)
    (hlam : ∀ i : ↥Z_E, lam i ∈ Set.Ioo (-ρ) ρ)
    (homega : ∀ j : ↥Z_I, omega j ∈ Set.Ioo 0 ρ)
    (hk : pathSystemMap N_E Z_E P_E Z_I P_I f g h (ρ, x, lam, omega) = 0) :
    let s : ιEq → ℝ := fun i ↦
      if i ∈ N_E then -1 else if hi : i ∈ Z_E then lam ⟨i, hi⟩ / ρ else 1
    let t : ιIneq → ℝ := fun j ↦
      if j ∈ N_I then 0 else if hj : j ∈ Z_I then omega ⟨j, hj⟩ / ρ else 1
    IsPathStationary f g h ρ x s t ∧
      (∀ i : ↥Z_E, s i.1 ∈ Set.Ioo (-1) 1) ∧
      (∀ j : ↥Z_I, t j.1 ∈ Set.Ioo 0 1) ∧
      negEqSet g x = N_E ∧ zeroEqSet g x = Z_E ∧ posEqSet g x = P_E ∧
      negIneqSet h x = N_I ∧ zeroIneqSet h x = Z_I ∧ posIneqSet h x = P_I := by
  intro s t
  have hstat := isPathStationary_of_pathSystemMap_eq_zero hρ hpartEq hpartIn hNE hPE hNI hPI
    (fun i ↦ Set.Ioo_subset_Icc_self (hlam i))
    (fun j ↦ Set.Ioo_subset_Icc_self (homega j)) hk
  rw [pathSystemMap_eq_zero_iff] at hk
  rcases hk with ⟨_, hgZ, hhZ⟩
  have hmemEq : ∀ i : ιEq, i ∈ N_E ∨ i ∈ Z_E ∨ i ∈ P_E := fun i ↦ by
    have hu : i ∈ (N_E ∪ Z_E) ∪ P_E := hpartEq.2.2 ▸ Finset.mem_univ i
    simpa only [Finset.mem_union, or_assoc] using hu
  have hmemIn : ∀ j : ιIneq, j ∈ N_I ∨ j ∈ Z_I ∨ j ∈ P_I := fun j ↦ by
    have hu : j ∈ (N_I ∪ Z_I) ∪ P_I := hpartIn.2.2 ▸ Finset.mem_univ j
    simpa only [Finset.mem_union, or_assoc] using hu
  refine ⟨hstat, fun i ↦ ?_, fun j ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hnotN : i.1 ∉ N_E := Finset.disjoint_right.1 hpartEq.1 i.2
    simp only [s, hnotN, ↓reduceIte, i.2, ↓reduceDIte]
    exact ⟨(lt_div_iff₀ hρ).2 (by linarith [(hlam i).1]),
      (div_lt_iff₀ hρ).2 (by linarith [(hlam i).2])⟩
  · have hnotN : j.1 ∉ N_I := Finset.disjoint_right.1 hpartIn.1 j.2
    simp only [t, hnotN, ↓reduceIte, j.2, ↓reduceDIte]
    exact ⟨div_pos (homega j).1 hρ, (div_lt_one hρ).2 (homega j).2⟩
  · ext i; rw [mem_negEqSet_iff]
    refine ⟨fun hi ↦ ?_, hNE i⟩
    rcases hmemEq i with h1 | h2 | h3
    · exact h1
    · exact absurd (hgZ ⟨i, h2⟩) (ne_of_lt hi)
    · exact absurd (hPE i h3) (not_lt_of_gt hi)
  · ext i; rw [mem_zeroEqSet_iff]
    refine ⟨fun hi ↦ ?_, fun hi ↦ hgZ ⟨i, hi⟩⟩
    rcases hmemEq i with h1 | h2 | h3
    · exact absurd (hNE i h1) (by linarith)
    · exact h2
    · exact absurd (hPE i h3) (by linarith)
  · ext i; rw [mem_posEqSet_iff]
    refine ⟨fun hi ↦ ?_, hPE i⟩
    rcases hmemEq i with h1 | h2 | h3
    · exact absurd (hNE i h1) (not_lt_of_gt hi)
    · exact absurd (hgZ ⟨i, h2⟩) (ne_of_gt hi)
    · exact h3
  · ext j; rw [mem_negIneqSet_iff]
    refine ⟨fun hj ↦ ?_, hNI j⟩
    rcases hmemIn j with h1 | h2 | h3
    · exact h1
    · exact absurd (hhZ ⟨j, h2⟩) (ne_of_lt hj)
    · exact absurd (hPI j h3) (not_lt_of_gt hj)
  · ext j; rw [mem_zeroIneqSet_iff]
    refine ⟨fun hj ↦ ?_, fun hj ↦ hhZ ⟨j, hj⟩⟩
    rcases hmemIn j with h1 | h2 | h3
    · exact absurd (hNI j h1) (by linarith)
    · exact h2
    · exact absurd (hPI j h3) (by linarith)
  · ext j; rw [mem_posIneqSet_iff]
    refine ⟨fun hj ↦ ?_, hPI j⟩
    rcases hmemIn j with h1 | h2 | h3
    · exact absurd (hNI j h1) (not_lt_of_gt hj)
    · exact absurd (hhZ ⟨j, h2⟩) (ne_of_gt hj)
    · exact h3

/-- **Bridge from `IsPathStationary` to `pathSystemMap ... = 0`**: at any stationary point
`(ρ, x, s, t)` partitioned by `(N_E, Z_E, P_E)` and `(N_I, Z_I, P_I)`, the rescaled multipliers
`λ_i = ρ s_i`, `ω_j = ρ t_j` annihilate `pathSystemMap`. -/
theorem pathSystemMap_eq_zero_of_isPathStationary [Fintype ιEq] [Fintype ιIneq]
    [DecidableEq ιEq] [DecidableEq ιIneq]
    {N_E Z_E P_E : Finset ιEq} {N_I Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ ι}
    {s : ιEq → ℝ} {t : ιIneq → ℝ}
    (hstat : IsPathStationary f g h ρ x s t)
    (hpartEq : Disjoint N_E Z_E ∧ Disjoint (N_E ∪ Z_E) P_E ∧ (N_E ∪ Z_E) ∪ P_E = Finset.univ)
    (hpartIn : Disjoint N_I Z_I ∧ Disjoint (N_I ∪ Z_I) P_I ∧ (N_I ∪ Z_I) ∪ P_I = Finset.univ)
    (hNE : ∀ i ∈ N_E, g i x < 0) (hZE : ∀ i ∈ Z_E, g i x = 0) (hPE : ∀ i ∈ P_E, 0 < g i x)
    (hNI : ∀ j ∈ N_I, h j x < 0) (hZI : ∀ j ∈ Z_I, h j x = 0) (hPI : ∀ j ∈ P_I, 0 < h j x) :
    pathSystemMap N_E Z_E P_E Z_I P_I f g h
      (ρ, x, fun i : ↥Z_E ↦ ρ * s i.1, fun j : ↥Z_I ↦ ρ * t j.1) = 0 := by
  rw [pathSystemMap_eq_zero_iff]
  rcases (isPathStationary_iff f g h ρ x s t).1 hstat with
    ⟨hsN, _, hsP, htN, _, htP, hgrad⟩
  refine ⟨?_, fun i ↦ hZE i.1 i.2, fun j ↦ hZI j.1 j.2⟩
  have hpart := sum_eq_partition_inactive_add_active g h ρ x s t
    (fun i hi ↦ hsN i (hNE i hi)) (fun i hi ↦ hsP i (hPE i hi))
    (fun j hj ↦ htN j (hNI j hj)) (fun j hj ↦ htP j (hPI j hj))
    hpartEq hpartIn
  rw [add_assoc (gradient f x), hpart] at hgrad
  simpa only [add_assoc] using hgrad

end PathSystemMap

/-! ### 2. Jacobian Blocks, Fréchet Derivatives, and Saddle-Point Invertibility -/

section JacobianBlocks

/-- Upper-left Hessian block
`H(x, λ, ω, ρ) = ∇²f(x) + ρ ∑_{j ∈ P_I} ∇²h_j(x) + ∑_{j ∈ Z_I} ω_j ∇²h_j(x)`
of the path-system Jacobian (assuming affine equality constraints `g_i`). -/
noncomputable def pathHessianMatrix {ι ιIneq : Type*} [DecidableEq ι]
    (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (omega : ↥Z_I → ℝ) : Matrix ι ι ℝ :=
  Optimization.hessianMatrix f x + ρ • ∑ j ∈ P_I, Optimization.hessianMatrix (h j) x +
    ∑ j : ↥Z_I, omega j • Optimization.hessianMatrix (h j.1) x

/-- Definitional unfolding of `pathHessianMatrix`. -/
theorem pathHessianMatrix_def {ι ιIneq : Type*} [DecidableEq ι] (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (omega : ↥Z_I → ℝ) :
    pathHessianMatrix Z_I P_I f h ρ x omega =
      Optimization.hessianMatrix f x + ρ • ∑ j ∈ P_I, Optimization.hessianMatrix (h j) x +
        ∑ j : ↥Z_I, omega j • Optimization.hessianMatrix (h j.1) x := rfl

/-- Entrywise evaluation of `pathHessianMatrix`. -/
@[simp, grind =]
theorem pathHessianMatrix_apply {ι ιIneq : Type*} [DecidableEq ι] (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (omega : ↥Z_I → ℝ) (k l : ι) :
    pathHessianMatrix Z_I P_I f h ρ x omega k l =
      Optimization.hessianMatrix f x k l +
        ρ * ∑ j ∈ P_I, Optimization.hessianMatrix (h j) x k l +
        ∑ j : ↥Z_I, omega j * Optimization.hessianMatrix (h j.1) x k l := by
  simp only [pathHessianMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]

/-- Symmetry of `pathHessianMatrix` under $C^2$ regularity of `f` and `h_j` at `x`. -/
theorem isSymm_pathHessianMatrix {ι ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {h : ιIneq → EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (ρ : ℝ) (omega : ↥Z_I → ℝ) :
    (pathHessianMatrix Z_I P_I f h ρ x omega).IsSymm := by
  rw [pathHessianMatrix_def]
  refine ((Optimization.hessianMatrix_isSymm hf).add ?_).add ?_
  · rw [Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_sum]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ (Optimization.hessianMatrix_isSymm (hh j)).eq
  · rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.transpose_smul, (Optimization.hessianMatrix_isSymm (hh j.1)).eq]

/-- Block saddle-point Jacobian `∂_{x,λ,ω} k(x, λ, ω, ρ)` packaged via
`Matrix.stabilizedSaddleMatrix` with `S = 0`. -/
noncomputable def pathJacobianMatrix {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    (Z_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (omega : ↥Z_I → ℝ) :
    Matrix (ι ⊕ (↥Z_E ⊕ ↥Z_I)) (ι ⊕ (↥Z_E ⊕ ↥Z_I)) ℝ :=
  Matrix.stabilizedSaddleMatrix
    (pathHessianMatrix Z_I P_I f h ρ x omega)
    (activeJacMatrixOn Z_E Z_I g h x)
    0

/-- Definitional unfolding of `pathJacobianMatrix`. -/
theorem pathJacobianMatrix_def {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    (Z_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (omega : ↥Z_I → ℝ) :
    pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega =
      Matrix.stabilizedSaddleMatrix
        (pathHessianMatrix Z_I P_I f h ρ x omega)
        (activeJacMatrixOn Z_E Z_I g h x)
        0 := rfl

/-- Symmetry of `pathJacobianMatrix` under $C^2$ regularity at `x`. -/
theorem isSymm_pathJacobianMatrix {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    {Z_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (ρ : ℝ) (omega : ↥Z_I → ℝ) :
    (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega).IsSymm :=
  Matrix.isSymm_stabilizedSaddleMatrix
    (isSymm_pathHessianMatrix hf hh ρ omega) Matrix.isSymm_zero _

/-- **Nonsingularity of `pathJacobianMatrix`**: whenever the upper-left Hessian block is positive
definite and the active constraint Jacobian `U_Z(x)` has full row rank, `pathJacobianMatrix` is
invertible (`IsUnit`). -/
theorem isUnit_pathJacobianMatrix_of_posDef_of_hasFullRowRank
    {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    {Z_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ ι} {omega : ↥Z_I → ℝ}
    (hH : (pathHessianMatrix Z_I P_I f h ρ x omega).PosDef)
    (hU : (activeJacMatrixOn Z_E Z_I g h x).HasFullRowRank) :
    IsUnit (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega) :=
  Matrix.isUnit_stabilizedSaddleMatrix_of_hasFullRowRank hH Matrix.PosSemidef.zero hU

/-- Invertibility equivalence for `pathJacobianMatrix` when the upper-left block is `PosDef`. -/
theorem isUnit_pathJacobianMatrix_iff_of_posDef
    {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    {Z_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ ι} {omega : ↥Z_I → ℝ}
    (hH : (pathHessianMatrix Z_I P_I f h ρ x omega).PosDef) :
    IsUnit (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega) ↔
      (activeJacMatrixOn Z_E Z_I g h x).HasFullRowRank :=
  Matrix.isUnit_stabilizedSaddleMatrix_zero_iff hH

/-- Any invertible saddle-point matrix `stabilizedSaddleMatrix H B 0` forces `B` to have full row
rank over `ℝ`. -/
theorem hasFullRowRank_of_isUnit_stabilizedSaddleMatrix_zero {ι m : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype m] [DecidableEq m] {H : Matrix ι ι ℝ} {B : Matrix m ι ℝ}
    (hM : IsUnit (Matrix.stabilizedSaddleMatrix H B 0)) : B.HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  intro q₁ q₂ hq
  have hsub : Bᵀ *ᵥ (q₁ - q₂) = 0 := by rw [Matrix.mulVec_sub, hq, sub_self]
  have hMsub : Matrix.stabilizedSaddleMatrix H B 0 *ᵥ Sum.elim (0 : ι → ℝ) (q₁ - q₂) = 0 := by
    rw [Matrix.stabilizedSaddleMatrix_mulVec_sumElim, Matrix.mulVec_zero, hsub, zero_add,
      Matrix.zero_mulVec, sub_zero]
    ext (i | j) <;> simp [Matrix.mulVec_zero]
  obtain ⟨u, hu⟩ := hM
  have hinj : Sum.elim (0 : ι → ℝ) (q₁ - q₂) = 0 := by
    have h1 := congrArg ((↑u⁻¹ : Matrix (ι ⊕ m) (ι ⊕ m) ℝ) *ᵥ ·) hMsub
    rw [Matrix.mulVec_mulVec, ← hu, Units.inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  exact sub_eq_zero.1 (funext fun j ↦ congr_fun hinj (Sum.inr j))

/-- Invertibility of `pathJacobianMatrix` implies `activeJacMatrixOn` has full row rank. -/
theorem hasFullRowRank_activeJacMatrixOn_of_isUnit_pathJacobianMatrix
    {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    {Z_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ ι} {omega : ↥Z_I → ℝ}
    (hJ : IsUnit (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega)) :
    (activeJacMatrixOn Z_E Z_I g h x).HasFullRowRank :=
  hasFullRowRank_of_isUnit_stabilizedSaddleMatrix_zero hJ

/-- Canonical continuous linear equivalence between the path state space
`EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)` and block vectors `ι ⊕ (↥Z_E ⊕ ↥Z_I) → ℝ`. -/
noncomputable def pathStateEquiv (ι : Type*) {ιEq ιIneq : Type*}
    (Z_E : Finset ιEq) (Z_I : Finset ιIneq) :
    (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)) ≃L[ℝ] (ι ⊕ (↥Z_E ⊕ ↥Z_I) → ℝ) where
  toFun w := Sum.elim w.1.ofLp (Sum.elim w.2.1 w.2.2)
  invFun z := (WithLp.toLp 2 (fun i ↦ z (Sum.inl i)),
    fun i ↦ z (Sum.inr (Sum.inl i)), fun j ↦ z (Sum.inr (Sum.inr j)))
  map_add' x y := by ext (i | (i | j)) <;> rfl
  map_smul' c x := by ext (i | (i | j)) <;> rfl
  left_inv x := by ext <;> rfl
  right_inv z := by ext (i | (i | j)) <;> rfl
  continuous_toFun := continuous_pi fun k ↦ match k with
    | Sum.inl i => ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_fst)
    | Sum.inr (Sum.inl i) => ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    | Sum.inr (Sum.inr j) => ((continuous_apply j).comp (continuous_snd.comp continuous_snd))
  continuous_invFun :=
    ((PiLp.continuous_toLp 2 (fun _ ↦ ℝ)).comp (continuous_pi fun i ↦ continuous_apply _)).prodMk
      ((continuous_pi fun i ↦ continuous_apply _).prodMk
        (continuous_pi fun j ↦ continuous_apply _))

@[simp]
theorem pathStateEquiv_apply {ι ιEq ιIneq : Type*}
    (Z_E : Finset ιEq) (Z_I : Finset ιIneq)
    (x : EuclideanSpace ℝ ι) (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    pathStateEquiv ι Z_E Z_I (x, lam, omega) = Sum.elim x.ofLp (Sum.elim lam omega) := rfl

@[simp]
theorem pathStateEquiv_symm_apply {ι ιEq ιIneq : Type*}
    (Z_E : Finset ιEq) (Z_I : Finset ιIneq) (z : ι ⊕ (↥Z_E ⊕ ↥Z_I) → ℝ) :
    (pathStateEquiv ι Z_E Z_I).symm z =
      (WithLp.toLp 2 (fun i ↦ z (Sum.inl i)),
        fun i ↦ z (Sum.inr (Sum.inl i)), fun j ↦ z (Sum.inr (Sum.inr j))) := rfl

/-- Continuous linear map on `EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)` represented by a
block matrix `M : Matrix (ι ⊕ (↥Z_E ⊕ ↥Z_I)) (ι ⊕ (↥Z_E ⊕ ↥Z_I)) ℝ`. -/
noncomputable def matrixToPathCLM {ι ιEq ιIneq : Type*} [Fintype ι]
    (Z_E : Finset ιEq) (Z_I : Finset ιIneq)
    (M : Matrix (ι ⊕ (↥Z_E ⊕ ↥Z_I)) (ι ⊕ (↥Z_E ⊕ ↥Z_I)) ℝ) :
    (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)) →L[ℝ]
      (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)) :=
  (pathStateEquiv ι Z_E Z_I).symm.toContinuousLinearMap.comp
    ((M.mulVecLin.toContinuousLinearMap).comp (pathStateEquiv ι Z_E Z_I).toContinuousLinearMap)

@[simp]
theorem matrixToPathCLM_apply {ι ιEq ιIneq : Type*} [Fintype ι]
    (Z_E : Finset ιEq) (Z_I : Finset ιIneq)
    (M : Matrix (ι ⊕ (↥Z_E ⊕ ↥Z_I)) (ι ⊕ (↥Z_E ⊕ ↥Z_I)) ℝ)
    (w : EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)) :
    matrixToPathCLM Z_E Z_I M w =
      (pathStateEquiv ι Z_E Z_I).symm (M *ᵥ pathStateEquiv ι Z_E Z_I w) := rfl

/-- If `M` is an invertible matrix, then `matrixToPathCLM Z_E Z_I M` is invertible with
inverse `matrixToPathCLM Z_E Z_I M⁻¹`. -/
theorem isInvertible_matrixToPathCLM_of_isUnit {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ιEq] [DecidableEq ιIneq] {Z_E : Finset ιEq} {Z_I : Finset ιIneq}
    {M : Matrix (ι ⊕ (↥Z_E ⊕ ↥Z_I)) (ι ⊕ (↥Z_E ⊕ ↥Z_I)) ℝ} (hM : IsUnit M) :
    (matrixToPathCLM Z_E Z_I M).IsInvertible := by
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).1 hM)
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).1 hM)
  let e : (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)) ≃L[ℝ]
      (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)) :=
    { toLinearMap := (matrixToPathCLM Z_E Z_I M).toLinearMap
      invFun := matrixToPathCLM Z_E Z_I M⁻¹
      left_inv := fun w ↦ by
        change matrixToPathCLM Z_E Z_I M⁻¹ (matrixToPathCLM Z_E Z_I M w) = w
        rw [matrixToPathCLM_apply, matrixToPathCLM_apply,
          ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hinv,
          Matrix.one_mulVec, ContinuousLinearEquiv.symm_apply_apply]
      right_inv := fun w ↦ by
        change matrixToPathCLM Z_E Z_I M (matrixToPathCLM Z_E Z_I M⁻¹ w) = w
        rw [matrixToPathCLM_apply, matrixToPathCLM_apply,
          ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hmul,
          Matrix.one_mulVec, ContinuousLinearEquiv.symm_apply_apply]
      continuous_toFun := (matrixToPathCLM Z_E Z_I M).continuous
      continuous_invFun := (matrixToPathCLM Z_E Z_I M⁻¹).continuous }
  exact ⟨e, rfl⟩

/-- The inverse of `matrixToPathCLM Z_E Z_I M` equals `matrixToPathCLM Z_E Z_I M⁻¹` when `M` is
a unit. -/
theorem inverse_matrixToPathCLM_eq {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq ιEq] [DecidableEq ιIneq] {Z_E : Finset ιEq} {Z_I : Finset ιIneq}
    {M : Matrix (ι ⊕ (↥Z_E ⊕ ↥Z_I)) (ι ⊕ (↥Z_E ⊕ ↥Z_I)) ℝ} (hM : IsUnit M) :
    (matrixToPathCLM Z_E Z_I M).inverse = matrixToPathCLM Z_E Z_I M⁻¹ := by
  obtain ⟨e, he⟩ := isInvertible_matrixToPathCLM_of_isUnit hM
  have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det _).1 hM)
  have he_coe : ∀ v, e v = matrixToPathCLM Z_E Z_I M v :=
    fun v ↦ congrArg (fun f : _ →L[ℝ] _ ↦ f v) he
  refine ContinuousLinearMap.ext fun w ↦ ?_
  calc (matrixToPathCLM Z_E Z_I M).inverse w
      = e.symm w := by rw [← he, ContinuousLinearMap.inverse_equiv]; rfl
    _ = matrixToPathCLM Z_E Z_I M⁻¹ w := by
        apply e.injective
        rw [e.apply_symm_apply, he_coe, matrixToPathCLM_apply, matrixToPathCLM_apply,
          ContinuousLinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, hmul,
          Matrix.one_mulVec, ContinuousLinearEquiv.symm_apply_apply]

/-- When `φ` is `C^2` at `x`, `gradient φ` is `C^1` at `x`. -/
lemma contDiffAt_gradient_of_contDiffAt {ι : Type*} [Fintype ι]
    {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hφ : ContDiffAt ℝ 2 φ x) :
    ContDiffAt ℝ 1 (gradient φ) x := by
  have hgrad : gradient φ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap ∘
        fderiv ℝ φ := by
    ext y; rfl
  rw [hgrad]
  have hlin : ContDiff ℝ 1
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap) :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearMap.contDiff
      (𝕜 := ℝ) (n := (ω : ℕ∞ω))).of_le le_top
  exact hlin.contDiffAt.comp x (hφ.fderiv_right (m := 1) (by norm_num))

/-- When `φ` is `C^2` at `x`, `gradient φ` is Fréchet differentiable at `x`. -/
lemma hasFDerivAt_gradient_of_contDiffAt {ι : Type*} [Fintype ι]
    {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hφ : ContDiffAt ℝ 2 φ x) :
    HasFDerivAt (gradient φ) (fderiv ℝ (gradient φ) x) x :=
  ((contDiffAt_gradient_of_contDiffAt hφ).differentiableAt one_ne_zero).hasFDerivAt

/-- Action of `fderiv ℝ (gradient φ) x` on `v` equals `Optimization.hessianMatrix φ x *ᵥ v.ofLp`. -/
lemma fderiv_gradient_ofLp_eq_hessianMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hφ : ContDiffAt ℝ 2 φ x)
    (v : EuclideanSpace ℝ ι) :
    (fderiv ℝ (gradient φ) x v).ofLp = Optimization.hessianMatrix φ x *ᵥ v.ofLp := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hsymm : (Optimization.hessianMatrix φ x).IsSymm := Optimization.hessianMatrix_isSymm hφ
  have hsum : ∑ j : ι, v.ofLp j • EuclideanSpace.single j (1 : ℝ) = v := by
    ext l; simp [Pi.single_apply]
  ext k
  conv_lhs => rw [← hsum]
  rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ← Optimization.hessianMatrix_eq_fderiv_gradient hdiff j k]
  have hjk := congr_fun (congr_fun hsymm.eq k) j
  rw [Matrix.transpose_apply] at hjk
  rw [hjk, mul_comm]

/-- Partial Fréchet/scalar derivative `∂_ρ k` of `pathSystemMap` in `ρ`:
`∂_ρ k(ρ, x, λ, ω) = (u_{N_E, P_E, P_I}(x), 0, 0)`. -/
theorem hasDerivAt_pathSystemMap_rho {ι ιEq ιIneq : Type*} [Fintype ι]
    (N_E Z_E P_E : Finset ιEq) (Z_I P_I : Finset ιIneq)
    (f : EuclideanSpace ℝ ι → ℝ) (g : ιEq → EuclideanSpace ℝ ι → ℝ)
    (h : ιIneq → EuclideanSpace ℝ ι → ℝ)
    (ρ : ℝ) (x : EuclideanSpace ℝ ι) (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    HasDerivAt (fun r ↦ pathSystemMap N_E Z_E P_E Z_I P_I f g h (r, x, lam, omega))
      (inactiveGradSumOn N_E P_E P_I g h x, 0, 0) ρ := by
  have h1 : HasDerivAt (fun r : ℝ ↦
      gradient f x + r • inactiveGradSumOn N_E P_E P_I g h x +
        ∑ i : ↥Z_E, lam i • gradient (g i.1) x +
        ∑ j : ↥Z_I, omega j • gradient (h j.1) x)
      (inactiveGradSumOn N_E P_E P_I g h x) ρ := by
    have hs := ((hasDerivAt_id' ρ).smul_const (inactiveGradSumOn N_E P_E P_I g h x)).const_add
      (gradient f x)
    simpa only [one_smul] using ((hs.add_const _).add_const _)
  have h2 : HasDerivAt (fun _ : ℝ ↦ fun i : ↥Z_E ↦ g i.1 x) (0 : ↥Z_E → ℝ) ρ :=
    hasDerivAt_const ρ _
  have h3 : HasDerivAt (fun _ : ℝ ↦ fun j : ↥Z_I ↦ h j.1 x) (0 : ↥Z_I → ℝ) ρ :=
    hasDerivAt_const ρ _
  exact h1.prodMk (h2.prodMk h3)

/-- State Fréchet derivative `∂_{x,λ,ω} k` of `pathSystemMap` at `(x, λ, ω)` when `f` and `h_j`
are $C^2$ at `x` and the equality constraints `g_i` are affine. -/
theorem hasFDerivAt_pathSystemMap_state {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    {N_E Z_E P_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    HasFDerivAt (fun w ↦ pathSystemMap N_E Z_E P_E Z_I P_I f g h (ρ, w))
      (matrixToPathCLM Z_E Z_I (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega))
      (x, lam, omega) := by
  classical
  let W := EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)
  let pX : W →L[ℝ] EuclideanSpace ℝ ι := ContinuousLinearMap.fst ℝ _ _
  let pL : W →L[ℝ] (↥Z_E → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let pW : W →L[ℝ] (↥Z_I → ℝ) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  have hpX : HasFDerivAt (fun w : W ↦ w.1) pX (x, lam, omega) := hasFDerivAt_fst
  have hpL : HasFDerivAt (fun w : W ↦ w.2.1) pL (x, lam, omega) :=
    hasFDerivAt_fst.comp _ hasFDerivAt_snd
  have hpW : HasFDerivAt (fun w : W ↦ w.2.2) pW (x, lam, omega) :=
    hasFDerivAt_snd.comp _ hasFDerivAt_snd
  have hg_grad_const : ∀ i y, gradient (g i) y = gradient (g i) x := fun i y ↦
    gradient_eq_of_affine (hg_conv i) (hg_conc i) (hg_diff i) y
  have hdf0 : HasFDerivAt (gradient f) (fderiv ℝ (gradient f) x) x :=
    hasFDerivAt_gradient_of_contDiffAt hf
  have hdf : HasFDerivAt (fun w : W ↦ gradient f w.1)
      ((fderiv ℝ (gradient f) x).comp pX) (x, lam, omega) :=
    HasFDerivAt.comp (g := gradient f) (f := fun w : W ↦ w.1) (x, lam, omega) hdf0 hpX
  have hdu : HasFDerivAt (fun w : W ↦ ρ • inactiveGradSumOn N_E P_E P_I g h w.1)
      (ρ • ∑ j ∈ P_I, (fderiv ℝ (gradient (h j)) x).comp pX) (x, lam, omega) := by
    have hcongr : (fun w : W ↦ ρ • inactiveGradSumOn N_E P_E P_I g h w.1) =
        fun w : W ↦ ρ • (-∑ i ∈ N_E, gradient (g i) x + ∑ i ∈ P_E, gradient (g i) x +
          ∑ j ∈ P_I, gradient (h j) w.1) := by
      funext w
      simp only [inactiveGradSumOn_def, hg_grad_const]
    rw [hcongr]
    have hsum : HasFDerivAt (fun w : W ↦ ∑ j ∈ P_I, gradient (h j) w.1)
        (∑ j ∈ P_I, (fderiv ℝ (gradient (h j)) x).comp pX) (x, lam, omega) :=
      HasFDerivAt.fun_sum fun j _ ↦ by
        have hdj : HasFDerivAt (gradient (h j)) (fderiv ℝ (gradient (h j)) x) x :=
          hasFDerivAt_gradient_of_contDiffAt (hh j)
        exact HasFDerivAt.comp (g := gradient (h j)) (f := fun w : W ↦ w.1)
          (x, lam, omega) hdj hpX
    exact (hsum.const_add _).const_smul ρ
  have hdZE : HasFDerivAt (fun w : W ↦ ∑ i : ↥Z_E, w.2.1 i • gradient (g i.1) w.1)
      (∑ i : ↥Z_E, ((ContinuousLinearMap.proj i).comp pL).smulRight (gradient (g i.1) x))
      (x, lam, omega) := by
    have hcongr : (fun w : W ↦ ∑ i : ↥Z_E, w.2.1 i • gradient (g i.1) w.1) =
        fun w : W ↦ ∑ i : ↥Z_E, w.2.1 i • gradient (g i.1) x := by
      funext w; exact Finset.sum_congr rfl fun i _ ↦ by rw [hg_grad_const i.1 w.1]
    rw [hcongr]
    exact HasFDerivAt.fun_sum fun i _ ↦
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥Z_E ↦ ℝ) i).hasFDerivAt.comp
        (x, lam, omega) hpL).smul_const (gradient (g i.1) x))
  have hdZI : HasFDerivAt (fun w : W ↦ ∑ j : ↥Z_I, w.2.2 j • gradient (h j.1) w.1)
      (∑ j : ↥Z_I, (omega j • ((fderiv ℝ (gradient (h j.1)) x).comp pX) +
        ((ContinuousLinearMap.proj j).comp pW).smulRight (gradient (h j.1) x)))
      (x, lam, omega) :=
    HasFDerivAt.fun_sum fun j _ ↦ by
      have hdj : HasFDerivAt (gradient (h j.1)) (fderiv ℝ (gradient (h j.1)) x) x :=
        hasFDerivAt_gradient_of_contDiffAt (hh j.1)
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥Z_I ↦ ℝ) j).hasFDerivAt.comp
        (x, lam, omega) hpW).fun_smul
        (HasFDerivAt.comp (g := gradient (h j.1)) (f := fun w : W ↦ w.1) (x, lam, omega) hdj hpX)
  have h1 := ((hdf.fun_add hdu).fun_add hdZE).fun_add hdZI
  have h2 : HasFDerivAt (fun w : W ↦ fun i : ↥Z_E ↦ g i.1 w.1)
      (ContinuousLinearMap.pi fun i : ↥Z_E ↦ (fderiv ℝ (g i.1) x).comp pX) (x, lam, omega) :=
    hasFDerivAt_pi.2 fun i ↦ (hg_diff i.1).hasFDerivAt.comp (x, lam, omega) hpX
  have h3 : HasFDerivAt (fun w : W ↦ fun j : ↥Z_I ↦ h j.1 w.1)
      (ContinuousLinearMap.pi fun j : ↥Z_I ↦ (fderiv ℝ (h j.1) x).comp pX) (x, lam, omega) :=
    hasFDerivAt_pi.2 fun j ↦ ((hh j.1).differentiableAt (by norm_num)).hasFDerivAt.comp
      (x, lam, omega) hpX
  refine (h1.prodMk (h2.prodMk h3)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rcases w with ⟨dx, dlam, domega⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext k
    have hmul : (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega *ᵥ
        Sum.elim dx.ofLp (Sum.elim dlam domega)) (Sum.inl k) =
        (pathHessianMatrix Z_I P_I f h ρ x omega *ᵥ dx.ofLp +
          (activeJacMatrixOn Z_E Z_I g h x)ᵀ *ᵥ Sum.elim dlam domega) k := by
      rw [pathJacobianMatrix_def, Matrix.stabilizedSaddleMatrix_mulVec_sumElim]; rfl
    rw [ContinuousLinearMap.prod_apply, matrixToPathCLM_apply, pathStateEquiv_apply,
      pathStateEquiv_symm_apply]
    dsimp only
    have hX : (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) ((↥Z_E → ℝ) × (↥Z_I → ℝ)))
        (dx, dlam, domega) = dx := rfl
    have hL : (ContinuousLinearMap.fst ℝ (↥Z_E → ℝ) (↥Z_I → ℝ))
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) ((↥Z_E → ℝ) × (↥Z_I → ℝ)))
          (dx, dlam, domega)) = dlam := rfl
    have hW : (ContinuousLinearMap.snd ℝ (↥Z_E → ℝ) (↥Z_I → ℝ))
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) ((↥Z_E → ℝ) × (↥Z_I → ℝ)))
          (dx, dlam, domega)) = domega := rfl
    rw [hmul, pathHessianMatrix_def]
    simp only [add_apply, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, pX, pL, pW,
      hX, hL, hW, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, fderiv_gradient_ofLp_eq_hessianMatrix_mulVec hf,
      fun j ↦ fderiv_gradient_ofLp_eq_hessianMatrix_mulVec (hh j),
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.mulVec_transpose,
      Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      activeJacMatrixOn_inl, activeJacMatrixOn_inr, Finset.sum_add_distrib, Finset.mul_sum]
    abel
  · ext i
    have hmul : (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega *ᵥ
        Sum.elim dx.ofLp (Sum.elim dlam domega)) (Sum.inr (Sum.inl i)) =
        (activeJacMatrixOn Z_E Z_I g h x *ᵥ dx.ofLp) (Sum.inl i) := by
      rw [pathJacobianMatrix_def, Matrix.stabilizedSaddleMatrix_mulVec_sumElim]
      simp only [Matrix.zero_mulVec, sub_zero, Sum.elim_inr]
    change (fderiv ℝ (g i.1) x) dx =
      (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega *ᵥ
        Sum.elim dx.ofLp (Sum.elim dlam domega)) (Sum.inr (Sum.inl i))
    rw [hmul, ← toDual_gradient (𝕜 := ℝ) (f := g i.1) (x := x),
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simp only [Matrix.mulVec, dotProduct, activeJacMatrixOn_inl,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  · ext j
    have hmul : (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega *ᵥ
        Sum.elim dx.ofLp (Sum.elim dlam domega)) (Sum.inr (Sum.inr j)) =
        (activeJacMatrixOn Z_E Z_I g h x *ᵥ dx.ofLp) (Sum.inr j) := by
      rw [pathJacobianMatrix_def, Matrix.stabilizedSaddleMatrix_mulVec_sumElim]
      simp only [Matrix.zero_mulVec, sub_zero, Sum.elim_inr]
    change (fderiv ℝ (h j.1) x) dx =
      (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega *ᵥ
        Sum.elim dx.ofLp (Sum.elim dlam domega)) (Sum.inr (Sum.inr j))
    rw [hmul, ← toDual_gradient (𝕜 := ℝ) (f := h j.1) (x := x),
      InnerProductSpace.toDual_apply_apply, real_inner_comm]
    simp only [Matrix.mulVec, dotProduct, activeJacMatrixOn_inr,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Joint $C^1$ regularity of `pathSystemMap` at `(ρ, x, λ, ω)` when `f` and `h_j` are $C^2$
at `x` and `g_i` are affine. -/
theorem contDiffAt_pathSystemMap {ι ιEq ιIneq : Type*} [Fintype ι]
    {N_E Z_E P_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    ContDiffAt ℝ 1 (pathSystemMap N_E Z_E P_E Z_I P_I f g h) (ρ, x, lam, omega) := by
  let S := ℝ × (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ))
  let pR : S → ℝ := Prod.fst
  let pX : S → EuclideanSpace ℝ ι := fun p ↦ p.2.1
  let pL : S → (↥Z_E → ℝ) := fun p ↦ p.2.2.1
  let pW : S → (↥Z_I → ℝ) := fun p ↦ p.2.2.2
  have hpR : ContDiffAt ℝ 1 pR (ρ, x, lam, omega) := contDiffAt_fst
  have hpX : ContDiffAt ℝ 1 pX (ρ, x, lam, omega) :=
    ContDiffAt.comp (ρ, x, lam, omega) contDiffAt_fst contDiffAt_snd
  have hpL : ContDiffAt ℝ 1 pL (ρ, x, lam, omega) :=
    ContDiffAt.comp (ρ, x, lam, omega) contDiffAt_fst
      (ContDiffAt.comp (ρ, x, lam, omega) contDiffAt_snd contDiffAt_snd)
  have hpW : ContDiffAt ℝ 1 pW (ρ, x, lam, omega) :=
    ContDiffAt.comp (ρ, x, lam, omega) contDiffAt_snd
      (ContDiffAt.comp (ρ, x, lam, omega) contDiffAt_snd contDiffAt_snd)
  have hg_cont : ∀ i, ContDiff ℝ (ω : ℕ∞ω) (g i) := fun i ↦
    (affine_regularity_of_differentiableAt (hg_conv i) (hg_conc i) (hg_diff i)).1
  have hg_grad_const : ∀ i y, gradient (g i) y = gradient (g i) x := fun i y ↦
    gradient_eq_of_affine (hg_conv i) (hg_conc i) (hg_diff i) y
  have hgf : ContDiffAt ℝ 1 (fun p : S ↦ gradient f (pX p)) (ρ, x, lam, omega) :=
    ContDiffAt.comp (g := gradient f) (f := pX) (ρ, x, lam, omega)
      (contDiffAt_gradient_of_contDiffAt hf) hpX
  have hgu : ContDiffAt ℝ 1 (fun p : S ↦ pR p • inactiveGradSumOn N_E P_E P_I g h (pX p))
      (ρ, x, lam, omega) := by
    have hin : ContDiffAt ℝ 1 (fun p : S ↦ inactiveGradSumOn N_E P_E P_I g h (pX p))
        (ρ, x, lam, omega) := by
      simp only [inactiveGradSumOn_def]
      refine ((ContDiffAt.neg (ContDiffAt.sum fun i _ ↦ ?_)).add
        (ContDiffAt.sum fun i _ ↦ ?_)).add (ContDiffAt.sum fun j _ ↦ ?_)
      · simpa only [hg_grad_const i] using contDiffAt_const
      · simpa only [hg_grad_const i] using contDiffAt_const
      · exact ContDiffAt.comp (g := gradient (h j)) (f := pX) (ρ, x, lam, omega)
          (contDiffAt_gradient_of_contDiffAt (hh j)) hpX
    exact hpR.smul hin
  have hgZE : ContDiffAt ℝ 1 (fun p : S ↦ ∑ i : ↥Z_E, pL p i • gradient (g i.1) (pX p))
      (ρ, x, lam, omega) := by
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hi : ContDiffAt ℝ 1 (fun p : S ↦ pL p i) (ρ, x, lam, omega) :=
      ContDiffAt.comp (ρ, x, lam, omega)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥Z_E ↦ ℝ) i).contDiff.contDiffAt.of_le
          le_top) hpL
    simpa only [hg_grad_const i.1] using hi.fun_smul contDiffAt_const
  have hgZI : ContDiffAt ℝ 1 (fun p : S ↦ ∑ j : ↥Z_I, pW p j • gradient (h j.1) (pX p))
      (ρ, x, lam, omega) := by
    refine ContDiffAt.sum fun j _ ↦ ?_
    have hj1 : ContDiffAt ℝ 1 (fun p : S ↦ pW p j) (ρ, x, lam, omega) :=
      ContDiffAt.comp (ρ, x, lam, omega)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ↥Z_I ↦ ℝ) j).contDiff.contDiffAt.of_le
          le_top) hpW
    have hj2 : ContDiffAt ℝ 1 (fun p : S ↦ gradient (h j.1) (pX p)) (ρ, x, lam, omega) :=
      ContDiffAt.comp (g := gradient (h j.1)) (f := pX) (ρ, x, lam, omega)
        (contDiffAt_gradient_of_contDiffAt (hh j.1)) hpX
    exact hj1.fun_smul hj2
  have h2 : ContDiffAt ℝ 1 (fun p : S ↦ fun i : ↥Z_E ↦ g i.1 (pX p)) (ρ, x, lam, omega) :=
    contDiffAt_pi.2 fun i ↦
      ContDiffAt.comp (ρ, x, lam, omega) ((hg_cont i.1).of_le le_top).contDiffAt hpX
  have h3 : ContDiffAt ℝ 1 (fun p : S ↦ fun j : ↥Z_I ↦ h j.1 (pX p)) (ρ, x, lam, omega) :=
    contDiffAt_pi.2 fun j ↦ ContDiffAt.comp (ρ, x, lam, omega) ((hh j.1).of_le one_le_two) hpX
  exact (((hgf.add hgu).add hgZE).add hgZI).prodMk (h2.prodMk h3)

/-- Joint Fréchet derivative of `pathSystemMap` at `(ρ, x, λ, ω)`. -/
theorem hasFDerivAt_pathSystemMap {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    {N_E Z_E P_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    HasFDerivAt (pathSystemMap N_E Z_E P_E Z_I P_I f g h)
      (((1 : ℝ →L[ℝ] ℝ).smulRight (inactiveGradSumOn N_E P_E P_I g h x, 0, 0)).comp
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ))) +
        (matrixToPathCLM Z_E Z_I (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega)).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ))))
      (ρ, x, lam, omega) := by
  let W := EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)
  have hdiff : DifferentiableAt ℝ (pathSystemMap N_E Z_E P_E Z_I P_I f g h) (ρ, x, lam, omega) :=
    (contDiffAt_pathSystemMap hf hg_conv hg_conc hg_diff hh lam omega).differentiableAt one_ne_zero
  have hinl_arg : HasFDerivAt (fun r : ℝ ↦ (r, x, lam, omega))
      (ContinuousLinearMap.inl ℝ ℝ W) ρ :=
    ((hasDerivAt_id' ρ).hasFDerivAt.prodMk (hasFDerivAt_const (x, lam, omega) ρ)).congr_fderiv
      (ContinuousLinearMap.ext fun r ↦ Prod.ext (by simp) rfl)
  have hinr_arg : HasFDerivAt (fun w : W ↦ (ρ, w))
      (ContinuousLinearMap.inr ℝ ℝ W) (x, lam, omega) :=
    ((hasFDerivAt_const ρ (x, lam, omega)).prodMk (hasFDerivAt_id (x, lam, omega))).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ Prod.ext rfl rfl)
  have hinl := hdiff.hasFDerivAt.comp ρ hinl_arg
  have hinr := hdiff.hasFDerivAt.comp (x, lam, omega) hinr_arg
  have hρ := (hasDerivAt_pathSystemMap_rho N_E Z_E P_E Z_I P_I f g h ρ x lam omega).hasFDerivAt
  have hw := hasFDerivAt_pathSystemMap_state (N_E := N_E) (Z_E := Z_E) (P_E := P_E)
    (Z_I := Z_I) (P_I := P_I) (ρ := ρ) hf hg_conv hg_conc hg_diff hh lam omega
  have h_eq1 : (fderiv ℝ (pathSystemMap N_E Z_E P_E Z_I P_I f g h) (ρ, x, lam, omega)).comp
      (ContinuousLinearMap.inl ℝ ℝ W) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (inactiveGradSumOn N_E P_E P_I g h x, 0, 0) :=
    hinl.unique hρ
  have h_eq2 : (fderiv ℝ (pathSystemMap N_E Z_E P_E Z_I P_I f g h) (ρ, x, lam, omega)).comp
      (ContinuousLinearMap.inr ℝ ℝ W) =
      matrixToPathCLM Z_E Z_I (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega) :=
    hinr.unique hw
  refine hdiff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  have hw_split : w = ContinuousLinearMap.inl ℝ ℝ W w.1 + ContinuousLinearMap.inr ℝ ℝ W w.2 :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  conv_lhs => rw [hw_split, map_add]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h_eq1, h_eq2]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']

/-- Partial derivative of `pathSystemMap` in `ρ` via `fderiv ... ∘L ContinuousLinearMap.inl`. -/
theorem fderiv_pathSystemMap_comp_inl {ι ιEq ιIneq : Type*} [Fintype ι]
    {N_E Z_E P_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    fderiv ℝ (pathSystemMap N_E Z_E P_E Z_I P_I f g h) (ρ, x, lam, omega) ∘L
        ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (inactiveGradSumOn N_E P_E P_I g h x, 0, 0) := by
  classical
  rw [(hasFDerivAt_pathSystemMap hf hg_conv hg_conc hg_diff hh lam omega).fderiv]
  ext v <;> simp

/-- Partial derivative of `pathSystemMap` in `(x, λ, ω)` via
`fderiv ... ∘L ContinuousLinearMap.inr`. -/
theorem fderiv_pathSystemMap_comp_inr {ι ιEq ιIneq : Type*} [Fintype ι] [DecidableEq ι]
    {N_E Z_E P_E : Finset ιEq} {Z_I P_I : Finset ιIneq}
    {f : EuclideanSpace ℝ ι → ℝ} {g : ιEq → EuclideanSpace ℝ ι → ℝ}
    {h : ιIneq → EuclideanSpace ℝ ι → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x)
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (g i)) (hg_conc : ∀ i, ConcaveOn ℝ Set.univ (g i))
    (hg_diff : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x)
    (lam : ↥Z_E → ℝ) (omega : ↥Z_I → ℝ) :
    fderiv ℝ (pathSystemMap N_E Z_E P_E Z_I P_I f g h) (ρ, x, lam, omega) ∘L
        ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ ι × (↥Z_E → ℝ) × (↥Z_I → ℝ)) =
      matrixToPathCLM Z_E Z_I (pathJacobianMatrix Z_E Z_I P_I f g h ρ x omega) := by
  rw [(hasFDerivAt_pathSystemMap hf hg_conv hg_conc hg_diff hh lam omega).fderiv]
  ext v <;> simp

end JacobianBlocks

/-! ### 3. Solution-Path Differential Equation (Proposition 3.3) -/


end Papers.arxiv_1201_3593

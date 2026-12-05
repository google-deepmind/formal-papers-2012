module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaobo Yin, Hehu Xie, "Metric tensors for
   the interpolation error and its gradient in $L^p$ norm", arXiv:1201.1632 (v1),
   https://arxiv.org/abs/1201.1632. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_1201_1632.MonitorFunctions
public import Papers.arxiv_1201_1632.QuadraticInterpolation

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Analytical Test Functions, Regularized Metric Tensors, and Example 3 Poisson PDE (Section 4)

This module formalizes the three analytical two-dimensional test problems from Section 4
(`Examples 1–3`) of Yin–Xie (`arXiv:1201.1632v1`) together with their smoothness, coordinate
Hessian symmetry, positive definiteness of the regularized monitor metrics `regAbsHessian` and
`practicalMonitor`, and the exact Poisson PDE identity satisfied by Example 3:

1. **Example 1**: `example1Domain = (1/10, 1) × (1/10, 1)` and
   `example1Fun x = 1 / (1 + exp (-200 * (‖x‖ - 4/5)))`, proved `C^∞` on `example1Domain`
   (since `0 < ‖x‖` there), with symmetric coordinate Hessian and SPD `regAbsHessian` /
   `practicalMonitor`.
2. **Example 2**: `example2Domain = (-1, 1) × (-1, 1)` and
   `example2Fun x = x₀² x₁ + x₁³ + tanh (10 (sin (5 x₁) - 2 x₀))`, proved globally `C^∞` on
   `ℝ²`, with symmetric coordinate Hessian and SPD `regAbsHessian` / `practicalMonitor`.
3. **Example 3**: `example3Coeffs = ![0, -3/5, 3/5, -6/5, 6/5]`,
   `example3Domain = (-6/5, 6/5) × (-6/5, 6/5)`, `example3Fun ε`, and explicit closed-form
   Poisson source `example3PoissonRHS ε`, proving global `C^∞` regularity, Hessian symmetry,
   SPD metric properties (including at `ε = 1 / 100`), and `- Δ (example3Fun ε) x =
   example3PoissonRHS ε x` for all `ε ≠ 0`.
4. **Joint non-vacuity**: simultaneous witness on concrete points in all three domains.

Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1201_1632

open Finset MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Matrix Topology

/-! ### Private Domain, Smoothness, and Ridge-Laplacian Helpers -/

private lemma isOpen_boxDomain (a₀ b₀ a₁ b₁ : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁} := by
  have heq :
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁} =
        (EuclideanSpace.proj (0 : Fin 2) ⁻¹' Set.Ioo a₀ b₀) ∩
          (EuclideanSpace.proj (1 : Fin 2) ⁻¹' Set.Ioo a₁ b₁) := by
    ext x; rfl
  rw [heq]
  exact (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)

private lemma isBounded_boxDomain (a₀ b₀ a₁ b₁ : ℝ) :
    Bornology.IsBounded
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁} := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  let M : ℝ := max (max |a₀| |b₀|) (max |a₁| |b₁|)
  refine ⟨2 * M, fun x hx ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  have hM : 0 ≤ M :=
    le_trans (abs_nonneg a₀) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM0 : max |a₀| |b₀| ≤ M := le_max_left _ _
  have hM1 : max |a₁| |b₁| ≤ M := le_max_right _ _
  have hx0 : |x 0| ≤ M := abs_le.mpr
    ⟨by linarith [hx.1.1, neg_abs_le a₀, le_max_left |a₀| |b₀|, hM0],
     by linarith [hx.1.2, le_abs_self b₀, le_max_right |a₀| |b₀|, hM0]⟩
  have hx1 : |x 1| ≤ M := abs_le.mpr
    ⟨by linarith [hx.2.1, neg_abs_le a₁, le_max_left |a₁| |b₁|, hM1],
     by linarith [hx.2.2, le_abs_self b₁, le_max_right |a₁| |b₁|, hM1]⟩
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h0sq : x 0 ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (x 0)]
    nlinarith [abs_nonneg (x 0)]
  have h1sq : x 1 ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (x 1)]
    nlinarith [abs_nonneg (x 1)]
  have hle : ‖x‖ ^ 2 ≤ (2 * M) ^ 2 := by nlinarith [sq_nonneg M]
  nlinarith [norm_nonneg x]

private lemma convex_boxDomain (a₀ b₀ a₁ b₁ : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁} := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have heq :
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo a₀ b₀ ∧ x 1 ∈ Set.Ioo a₁ b₁} =
        (p₀.toLinearMap ⁻¹' Set.Ioo a₀ b₀) ∩ (p₁.toLinearMap ⁻¹' Set.Ioo a₁ b₁) := by
    ext x; rfl
  rw [heq]
  exact ((convex_Ioo a₀ b₀).linear_preimage _).inter ((convex_Ioo a₁ b₁).linear_preimage _)

private lemma contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  have h : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext fun t ↦ Real.tanh_eq_sinh_div_cosh t
  rw [h]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne'

private lemma contDiff_invOnePlusExp :
    ContDiff ℝ ∞ (fun t : ℝ ↦ (1 + Real.exp t)⁻¹) :=
  (contDiff_const.add Real.contDiff_exp).inv fun t ↦ by positivity

private noncomputable def logisticDecay (t : ℝ) : ℝ := (1 + Real.exp t)⁻¹

private noncomputable def logisticDecayDeriv (t : ℝ) : ℝ :=
  -Real.exp t / (1 + Real.exp t) ^ 2

private noncomputable def logisticDecaySecondDeriv (t : ℝ) : ℝ :=
  Real.exp t * (Real.exp t - 1) / (1 + Real.exp t) ^ 3

private lemma hasDerivAt_logisticDecay (t : ℝ) :
    HasDerivAt logisticDecay (logisticDecayDeriv t) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  have hne : 1 + Real.exp t ≠ 0 := by positivity
  refine (hd.inv hne).congr_deriv ?_
  rw [logisticDecayDeriv]

private lemma hasDerivAt_logisticDecay_deriv (t : ℝ) :
    HasDerivAt logisticDecayDeriv (logisticDecaySecondDeriv t) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ -Real.exp s) (-Real.exp t) t :=
    (Real.hasDerivAt_exp t).neg
  have hden : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp s) ^ 2)
      (2 * (1 + Real.exp t) * Real.exp t) t := by
    have hd : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_add 1
    have hpow := (hasDerivAt_pow 2 (1 + Real.exp t)).comp t hd
    refine hpow.congr_deriv ?_
    ring
  have hne : (1 + Real.exp t) ^ 2 ≠ 0 := by positivity
  have hdiv : HasDerivAt logisticDecayDeriv _ t := hnum.div hden hne
  refine hdiv.congr_deriv ?_
  have hpos : 1 + Real.exp t ≠ 0 := by positivity
  rw [logisticDecaySecondDeriv]
  field_simp [hpos]
  ring

private lemma laplacian_ridge_logistic (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (fun z ↦ logisticDecay (L z + b)) x =
      (Real.exp (L x + b) * (Real.exp (L x + b) - 1) / (1 + Real.exp (L x + b)) ^ 3) *
        ∑ i : Fin 2, (L (EuclideanSpace.single i 1)) ^ 2 := by
  have hf1 : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z ↦ logisticDecay (L z + b))
        (logisticDecayDeriv (L y + b) • L) y := fun y ↦
    HasDerivAt.comp_hasFDerivAt (h₂ := logisticDecay) y
      (hasDerivAt_logisticDecay (L y + b)) (L.hasFDerivAt.add_const b)
  have hfd : fderiv ℝ (fun z ↦ logisticDecay (L z + b)) =
      fun y ↦ logisticDecayDeriv (L y + b) • L :=
    funext fun y ↦ (hf1 y).fderiv
  have hg1 : HasFDerivAt (fun y ↦ logisticDecayDeriv (L y + b))
      (logisticDecaySecondDeriv (L x + b) • L) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := logisticDecayDeriv) x
      (hasDerivAt_logisticDecay_deriv (L x + b)) (L.hasFDerivAt.add_const b)
  have hf2 : HasFDerivAt (fderiv ℝ (fun z ↦ logisticDecay (L z + b)))
      ((logisticDecaySecondDeriv (L x + b) • L).smulRight L) x := by
    rw [hfd]
    exact hg1.smul_const L
  rw [← TauCeti.PDE.sum_diag_hessianMatrix_eq_laplacian (fun z ↦ logisticDecay (L z + b)) x]
  have hdiag : ∀ i : Fin 2,
      TauCeti.PDE.hessianMatrix (fun z ↦ logisticDecay (L z + b)) x i i =
        logisticDecaySecondDeriv (L x + b) * (L (EuclideanSpace.single i 1)) ^ 2 := fun i ↦ by
    rw [TauCeti.PDE.hessianMatrix_apply, hf2.fderiv]
    simp [ContinuousLinearMap.smulRight_apply, sq, mul_assoc]
  simp_rw [hdiag, ← Finset.mul_sum, logisticDecaySecondDeriv]

private lemma laplacian_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hF : ∀ i ∈ s, ContDiffAt ℝ 2 (F i) x) :
    Laplacian.laplacian (fun z ↦ ∑ i ∈ s, F i z) x =
      ∑ i ∈ s, Laplacian.laplacian (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simp [InnerProductSpace.laplacian_const]
  | @insert a s ha ih =>
    have ha_cd : ContDiffAt ℝ 2 (F a) x := hF a (Finset.mem_insert_self a s)
    have hs_cd : ContDiffAt ℝ 2 (fun z ↦ ∑ i ∈ s, F i z) x :=
      ContDiffAt.sum fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hfun : (fun z ↦ ∑ i ∈ insert a s, F i z) = F a + fun z ↦ ∑ i ∈ s, F i z := by
      ext z; exact Finset.sum_insert ha
    rw [hfun, ha_cd.laplacian_add hs_cd,
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-! ### 1. Example 1 (`L668–674`) -/

section Example1

/-- Open square domain `Ω₁ = (0.1, 1) × (0.1, 1)` for Section 4 Example 1. -/
def example1Domain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (1 / 10 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (1 / 10 : ℝ) 1}

/-- Unapplied definitional unfolding of `example1Domain`. -/
theorem example1Domain_def :
    example1Domain =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Ioo (1 / 10 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (1 / 10 : ℝ) 1} := by
  rw [example1Domain]

/-- Membership characterization for `example1Domain`. -/
@[simp]
theorem mem_example1Domain (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ example1Domain ↔ x 0 ∈ Set.Ioo (1 / 10 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (1 / 10 : ℝ) 1 := by
  rw [example1Domain_def]; rfl

/-- `example1Domain` is open. -/
theorem isOpen_example1Domain : IsOpen example1Domain := by
  rw [example1Domain_def]; exact isOpen_boxDomain (1 / 10) 1 (1 / 10) 1

/-- `example1Domain` is bounded. -/
theorem isBounded_example1Domain : Bornology.IsBounded example1Domain := by
  rw [example1Domain_def]; exact isBounded_boxDomain (1 / 10) 1 (1 / 10) 1

/-- `example1Domain` is convex. -/
theorem convex_example1Domain : Convex ℝ example1Domain := by
  rw [example1Domain_def]; exact convex_boxDomain (1 / 10) 1 (1 / 10) 1

/-- Concrete interior witness `(1/2, 1/2)` in `example1Domain`. -/
theorem example1_witness_mem : WithLp.toLp 2 ![1 / 2, 1 / 2] ∈ example1Domain := by
  rw [mem_example1Domain]
  constructor <;> simp <;> norm_num

/-- `example1Domain` is nonempty. -/
theorem nonempty_example1Domain : example1Domain.Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], example1_witness_mem⟩

/-- Every point of `example1Domain` is nonzero. -/
theorem example1Domain_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ example1Domain) :
    x ≠ 0 := by
  intro h0
  subst h0
  rw [mem_example1Domain] at hx
  have hgt : (1 / 10 : ℝ) < (0 : EuclideanSpace ℝ (Fin 2)) 0 := hx.1.1
  simp at hgt
  norm_num at hgt

/-- Every point of `example1Domain` has strictly positive Euclidean norm. -/
theorem example1Fun_norm_pos_on_domain {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ example1Domain) : 0 < ‖x‖ :=
  norm_pos_iff.mpr (example1Domain_ne_zero hx)

/-- Section 4 Example 1 analytical test function
`u(x) = 1 / (1 + exp (-200 * (‖x‖ - 0.8)))`. -/
noncomputable def example1Fun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / (1 + Real.exp (-200 * (‖x‖ - 4 / 5)))

/-- Unapplied definitional unfolding of `example1Fun`. -/
theorem example1Fun_def :
    example1Fun = fun x : EuclideanSpace ℝ (Fin 2) ↦
      1 / (1 + Real.exp (-200 * (‖x‖ - 4 / 5))) := by
  ext x; rw [example1Fun]

/-- Pointwise evaluation formula for `example1Fun`. -/
@[simp]
theorem example1Fun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example1Fun x = 1 / (1 + Real.exp (-200 * (‖x‖ - 4 / 5))) := by
  rw [example1Fun_def]

/-- Coordinate square-root form of `example1Fun`. -/
theorem example1Fun_eq_sqrt (x : EuclideanSpace ℝ (Fin 2)) :
    example1Fun x = 1 / (1 + Real.exp (-200 * (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) - 4 / 5))) := by
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [example1Fun_apply, ← hsq, Real.sqrt_sq (norm_nonneg x)]

/-- `example1Fun` takes values strictly inside `(0, 1)`. -/
theorem example1Fun_bounds (x : EuclideanSpace ℝ (Fin 2)) :
    0 < example1Fun x ∧ example1Fun x < 1 := by
  rw [example1Fun_apply]
  have hexp : 0 < Real.exp (-200 * (‖x‖ - 4 / 5)) := Real.exp_pos _
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- `example1Fun` is `C^∞` at every point of `example1Domain`. -/
theorem contDiffAt_example1Fun {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ example1Domain) :
    ContDiffAt ℝ ∞ example1Fun x := by
  rw [example1Fun_def]
  have hnorm : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ (example1Domain_ne_zero hx)
  have hexp : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-200 * (‖y‖ - 4 / 5))) x :=
    Real.contDiff_exp.contDiffAt.comp x (contDiffAt_const.mul (hnorm.sub contDiffAt_const))
  have hden : 1 + Real.exp (-200 * (‖x‖ - 4 / 5)) ≠ 0 := by positivity
  exact contDiffAt_const.div (contDiffAt_const.add hexp) hden

/-- The coordinate Hessian of `example1Fun` is symmetric at every point of `example1Domain`. -/
theorem hessianMatrix_example1Fun_isSymm {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ example1Domain) :
    (TauCeti.PDE.hessianMatrix example1Fun x).IsSymm :=
  TauCeti.PDE.hessianMatrix_isSymm ((contDiffAt_example1Fun hx).of_le (by simp))

/-- Regularized absolute Hessian `regAbsHessian α (hessianMatrix example1Fun x)` is positive
definite for every `α > 0`. -/
theorem posDef_regAbsHessian_example1Fun {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (regAbsHessian α (TauCeti.PDE.hessianMatrix example1Fun x)).PosDef :=
  posDef_regAbsHessian hα _

/-- Combined SPD and Loewner Hessian-majorant properties of `regAbsHessian` for `example1Fun`
on `example1Domain`. -/
theorem regAbsHessian_posDef_hessian_example1Fun {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ example1Domain) :
    (regAbsHessian α (TauCeti.PDE.hessianMatrix example1Fun x)).PosDef ∧
      (regAbsHessian α (TauCeti.PDE.hessianMatrix example1Fun x) -
        TauCeti.PDE.hessianMatrix example1Fun x).PosSemidef ∧
      (regAbsHessian α (TauCeti.PDE.hessianMatrix example1Fun x) +
        TauCeti.PDE.hessianMatrix example1Fun x).PosSemidef :=
  regAbsHessian_posDef_hessian hα (hessianMatrix_example1Fun_isSymm hx)

/-- The practical monitor tensor `practicalMonitor m p α (hessianMatrix example1Fun x)` is
positive definite for every `α > 0`. -/
theorem posDef_practicalMonitor_example1Fun (m : Fin 2) (p : ℝ≥0∞) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (practicalMonitor m p α (TauCeti.PDE.hessianMatrix example1Fun x)).PosDef :=
  posDef_practicalMonitor m p hα _

end Example1

/-! ### 2. Example 2 (`L701–706`) -/

section Example2

/-- Open square domain `Ω₂ = (-1, 1) × (-1, 1)` for Section 4 Example 2. -/
def example2Domain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1}

/-- Unapplied definitional unfolding of `example2Domain`. -/
theorem example2Domain_def :
    example2Domain =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1} := by
  rw [example2Domain]

/-- Membership characterization for `example2Domain`. -/
@[simp]
theorem mem_example2Domain (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ example2Domain ↔ x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [example2Domain_def]; rfl

/-- `example2Domain` is open. -/
theorem isOpen_example2Domain : IsOpen example2Domain := by
  rw [example2Domain_def]; exact isOpen_boxDomain (-1) 1 (-1) 1

/-- `example2Domain` is bounded. -/
theorem isBounded_example2Domain : Bornology.IsBounded example2Domain := by
  rw [example2Domain_def]; exact isBounded_boxDomain (-1) 1 (-1) 1

/-- `example2Domain` is convex. -/
theorem convex_example2Domain : Convex ℝ example2Domain := by
  rw [example2Domain_def]; exact convex_boxDomain (-1) 1 (-1) 1

/-- Concrete interior witness `0 ∈ example2Domain`. -/
theorem example2_witness_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ example2Domain := by
  rw [mem_example2Domain]
  constructor <;> simp

/-- `example2Domain` is nonempty. -/
theorem nonempty_example2Domain : example2Domain.Nonempty :=
  ⟨0, example2_witness_mem⟩

/-- Section 4 Example 2 analytical test function
`u(x) = x₀² x₁ + x₁³ + tanh (10 (sin (5 x₁) - 2 x₀))`. -/
noncomputable def example2Fun (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 ^ 2 * x 1 + x 1 ^ 3 + Real.tanh (10 * (Real.sin (5 * x 1) - 2 * x 0))

/-- Unapplied definitional unfolding of `example2Fun`. -/
theorem example2Fun_def :
    example2Fun = fun x : EuclideanSpace ℝ (Fin 2) ↦
      x 0 ^ 2 * x 1 + x 1 ^ 3 + Real.tanh (10 * (Real.sin (5 * x 1) - 2 * x 0)) := by
  ext x; rw [example2Fun]

/-- Pointwise evaluation formula for `example2Fun`. -/
@[simp]
theorem example2Fun_apply (x : EuclideanSpace ℝ (Fin 2)) :
    example2Fun x =
      x 0 ^ 2 * x 1 + x 1 ^ 3 + Real.tanh (10 * (Real.sin (5 * x 1) - 2 * x 0)) := by
  rw [example2Fun_def]

/-- `example2Fun` is globally `C^∞` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_example2Fun : ContDiff ℝ ∞ example2Fun := by
  rw [example2Fun_def]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hpoly : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 * x 1 + x 1 ^ 3) :=
    ((p₀.contDiff.pow 2).mul p₁.contDiff).add (p₁.contDiff.pow 3)
  have htanh : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Real.tanh (10 * (Real.sin (5 * x 1) - 2 * x 0))) :=
    contDiff_tanh.comp (contDiff_const.mul
      ((Real.contDiff_sin.comp (contDiff_const.mul p₁.contDiff)).sub
        (contDiff_const.mul p₀.contDiff)))
  exact hpoly.add htanh

/-- The coordinate Hessian of `example2Fun` is everywhere symmetric. -/
theorem hessianMatrix_example2Fun_isSymm (x : EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.PDE.hessianMatrix example2Fun x).IsSymm :=
  TauCeti.PDE.hessianMatrix_isSymm (contDiff_example2Fun.contDiffAt.of_le (by simp))

/-- Regularized absolute Hessian `regAbsHessian α (hessianMatrix example2Fun x)` is positive
definite for every `α > 0`. -/
theorem posDef_regAbsHessian_example2Fun {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (regAbsHessian α (TauCeti.PDE.hessianMatrix example2Fun x)).PosDef :=
  posDef_regAbsHessian hα _

/-- Combined SPD and Loewner Hessian-majorant properties of `regAbsHessian` for `example2Fun`. -/
theorem regAbsHessian_posDef_hessian_example2Fun {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (regAbsHessian α (TauCeti.PDE.hessianMatrix example2Fun x)).PosDef ∧
      (regAbsHessian α (TauCeti.PDE.hessianMatrix example2Fun x) -
        TauCeti.PDE.hessianMatrix example2Fun x).PosSemidef ∧
      (regAbsHessian α (TauCeti.PDE.hessianMatrix example2Fun x) +
        TauCeti.PDE.hessianMatrix example2Fun x).PosSemidef :=
  regAbsHessian_posDef_hessian hα (hessianMatrix_example2Fun_isSymm x)

/-- The practical monitor tensor `practicalMonitor m p α (hessianMatrix example2Fun x)` is
positive definite for every `α > 0`. -/
theorem posDef_practicalMonitor_example2Fun (m : Fin 2) (p : ℝ≥0∞) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (practicalMonitor m p α (TauCeti.PDE.hessianMatrix example2Fun x)).PosDef :=
  posDef_practicalMonitor m p hα _

end Example2

/-! ### 3. Example 3 and Exact Poisson PDE (`L744–758`) -/

section Example3

/-- Line-offset parameters `c_i = d_i = 0, -0.6, 0.6, -1.2, 1.2` for Section 4 Example 3. -/
noncomputable def example3Coeffs : Fin 5 → ℝ := ![0, -3 / 5, 3 / 5, -6 / 5, 6 / 5]

/-- Unapplied definitional unfolding of `example3Coeffs`. -/
theorem example3Coeffs_def :
    example3Coeffs = ![0, -3 / 5, 3 / 5, -6 / 5, 6 / 5] := by
  ext i; rw [example3Coeffs]

/-- Pointwise evaluation formula for `example3Coeffs`. -/
@[simp]
theorem example3Coeffs_apply (i : Fin 5) :
    example3Coeffs i = (![0, -3 / 5, 3 / 5, -6 / 5, 6 / 5] : Fin 5 → ℝ) i := by
  rw [example3Coeffs_def]

/-- Open square domain `Ω₃ = (-1.2, 1.2) × (-1.2, 1.2)` for Section 4 Example 3. -/
def example3Domain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5) ∧ x 1 ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5)}

/-- Unapplied definitional unfolding of `example3Domain`. -/
theorem example3Domain_def :
    example3Domain =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5) ∧ x 1 ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5)} := by
  rw [example3Domain]

/-- Membership characterization for `example3Domain`. -/
@[simp]
theorem mem_example3Domain (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ example3Domain ↔
      x 0 ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5) ∧ x 1 ∈ Set.Ioo (-6 / 5 : ℝ) (6 / 5) := by
  rw [example3Domain_def]; rfl

/-- `example3Domain` is open. -/
theorem isOpen_example3Domain : IsOpen example3Domain := by
  rw [example3Domain_def]; exact isOpen_boxDomain (-6 / 5) (6 / 5) (-6 / 5) (6 / 5)

/-- `example3Domain` is bounded. -/
theorem isBounded_example3Domain : Bornology.IsBounded example3Domain := by
  rw [example3Domain_def]; exact isBounded_boxDomain (-6 / 5) (6 / 5) (-6 / 5) (6 / 5)

/-- `example3Domain` is convex. -/
theorem convex_example3Domain : Convex ℝ example3Domain := by
  rw [example3Domain_def]; exact convex_boxDomain (-6 / 5) (6 / 5) (-6 / 5) (6 / 5)

/-- Concrete interior witness `0 ∈ example3Domain`. -/
theorem example3_witness_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ example3Domain := by
  rw [mem_example3Domain]
  constructor <;> simp only [PiLp.zero_apply, Set.mem_Ioo] <;> constructor <;> norm_num

/-- `example3Domain` is nonempty. -/
theorem nonempty_example3Domain : example3Domain.Nonempty :=
  ⟨0, example3_witness_mem⟩

/-- Section 4 Example 3 ten-layer analytical solution
`u(x) = ∑ i, ((1 + exp ((x₀ + x₁ - c_i) / (2 ε)))⁻¹ + (1 + exp ((x₀ - x₁ - c_i) / (2 ε)))⁻¹)`. -/
noncomputable def example3Fun (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin 5,
    ((1 + Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)))⁻¹ +
      (1 + Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)))⁻¹)

/-- Unapplied definitional unfolding of `example3Fun`. -/
theorem example3Fun_def (ε : ℝ) :
    example3Fun ε = fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ i : Fin 5,
        ((1 + Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)))⁻¹ +
          (1 + Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)))⁻¹) := by
  ext x; rw [example3Fun]

/-- Pointwise evaluation formula for `example3Fun`. -/
@[simp]
theorem example3Fun_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example3Fun ε x =
      ∑ i : Fin 5,
        ((1 + Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)))⁻¹ +
          (1 + Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)))⁻¹) := by
  rw [example3Fun_def]

/-- `example3Fun ε` is globally `C^∞` on `EuclideanSpace ℝ (Fin 2)` for every `ε : ℝ`. -/
theorem contDiff_example3Fun (ε : ℝ) : ContDiff ℝ ∞ (example3Fun ε) := by
  rw [example3Fun_def]
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  refine ContDiff.sum fun i _ ↦ ?_
  have hp : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 + Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)))⁻¹) :=
    contDiff_invOnePlusExp.comp
      (((p₀.contDiff.add p₁.contDiff).sub contDiff_const).div_const (2 * ε))
  have hm : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 + Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)))⁻¹) :=
    contDiff_invOnePlusExp.comp
      (((p₀.contDiff.sub p₁.contDiff).sub contDiff_const).div_const (2 * ε))
  exact hp.add hm

/-- The coordinate Hessian of `example3Fun ε` is everywhere symmetric. -/
theorem hessianMatrix_example3Fun_isSymm (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.PDE.hessianMatrix (example3Fun ε) x).IsSymm :=
  TauCeti.PDE.hessianMatrix_isSymm ((contDiff_example3Fun ε).contDiffAt.of_le (by simp))

/-- Regularized absolute Hessian `regAbsHessian α (hessianMatrix (example3Fun ε) x)` is positive
definite for every `α > 0`. -/
theorem posDef_regAbsHessian_example3Fun (ε : ℝ) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (regAbsHessian α (TauCeti.PDE.hessianMatrix (example3Fun ε) x)).PosDef :=
  posDef_regAbsHessian hα _

/-- Combined SPD and Loewner Hessian-majorant properties of `regAbsHessian` for
`example3Fun ε`. -/
theorem regAbsHessian_posDef_hessian_example3Fun (ε : ℝ) {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (regAbsHessian α (TauCeti.PDE.hessianMatrix (example3Fun ε) x)).PosDef ∧
      (regAbsHessian α (TauCeti.PDE.hessianMatrix (example3Fun ε) x) -
        TauCeti.PDE.hessianMatrix (example3Fun ε) x).PosSemidef ∧
      (regAbsHessian α (TauCeti.PDE.hessianMatrix (example3Fun ε) x) +
        TauCeti.PDE.hessianMatrix (example3Fun ε) x).PosSemidef :=
  regAbsHessian_posDef_hessian hα (hessianMatrix_example3Fun_isSymm ε x)

/-- The practical monitor tensor `practicalMonitor m p α (hessianMatrix (example3Fun ε) x)` is
positive definite for every `α > 0`. -/
theorem posDef_practicalMonitor_example3Fun (ε : ℝ) (m : Fin 2) (p : ℝ≥0∞) {α : ℝ}
    (hα : 0 < α) (x : EuclideanSpace ℝ (Fin 2)) :
    (practicalMonitor m p α (TauCeti.PDE.hessianMatrix (example3Fun ε) x)).PosDef :=
  posDef_practicalMonitor m p hα _

/-- Explicit closed-form Poisson right-hand side `f = -Δu` for Section 4 Example 3. -/
noncomputable def example3PoissonRHS (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(1 / (2 * ε ^ 2)) * ∑ i : Fin 5,
    (Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)) *
        (Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)) - 1) /
        (1 + Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε))) ^ 3 +
      Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)) *
        (Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)) - 1) /
        (1 + Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε))) ^ 3)

/-- Unapplied definitional unfolding of `example3PoissonRHS`. -/
theorem example3PoissonRHS_def (ε : ℝ) :
    example3PoissonRHS ε = fun x : EuclideanSpace ℝ (Fin 2) ↦
      -(1 / (2 * ε ^ 2)) * ∑ i : Fin 5,
        (Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)) *
            (Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)) - 1) /
            (1 + Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε))) ^ 3 +
          Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)) *
            (Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)) - 1) /
            (1 + Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε))) ^ 3) := by
  ext x; rw [example3PoissonRHS]

/-- Pointwise evaluation formula for `example3PoissonRHS`. -/
@[simp]
theorem example3PoissonRHS_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example3PoissonRHS ε x =
      -(1 / (2 * ε ^ 2)) * ∑ i : Fin 5,
        (Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)) *
            (Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)) - 1) /
            (1 + Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε))) ^ 3 +
          Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)) *
            (Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)) - 1) /
            (1 + Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε))) ^ 3) := by
  rw [example3PoissonRHS_def]

/-- Logistic-polynomial identity expressing `example3PoissonRHS` via `σ(1 - σ)(1 - 2σ)` where
`σ(t) = (1 + exp t)⁻¹`. -/
theorem example3PoissonRHS_eq_logistic (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    example3PoissonRHS ε x =
      -(1 / (2 * ε ^ 2)) * ∑ i : Fin 5,
        (let sp := (1 + Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)))⁻¹
         let sm := (1 + Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)))⁻¹
         sp * (1 - sp) * (1 - 2 * sp) + sm * (1 - sm) * (1 - 2 * sm)) := by
  rw [example3PoissonRHS_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ t : ℝ, Real.exp t * (Real.exp t - 1) / (1 + Real.exp t) ^ 3 =
      (1 + Real.exp t)⁻¹ * (1 - (1 + Real.exp t)⁻¹) * (1 - 2 * (1 + Real.exp t)⁻¹) := fun t ↦ by
    have hpos : 1 + Real.exp t ≠ 0 := by positivity
    field_simp [hpos]
    ring
  dsimp only
  rw [h1, h1]

/-- Exact Poisson PDE identity `-Δ(example3Fun ε) x = example3PoissonRHS ε x` for every
`ε ≠ 0` and every `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem neg_laplacian_example3Fun_eq {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    -Laplacian.laplacian (example3Fun ε) x = example3PoissonRHS ε x := by
  let Lplus : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (1 / (2 * ε)) • (EuclideanSpace.proj 0 + EuclideanSpace.proj 1)
  let Lminus : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (1 / (2 * ε)) • (EuclideanSpace.proj 0 - EuclideanSpace.proj 1)
  let up : Fin 5 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i z ↦ logisticDecay (Lplus z + (-example3Coeffs i / (2 * ε)))
  let um : Fin 5 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i z ↦ logisticDecay (Lminus z + (-example3Coeffs i / (2 * ε)))
  have harg_p : ∀ i z, Lplus z + (-example3Coeffs i / (2 * ε)) =
      (z 0 + z 1 - example3Coeffs i) / (2 * ε) := fun i z ↦ by
    simp only [Lplus, smul_apply, add_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    ring
  have harg_m : ∀ i z, Lminus z + (-example3Coeffs i / (2 * ε)) =
      (z 0 - z 1 - example3Coeffs i) / (2 * ε) := fun i z ↦ by
    simp only [Lminus, smul_apply, sub_apply, EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul]
    ring
  have hfun : example3Fun ε = fun z ↦ ∑ i : Fin 5, (up i z + um i z) := by
    ext z
    rw [example3Fun_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [up, um, logisticDecay, harg_p i z, harg_m i z]
  have hcd_p : ∀ i : Fin 5, ContDiffAt ℝ 2 (up i) x := fun i ↦
    (contDiff_invOnePlusExp.comp (Lplus.contDiff.add contDiff_const)).contDiffAt.of_le (by simp)
  have hcd_m : ∀ i : Fin 5, ContDiffAt ℝ 2 (um i) x := fun i ↦
    (contDiff_invOnePlusExp.comp (Lminus.contDiff.add contDiff_const)).contDiffAt.of_le (by simp)
  have hLplus_norm :
      ∑ j : Fin 2, (Lplus (EuclideanSpace.single j 1)) ^ 2 = 1 / (2 * ε ^ 2) := by
    rw [Fin.sum_univ_two]
    simp only [Lplus, smul_apply, add_apply, EuclideanSpace.proj, PiLp.proj_apply,
      PiLp.ofLp_single, smul_eq_mul]
    norm_num
    field_simp [hε]
    ring
  have hLminus_norm :
      ∑ j : Fin 2, (Lminus (EuclideanSpace.single j 1)) ^ 2 = 1 / (2 * ε ^ 2) := by
    rw [Fin.sum_univ_two]
    simp only [Lminus, smul_apply, sub_apply, EuclideanSpace.proj, PiLp.proj_apply,
      PiLp.ofLp_single, smul_eq_mul]
    norm_num
    field_simp [hε]
    ring
  have hlap : Laplacian.laplacian (example3Fun ε) x =
      (1 / (2 * ε ^ 2)) * ∑ i : Fin 5,
        (Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)) *
            (Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)) - 1) /
            (1 + Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε))) ^ 3 +
          Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)) *
            (Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)) - 1) /
            (1 + Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε))) ^ 3) := by
    rw [hfun, laplacian_finset_sum _ _ x fun i _ ↦ (hcd_p i).add (hcd_m i)]
    have hterm : ∀ i : Fin 5,
        Laplacian.laplacian (fun z ↦ up i z + um i z) x =
          (1 / (2 * ε ^ 2)) *
            (Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)) *
                (Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε)) - 1) /
                (1 + Real.exp ((x 0 + x 1 - example3Coeffs i) / (2 * ε))) ^ 3 +
              Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)) *
                (Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε)) - 1) /
                (1 + Real.exp ((x 0 - x 1 - example3Coeffs i) / (2 * ε))) ^ 3) := fun i ↦ by
      change Laplacian.laplacian (up i + um i) x = _
      rw [(hcd_p i).laplacian_add (hcd_m i)]
      rw [laplacian_ridge_logistic Lplus (-example3Coeffs i / (2 * ε)) x,
        laplacian_ridge_logistic Lminus (-example3Coeffs i / (2 * ε)) x,
        hLplus_norm, hLminus_norm, harg_p i x, harg_m i x]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
  rw [hlap, example3PoissonRHS_apply]
  ring

/-- Example 3 Poisson PDE specialization at the paper parameter `ε = 0.01 = 1 / 100`. -/
theorem example3_poisson_at_eps_001 (x : EuclideanSpace ℝ (Fin 2)) :
    -Laplacian.laplacian (example3Fun (1 / 100)) x = example3PoissonRHS (1 / 100) x :=
  neg_laplacian_example3Fun_eq (by norm_num) x

/-- Positive definiteness of `regAbsHessian` for Example 3 at `ε = 1 / 100`. -/
theorem posDef_regAbsHessian_example3_eps_001 {α : ℝ} (hα : 0 < α)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (regAbsHessian α (TauCeti.PDE.hessianMatrix (example3Fun (1 / 100)) x)).PosDef :=
  posDef_regAbsHessian_example3Fun (1 / 100) hα x

/-- Positive definiteness of `practicalMonitor` for Example 3 at `ε = 1 / 100`. -/
theorem posDef_practicalMonitor_example3_eps_001 (m : Fin 2) (p : ℝ≥0∞) {α : ℝ}
    (hα : 0 < α) (x : EuclideanSpace ℝ (Fin 2)) :
    (practicalMonitor m p α (TauCeti.PDE.hessianMatrix (example3Fun (1 / 100)) x)).PosDef :=
  posDef_practicalMonitor_example3Fun (1 / 100) m p hα x

end Example3

/-! ### 4. Joint Non-Vacuity Witness Across Examples 1–3 -/

section NonVacuity

/-- Simultaneous intended-domain witness verifying non-vacuity of all Section 4 domains,
smoothness, Hessian symmetry, SPD `regAbsHessian` and `practicalMonitor` metrics, and the
Example 3 Poisson PDE at `ε = 1 / 100`, `α = 1`, `m = 1`, `p = 2`. -/
theorem section4_joint_nonvacuity :
    ∃ (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin 2)),
      x₁ ∈ example1Domain ∧ x₂ ∈ example2Domain ∧ x₃ ∈ example3Domain ∧
      ContDiffAt ℝ ∞ example1Fun x₁ ∧ ContDiffAt ℝ ∞ example2Fun x₂ ∧
      ContDiffAt ℝ ∞ (example3Fun (1 / 100)) x₃ ∧
      (TauCeti.PDE.hessianMatrix example1Fun x₁).IsSymm ∧
      (TauCeti.PDE.hessianMatrix example2Fun x₂).IsSymm ∧
      (TauCeti.PDE.hessianMatrix (example3Fun (1 / 100)) x₃).IsSymm ∧
      (practicalMonitor 1 2 1 (TauCeti.PDE.hessianMatrix example1Fun x₁)).PosDef ∧
      (practicalMonitor 1 2 1 (TauCeti.PDE.hessianMatrix example2Fun x₂)).PosDef ∧
      (practicalMonitor 1 2 1 (TauCeti.PDE.hessianMatrix (example3Fun (1 / 100)) x₃)).PosDef ∧
      -Laplacian.laplacian (example3Fun (1 / 100)) x₃ = example3PoissonRHS (1 / 100) x₃ :=
  ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], 0, 0,
    example1_witness_mem, example2_witness_mem, example3_witness_mem,
    contDiffAt_example1Fun example1_witness_mem,
    contDiff_example2Fun.contDiffAt,
    (contDiff_example3Fun (1 / 100)).contDiffAt,
    hessianMatrix_example1Fun_isSymm example1_witness_mem,
    hessianMatrix_example2Fun_isSymm 0,
    hessianMatrix_example3Fun_isSymm (1 / 100) 0,
    posDef_practicalMonitor_example1Fun 1 2 one_pos _,
    posDef_practicalMonitor_example2Fun 1 2 one_pos 0,
    posDef_practicalMonitor_example3_eps_001 1 2 one_pos 0,
    example3_poisson_at_eps_001 0⟩

end NonVacuity

end Papers.arxiv_1201_1632

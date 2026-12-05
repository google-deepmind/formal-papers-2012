/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_1211_0308.OscillatorSu2Algebra

/-!
# Linearized $\mathfrak{su}(2)$ Algebra, Ladder Operators, Casimir Element, and Weight Shift

Formalization of the linearized $\mathfrak{su}(2)$ algebraic framework of Section 4 of
M. N. Hounkonnou, D. Ousmane Samary, E. Baloïtcha, and S. Arjika,
*$\theta(\hat{x}, \hat{p})$-deformation of the harmonic oscillator in a $2D$-phase space*
(`arXiv:1211.0308v1`, `main.tex`, lines 613–657), proved in Lean
with standard Lean axioms.

## Main declarations

* `Papers.arxiv_1211_0308.IsDeformedSu2Triple`,
  `Papers.arxiv_1211_0308.IsSignFlippedTriple`, `Papers.arxiv_1211_0308.su2Gen1`,
  `Papers.arxiv_1211_0308.su2Gen2`, `Papers.arxiv_1211_0308.su2Gen3`,
  `Papers.arxiv_1211_0308.isDeformedSu2Triple_su2Gen`: compact $\mathfrak{su}(2)$ commutator
  triple, its sign-flipped variant, and canonical orthonormalization for $\alpha, \beta > 0$.
* `Papers.arxiv_1211_0308.jPlus`, `Papers.arxiv_1211_0308.jMinus`,
  `Papers.arxiv_1211_0308.genJPlus`, `Papers.arxiv_1211_0308.genJMinus`,
  `Papers.arxiv_1211_0308.genJPlus_of_eq`, `Papers.arxiv_1211_0308.genJMinus_of_eq`:
  unrescaled and canonically scaled general-$(\alpha, \beta)$ ladder operators.
* `Papers.arxiv_1211_0308.comm_theta_jPlus`, `Papers.arxiv_1211_0308.comm_theta_jMinus`,
  `Papers.arxiv_1211_0308.comm_theta_jPlus_of_signFlipped`,
  `Papers.arxiv_1211_0308.comm_theta_jPlus_ne_of_signFlipped`,
  `Papers.arxiv_1211_0308.comm_theta_jPlus_of_eq`,
  `Papers.arxiv_1211_0308.comm_theta_jMinus_of_eq`,
  `Papers.arxiv_1211_0308.comm_jPlus_jMinus_of_eq`,
  `Papers.arxiv_1211_0308.comm_theta_genJPlus`,
  `Papers.arxiv_1211_0308.comm_theta_genJMinus`,
  `Papers.arxiv_1211_0308.comm_genJPlus_genJMinus`,
  `Papers.arxiv_1211_0308.comm_theta_jSqOfXP_of_eq`,
  `Papers.arxiv_1211_0308.comm_theta_sec4HamiltonianOfXP_of_eq`: `\label{mmm}` ladder
  commutators, general-$(\alpha, \beta)$ brackets, and equal-parameter commutativity.
* `Papers.arxiv_1211_0308.su2Casimir`, `Papers.arxiv_1211_0308.su2Casimir_comm_x`,
  `Papers.arxiv_1211_0308.su2Casimir_comm_p`,
  `Papers.arxiv_1211_0308.su2Casimir_comm_theta`: general-$(\alpha, \beta)$ quadratic Casimir
  element commuting with all three generators.
* `Papers.arxiv_1211_0308.theta_jPlus_of_eigenvec`,
  `Papers.arxiv_1211_0308.theta_jMinus_of_eigenvec`,
  `Papers.arxiv_1211_0308.theta_genJPlus_of_eigenvec`,
  `Papers.arxiv_1211_0308.theta_genJMinus_of_eigenvec`: weight-shift theorems on arbitrary
  complex modules $V$.

## Source correspondence

Corresponds to `main.tex` (Section 4, lines 613–657):
* Lines 613–621: `IsDeformedSu2Triple`, `IsSignFlippedTriple`, `su2Gen1`, `su2Gen2`, `su2Gen3`,
  `isDeformedSu2Triple_su2Gen`.
* Lines 625–637: `jPlus`, `jMinus`, `genJPlus`, `genJMinus`,
  `comm_theta_genJPlus`, `comm_theta_genJMinus`, `comm_genJPlus_genJMinus`,
  `theta_genJPlus_of_eigenvec`, `theta_genJMinus_of_eigenvec`.
* Lines 642–657: `comm_theta_jSqOfXP_of_eq`,
  `comm_theta_sec4HamiltonianOfXP_of_eq`, `comm_theta_jPlus`, `comm_theta_jMinus`,
  `comm_theta_jPlus_ne_of_signFlipped`, `comm_theta_jPlus_of_eq`, `comm_theta_jMinus_of_eq`,
  `comm_jPlus_jMinus_of_eq`, `theta_jPlus_of_eigenvec`, `theta_jMinus_of_eigenvec`.

## Formalization Notes

1. **Bracket sign in linearized $\mathfrak{su}(2)$ (`arXiv:1211.0308v1`, lines 614–620,
   645–646)**: compact $\mathfrak{su}(2)$ and `\label{mmm}` ($[\theta, \hat{J}_+] =
   \hat{x} + i\hat{p}$) require $[\theta, \hat{x}] = +i\beta\hat{p}$, whereas the sign-flipped
   choice $\tilde{\beta} = -\beta$ yields $[\theta, \hat{J}_+] = \hat{x} - i\hat{p}$
   (`comm_theta_jPlus_ne_of_signFlipped`).
2. **Equal-parameter restriction and general-$(\alpha, \beta)$ rescaling (`arXiv:1211.0308v1`,
   lines 629–637, 650–657)**: unrescaled `jPlus`/`jMinus` satisfy weight shifting when
   $\alpha = \beta$ (`comm_theta_jPlus_of_eq`, `theta_jPlus_of_eigenvec`), while general
   $\alpha, \beta > 0$ satisfy `\label{ddd}` with step $\nu = \sqrt{\alpha\beta}$ via
   `genJPlus`/`genJMinus` (`comm_theta_genJPlus`, `theta_genJPlus_of_eigenvec`).
-/

public section

noncomputable section

namespace Papers.arxiv_1211_0308

/-! ### Linearized $\mathfrak{su}(2)$ algebra, $\hat{J}_\pm$, and quadratic Casimir -/

section LinearizedSu2Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]

private lemma sq_comm_left {R : Type*} [Ring R] (u v : R) :
    u ^ 2 * v - v * u ^ 2 = u * (u * v - v * u) + (u * v - v * u) * u := by
  simp only [sq, sub_mul, mul_sub, mul_assoc]; abel

private lemma comm_sq_right {R : Type*} [Ring R] (u v : R) :
    u * v ^ 2 - v ^ 2 * u = (u * v - v * u) * v + v * (u * v - v * u) := by
  simp only [sq, sub_mul, mul_sub, mul_assoc]; abel

private lemma mul_add_sub_smul (a c : ℂ) (x p : A) :
    (a • x + c • p) * (a • x - c • p) =
      (a * a) • x ^ 2 - (c * c) • p ^ 2 - (a * c) • (x * p - p * x) := by
  simp only [add_mul, mul_sub, smul_mul_smul_comm, smul_sub, sq, mul_comm c a]; abel

private lemma mul_sub_add_smul (a c : ℂ) (x p : A) :
    (a • x - c • p) * (a • x + c • p) =
      (a * a) • x ^ 2 - (c * c) • p ^ 2 + (a * c) • (x * p - p * x) := by
  simp only [sub_mul, mul_add, smul_mul_smul_comm, smul_sub, sq, mul_comm c a]; abel

/-- Compact deformed $\mathfrak{su}(2)$ commutator triple: $[\hat{x}, \hat{p}] = i\theta$,
$[\hat{p}, \theta] = i\alpha\hat{x}$, $[\theta, \hat{x}] = i\beta\hat{p}$. -/
def IsDeformedSu2Triple (α β : ℝ) (x p θ : A) : Prop :=
  x * p - p * x = Complex.I • θ ∧ p * θ - θ * p = (Complex.I * (α : ℂ)) • x ∧
    θ * x - x * θ = (Complex.I * (β : ℂ)) • p

@[simp, grind =] lemma isDeformedSu2Triple_iff (α β : ℝ) (x p θ : A) :
    IsDeformedSu2Triple α β x p θ ↔ x * p - p * x = Complex.I • θ ∧
      p * θ - θ * p = (Complex.I * (α : ℂ)) • x ∧
      θ * x - x * θ = (Complex.I * (β : ℂ)) • p := Iff.rfl

/-- Sign-flipped commutator triple ($\tilde{\alpha} = \alpha, \tilde{\beta} = -\beta$). -/
def IsSignFlippedTriple (α β : ℝ) (x p θ : A) : Prop :=
  x * p - p * x = Complex.I • θ ∧ p * θ - θ * p = (Complex.I * (α : ℂ)) • x ∧
    θ * x - x * θ = -(Complex.I * (β : ℂ)) • p

@[simp, grind =] lemma isSignFlippedTriple_iff (α β : ℝ) (x p θ : A) :
    IsSignFlippedTriple α β x p θ ↔ x * p - p * x = Complex.I • θ ∧
      p * θ - θ * p = (Complex.I * (α : ℂ)) • x ∧
      θ * x - x * θ = -(Complex.I * (β : ℂ)) • p := Iff.rfl

/-- Rescaled generator $s_1 = \beta^{-1/2}\hat{x}$. -/
def su2Gen1 (β : ℝ) (x : A) : A := ((Real.sqrt β)⁻¹ : ℂ) • x
lemma su2Gen1_def (β : ℝ) (x : A) : su2Gen1 β x = ((Real.sqrt β)⁻¹ : ℂ) • x := by rfl

/-- Rescaled generator $s_2 = \alpha^{-1/2}\hat{p}$. -/
def su2Gen2 (α : ℝ) (p : A) : A := ((Real.sqrt α)⁻¹ : ℂ) • p
lemma su2Gen2_def (α : ℝ) (p : A) : su2Gen2 α p = ((Real.sqrt α)⁻¹ : ℂ) • p := by rfl

/-- Rescaled generator $s_3 = (\alpha\beta)^{-1/2}\theta$. -/
def su2Gen3 (α β : ℝ) (θ : A) : A := ((Real.sqrt (α * β))⁻¹ : ℂ) • θ
lemma su2Gen3_def (α β : ℝ) (θ : A) : su2Gen3 α β θ = ((Real.sqrt (α * β))⁻¹ : ℂ) • θ := by rfl

/-- For $\alpha, \beta > 0$, $(s_1, s_2, s_3)$ satisfies $[s_1, s_2] = i s_3$,
$[s_2, s_3] = i s_1$, and $[s_3, s_1] = i s_2$. -/
theorem isDeformedSu2Triple_su2Gen {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x p θ : A}
    (h : IsDeformedSu2Triple α β x p θ) :
    (su2Gen1 β x * su2Gen2 α p - su2Gen2 α p * su2Gen1 β x = Complex.I • su2Gen3 α β θ) ∧
      (su2Gen2 α p * su2Gen3 α β θ - su2Gen3 α β θ * su2Gen2 α p = Complex.I • su2Gen1 β x) ∧
      (su2Gen3 α β θ * su2Gen1 β x - su2Gen1 β x * su2Gen3 α β θ = Complex.I • su2Gen2 α p) := by
  rw [isDeformedSu2Triple_iff] at h
  rcases h with ⟨hxp, hpθ, hθx⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [su2Gen1_def, su2Gen2_def, su2Gen3_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm ((Real.sqrt α)⁻¹ : ℂ), ← smul_sub, hxp, smul_smul, smul_smul]
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ))
      (show (Real.sqrt β)⁻¹ * (Real.sqrt α)⁻¹ = (Real.sqrt (α * β))⁻¹ by
        rw [Real.sqrt_mul hα.le β, mul_inv, mul_comm])
    push_cast at hc; rw [hc, mul_comm _ Complex.I]
  · rw [su2Gen2_def, su2Gen3_def, su2Gen1_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm ((Real.sqrt (α * β))⁻¹ : ℂ), ← smul_sub, hpθ, smul_smul, smul_smul]
    have h1 : (Real.sqrt α)⁻¹ * (Real.sqrt (α * β))⁻¹ * α = (Real.sqrt β)⁻¹ := by
      rw [Real.sqrt_mul hα.le β, mul_inv]
      calc (Real.sqrt α)⁻¹ * ((Real.sqrt α)⁻¹ * (Real.sqrt β)⁻¹) * α
          = ((Real.sqrt α * Real.sqrt α)⁻¹ * α) * (Real.sqrt β)⁻¹ := by ring
        _ = (Real.sqrt β)⁻¹ := by rw [Real.mul_self_sqrt hα.le, inv_mul_cancel₀ hα.ne', one_mul]
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) h1; push_cast at hc
    rw [show ((Real.sqrt α)⁻¹ : ℂ) * ((Real.sqrt (α * β))⁻¹ : ℂ) * (Complex.I * (α : ℂ)) =
        Complex.I * ((Real.sqrt β)⁻¹ : ℂ) by linear_combination Complex.I * hc]
  · rw [su2Gen3_def, su2Gen1_def, su2Gen2_def, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm ((Real.sqrt β)⁻¹ : ℂ), ← smul_sub, hθx, smul_smul, smul_smul]
    have h1 : (Real.sqrt (α * β))⁻¹ * (Real.sqrt β)⁻¹ * β = (Real.sqrt α)⁻¹ := by
      rw [Real.sqrt_mul hα.le β, mul_inv]
      calc ((Real.sqrt α)⁻¹ * (Real.sqrt β)⁻¹) * (Real.sqrt β)⁻¹ * β
          = ((Real.sqrt β * Real.sqrt β)⁻¹ * β) * (Real.sqrt α)⁻¹ := by ring
        _ = (Real.sqrt α)⁻¹ := by rw [Real.mul_self_sqrt hβ.le, inv_mul_cancel₀ hβ.ne', one_mul]
    have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) h1; push_cast at hc
    rw [show ((Real.sqrt (α * β))⁻¹ : ℂ) * ((Real.sqrt β)⁻¹ : ℂ) * (Complex.I * (β : ℂ)) =
        Complex.I * ((Real.sqrt α)⁻¹ : ℂ) by linear_combination Complex.I * hc]

/-- Raising combination $\hat{J}_+ = \beta^{-1}\hat{x} + i\alpha^{-1}\hat{p}$. -/
def jPlus (α β : ℝ) (x p : A) : A := (β⁻¹ : ℂ) • x + (Complex.I * (α⁻¹ : ℂ)) • p
lemma jPlus_def (α β : ℝ) (x p : A) :
    jPlus α β x p = (β⁻¹ : ℂ) • x + (Complex.I * (α⁻¹ : ℂ)) • p := by rfl

/-- Lowering combination $\hat{J}_- = \beta^{-1}\hat{x} - i\alpha^{-1}\hat{p}$. -/
def jMinus (α β : ℝ) (x p : A) : A := (β⁻¹ : ℂ) • x - (Complex.I * (α⁻¹ : ℂ)) • p
lemma jMinus_def (α β : ℝ) (x p : A) :
    jMinus α β x p = (β⁻¹ : ℂ) • x - (Complex.I * (α⁻¹ : ℂ)) • p := by rfl

/-- Canonically scaled general-$(\alpha, \beta)$ raising operator. -/
def genJPlus (α β : ℝ) (x p : A) : A :=
  ((Real.sqrt (Real.sqrt (α * β)))⁻¹ : ℂ) •
    (((Real.sqrt β)⁻¹ : ℂ) • x + (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) • p)
lemma genJPlus_def (α β : ℝ) (x p : A) :
    genJPlus α β x p =
      ((Real.sqrt (Real.sqrt (α * β)))⁻¹ : ℂ) •
        (((Real.sqrt β)⁻¹ : ℂ) • x + (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) • p) := by rfl

/-- Canonically scaled general-$(\alpha, \beta)$ lowering operator. -/
def genJMinus (α β : ℝ) (x p : A) : A :=
  ((Real.sqrt (Real.sqrt (α * β)))⁻¹ : ℂ) •
    (((Real.sqrt β)⁻¹ : ℂ) • x - (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) • p)
lemma genJMinus_def (α β : ℝ) (x p : A) :
    genJMinus α β x p =
      ((Real.sqrt (Real.sqrt (α * β)))⁻¹ : ℂ) •
        (((Real.sqrt β)⁻¹ : ℂ) • x - (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) • p) := by rfl

/-- At equal positive parameters $\alpha = \beta > 0$, `genJPlus` reduces to `jPlus`. -/
theorem genJPlus_of_eq {α : ℝ} (hα : 0 < α) (x p : A) : genJPlus α α x p = jPlus α α x p := by
  have hs : Real.sqrt (α * α) = α := by rw [← sq, Real.sqrt_sq hα.le]
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ))
    (by rw [← mul_inv, Real.mul_self_sqrt hα.le] : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ = α⁻¹)
  push_cast at hc
  rw [genJPlus_def, jPlus_def, hs, smul_add, smul_smul, smul_smul]
  rw [hc, show ((Real.sqrt α)⁻¹ : ℂ) * (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) =
      Complex.I * (α⁻¹ : ℂ) by linear_combination Complex.I * hc]

/-- At equal positive parameters $\alpha = \beta > 0$, `genJMinus` reduces to `jMinus`. -/
theorem genJMinus_of_eq {α : ℝ} (hα : 0 < α) (x p : A) : genJMinus α α x p = jMinus α α x p := by
  simpa [genJPlus_def, genJMinus_def, jPlus_def, jMinus_def, smul_neg, sub_eq_add_neg] using
    genJPlus_of_eq hα x (-p)

private lemma comm_theta_lincomb (a b : ℂ) (x p θ : A) :
    θ * (a • x + b • p) - (a • x + b • p) * θ =
      a • (θ * x - x * θ) - b • (p * θ - θ * p) := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]; abel

private lemma comm_theta_jLin_aux {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (s₁ s₂ : ℂ) {x p θ : A}
    (hpθ : p * θ - θ * p = (Complex.I * (α : ℂ)) • x)
    (hθx : θ * x - x * θ = (s₁ * Complex.I * (β : ℂ)) • p) :
    θ * ((β⁻¹ : ℂ) • x + (s₂ * Complex.I * (α⁻¹ : ℂ)) • p) -
        ((β⁻¹ : ℂ) • x + (s₂ * Complex.I * (α⁻¹ : ℂ)) • p) * θ =
      s₂ • x + (s₁ * Complex.I) • p := by
  have hcα : (α⁻¹ : ℂ) * (α : ℂ) = 1 := by
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) (inv_mul_cancel₀ hα)
  have hcβ : (β⁻¹ : ℂ) * (β : ℂ) = 1 := by
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) (inv_mul_cancel₀ hβ)
  rw [comm_theta_lincomb, hθx, hpθ, smul_smul, smul_smul,
    show (β⁻¹ : ℂ) * (s₁ * Complex.I * (β : ℂ)) = s₁ * Complex.I by
      linear_combination (s₁ * Complex.I) * hcβ,
    show (s₂ * Complex.I * (α⁻¹ : ℂ)) * (Complex.I * (α : ℂ)) = -s₂ by
      calc _ = s₂ * (Complex.I * Complex.I) * ((α⁻¹ : ℂ) * (α : ℂ)) := by ring
        _ = -s₂ := by rw [Complex.I_mul_I, hcα]; ring]
  module

/-- Commutation relation `[\theta, \hat{J}_+] = \hat{x} + i\hat{p}`. -/
theorem comm_theta_jPlus {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {x p θ : A}
    (h : IsDeformedSu2Triple α β x p θ) :
    θ * jPlus α β x p - jPlus α β x p * θ = x + Complex.I • p := by
  rw [isDeformedSu2Triple_iff] at h
  simpa [jPlus_def] using comm_theta_jLin_aux hα hβ 1 1 h.2.1 (by simpa using h.2.2)

/-- Commutation relation `[\theta, \hat{J}_-] = -(\hat{x} - i\hat{p})`. -/
theorem comm_theta_jMinus {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {x p θ : A}
    (h : IsDeformedSu2Triple α β x p θ) :
    θ * jMinus α β x p - jMinus α β x p * θ = -(x - Complex.I • p) := by
  rw [isDeformedSu2Triple_iff] at h
  have haux := comm_theta_jLin_aux hα hβ 1 (-1) h.2.1 (by simpa using h.2.2)
  have hj : (β⁻¹ : ℂ) • x + (-1 * Complex.I * (α⁻¹ : ℂ)) • p = jMinus α β x p := by
    rw [jMinus_def]; module
  rw [hj, one_mul, neg_one_smul] at haux
  rw [haux]; abel

/-- Under `IsSignFlippedTriple`, $[\theta, \hat{J}_+] = \hat{x} - i\hat{p}$. -/
theorem comm_theta_jPlus_of_signFlipped {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {x p θ : A}
    (h : IsSignFlippedTriple α β x p θ) :
    θ * jPlus α β x p - jPlus α β x p * θ = x - Complex.I • p := by
  rw [isSignFlippedTriple_iff] at h
  simpa [jPlus_def, sub_eq_add_neg, neg_smul] using
    comm_theta_jLin_aux hα hβ (-1) 1 h.2.1 (by simpa [neg_mul, neg_smul] using h.2.2)

/-- When $\hat{p} \ne 0$ and $\alpha, \beta \ne 0$, `IsSignFlippedTriple` contradicts
`\label{mmm}`. -/
theorem comm_theta_jPlus_ne_of_signFlipped {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) {x p θ : A}
    (h : IsSignFlippedTriple α β x p θ) (hp : p ≠ 0) :
    θ * jPlus α β x p - jPlus α β x p * θ ≠ x + Complex.I • p := by
  rw [comm_theta_jPlus_of_signFlipped hα hβ h]; intro heq
  have hsub : ((-2 * Complex.I) : ℂ) • p = 0 := by
    calc ((-2 * Complex.I) : ℂ) • p = (x - Complex.I • p) - (x + Complex.I • p) := by module
      _ = 0 := sub_eq_zero.mpr heq
  exact hp ((smul_eq_zero.mp hsub).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))

/-- Equal-parameter raising bracket $[\theta, \hat{J}_+] = \alpha\hat{J}_+$. -/
theorem comm_theta_jPlus_of_eq {α : ℝ} {x p θ : A} (h : IsDeformedSu2Triple α α x p θ) :
    θ * jPlus α α x p - jPlus α α x p * θ = (α : ℂ) • jPlus α α x p := by
  rw [isDeformedSu2Triple_iff] at h
  rcases h with ⟨_, hpθ, hθx⟩
  rw [jPlus_def, comm_theta_lincomb, hθx, hpθ, smul_smul, smul_smul, smul_add, smul_smul,
    smul_smul]
  rw [show (α⁻¹ : ℂ) * (Complex.I * (α : ℂ)) = (α : ℂ) * (Complex.I * (α⁻¹ : ℂ)) by ring,
    show (Complex.I * (α⁻¹ : ℂ)) * (Complex.I * (α : ℂ)) = -((α : ℂ) * (α⁻¹ : ℂ)) by
      calc _ = (Complex.I * Complex.I) * ((α : ℂ) * (α⁻¹ : ℂ)) := by ring
        _ = -((α : ℂ) * (α⁻¹ : ℂ)) := by rw [Complex.I_mul_I]; ring]
  module

private lemma isDeformedSu2Triple_neg_p_neg_theta {α β : ℝ} {x p θ : A}
    (h : IsDeformedSu2Triple α β x p θ) : IsDeformedSu2Triple α β x (-p) (-θ) := by
  rw [isDeformedSu2Triple_iff] at h ⊢
  rcases h with ⟨hxp, hpθ, hθx⟩
  exact ⟨by rw [show x * -p - -p * x = -(x * p - p * x) by simp only [mul_neg, neg_mul]; abel,
      hxp, smul_neg],
    by rw [show -p * -θ - -θ * -p = p * θ - θ * p by simp only [neg_mul, mul_neg]; abel, hpθ],
    by rw [show -θ * x - x * -θ = -(θ * x - x * θ) by simp only [neg_mul, mul_neg]; abel,
      hθx, smul_neg]⟩

/-- Equal-parameter lowering bracket $[\theta, \hat{J}_-] = -\alpha\hat{J}_-$. -/
theorem comm_theta_jMinus_of_eq {α : ℝ} {x p θ : A} (h : IsDeformedSu2Triple α α x p θ) :
    θ * jMinus α α x p - jMinus α α x p * θ = -(α : ℂ) • jMinus α α x p := by
  have hplus := comm_theta_jPlus_of_eq (isDeformedSu2Triple_neg_p_neg_theta h)
  rw [show jPlus α α x (-p) = jMinus α α x p by
      rw [jPlus_def, jMinus_def, smul_neg, sub_eq_add_neg],
    neg_mul, mul_neg, sub_neg_eq_add] at hplus
  calc θ * jMinus α α x p - jMinus α α x p * θ
      = -(jMinus α α x p * θ + -(θ * jMinus α α x p)) := by abel
    _ = -(α : ℂ) • jMinus α α x p := by rw [add_comm, hplus, neg_smul]

/-- Equal-parameter ladder commutator $[\hat{J}_+, \hat{J}_-] = 2\alpha^{-2}\theta$. -/
theorem comm_jPlus_jMinus_of_eq {α : ℝ} {x p θ : A} (h : IsDeformedSu2Triple α α x p θ) :
    jPlus α α x p * jMinus α α x p - jMinus α α x p * jPlus α α x p =
      (2 * (α ^ 2)⁻¹ : ℂ) • θ := by
  rw [isDeformedSu2Triple_iff] at h
  rw [jPlus_def, jMinus_def, mul_add_sub_smul, mul_sub_add_smul]
  have hsub :
      (((α⁻¹ : ℂ) * (α⁻¹ : ℂ)) • x ^ 2 -
          ((Complex.I * (α⁻¹ : ℂ)) * (Complex.I * (α⁻¹ : ℂ))) • p ^ 2 -
          ((α⁻¹ : ℂ) * (Complex.I * (α⁻¹ : ℂ))) • (x * p - p * x)) -
        (((α⁻¹ : ℂ) * (α⁻¹ : ℂ)) • x ^ 2 -
          ((Complex.I * (α⁻¹ : ℂ)) * (Complex.I * (α⁻¹ : ℂ))) • p ^ 2 +
          ((α⁻¹ : ℂ) * (Complex.I * (α⁻¹ : ℂ))) • (x * p - p * x)) =
      (-(2 * (α⁻¹ : ℂ) * (Complex.I * (α⁻¹ : ℂ)))) • (x * p - p * x) := by module
  rw [hsub, h.1, smul_smul]; congr 1; push_cast
  calc -(2 * (α : ℂ)⁻¹ * (Complex.I * (α : ℂ)⁻¹)) * Complex.I
      = -2 * (Complex.I * Complex.I) * ((α : ℂ)⁻¹ * (α : ℂ)⁻¹) := by ring
    _ = 2 * ((α : ℂ) ^ 2)⁻¹ := by rw [Complex.I_mul_I, ← mul_inv, sq]; ring

/-- General-$(\alpha, \beta)$ raising bracket
$[\theta, \hat{J}_+^{\mathrm{gen}}] = \sqrt{\alpha\beta}\,\hat{J}_+^{\mathrm{gen}}$
for all $\alpha, \beta > 0$. -/
theorem comm_theta_genJPlus {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x p θ : A}
    (h : IsDeformedSu2Triple α β x p θ) :
    θ * genJPlus α β x p - genJPlus α β x p * θ =
      (Real.sqrt (α * β) : ℂ) • genJPlus α β x p := by
  rw [isDeformedSu2Triple_iff] at h
  rcases h with ⟨_, hpθ, hθx⟩
  have h1 : (Real.sqrt β)⁻¹ * β = Real.sqrt (α * β) * (Real.sqrt α)⁻¹ := by
    have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    rw [Real.sqrt_mul hα.le β]
    calc (Real.sqrt β)⁻¹ * β
        = (Real.sqrt β)⁻¹ * (Real.sqrt β * Real.sqrt β) := by rw [Real.mul_self_sqrt hβ.le]
      _ = Real.sqrt β := by rw [← mul_assoc, inv_mul_cancel₀ hsβ, one_mul]
      _ = (Real.sqrt α * Real.sqrt β) * (Real.sqrt α)⁻¹ := by
        rw [mul_comm (Real.sqrt α), mul_assoc, mul_inv_cancel₀ hsα, mul_one]
  have h2 : (Real.sqrt α)⁻¹ * α = Real.sqrt (α * β) * (Real.sqrt β)⁻¹ := by
    have hsα : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have hsβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    rw [Real.sqrt_mul hα.le β]
    calc (Real.sqrt α)⁻¹ * α
        = (Real.sqrt α)⁻¹ * (Real.sqrt α * Real.sqrt α) := by rw [Real.mul_self_sqrt hα.le]
      _ = Real.sqrt α := by rw [← mul_assoc, inv_mul_cancel₀ hsα, one_mul]
      _ = (Real.sqrt α * Real.sqrt β) * (Real.sqrt β)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hsβ, mul_one]
  have hc1 := congrArg (fun r : ℝ ↦ (r : ℂ)) h1; push_cast at hc1
  have hc2 := congrArg (fun r : ℝ ↦ (r : ℂ)) h2; push_cast at hc2
  rw [genJPlus_def, mul_smul_comm, smul_mul_assoc, ← smul_sub, comm_theta_lincomb, hθx, hpθ,
    smul_smul, smul_smul, smul_add, smul_smul, smul_smul,
    show ((Real.sqrt β)⁻¹ : ℂ) * (Complex.I * (β : ℂ)) =
        (Real.sqrt (α * β) : ℂ) * (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) by
      linear_combination Complex.I * hc1,
    show (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) * (Complex.I * (α : ℂ)) =
        -((Real.sqrt (α * β) : ℂ) * ((Real.sqrt β)⁻¹ : ℂ)) by
      calc (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) * (Complex.I * (α : ℂ))
          = (Complex.I * Complex.I) * (((Real.sqrt α)⁻¹ : ℂ) * (α : ℂ)) := by ring
        _ = -((Real.sqrt (α * β) : ℂ) * ((Real.sqrt β)⁻¹ : ℂ)) := by
          rw [Complex.I_mul_I, hc2]; ring]
  rw [neg_smul, sub_neg_eq_add, add_comm, ← smul_smul, ← smul_smul, ← smul_add, smul_comm]
  module

/-- General-$(\alpha, \beta)$ lowering bracket
$[\theta, \hat{J}_-^{\mathrm{gen}}] = -\sqrt{\alpha\beta}\,\hat{J}_-^{\mathrm{gen}}$
for all $\alpha, \beta > 0$. -/
theorem comm_theta_genJMinus {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x p θ : A}
    (h : IsDeformedSu2Triple α β x p θ) :
    θ * genJMinus α β x p - genJMinus α β x p * θ =
      -(Real.sqrt (α * β) : ℂ) • genJMinus α β x p := by
  have hplus := comm_theta_genJPlus hα hβ (isDeformedSu2Triple_neg_p_neg_theta h)
  rw [show genJPlus α β x (-p) = genJMinus α β x p by
      rw [genJPlus_def, genJMinus_def, smul_neg, sub_eq_add_neg],
    neg_mul, mul_neg, sub_neg_eq_add] at hplus
  calc θ * genJMinus α β x p - genJMinus α β x p * θ
      = -(genJMinus α β x p * θ + -(θ * genJMinus α β x p)) := by abel
    _ = -(Real.sqrt (α * β) : ℂ) • genJMinus α β x p := by rw [add_comm, hplus, neg_smul]

/-- General-$(\alpha, \beta)$ ladder commutator
$[\hat{J}_+^{\mathrm{gen}}, \hat{J}_-^{\mathrm{gen}}] = 2(\alpha\beta)^{-1}\theta$
for all $\alpha, \beta > 0$. -/
theorem comm_genJPlus_genJMinus {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {x p θ : A}
    (h : IsDeformedSu2Triple α β x p θ) :
    genJPlus α β x p * genJMinus α β x p - genJMinus α β x p * genJPlus α β x p =
      (2 * (α * β)⁻¹ : ℂ) • θ := by
  rw [isDeformedSu2Triple_iff] at h
  rw [genJPlus_def, genJMinus_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub,
    mul_add_sub_smul, mul_sub_add_smul]
  have hsub :
      ((((Real.sqrt β)⁻¹ : ℂ) * ((Real.sqrt β)⁻¹ : ℂ)) • x ^ 2 -
          ((Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) * (Complex.I * ((Real.sqrt α)⁻¹ : ℂ))) • p ^ 2 -
          (((Real.sqrt β)⁻¹ : ℂ) * (Complex.I * ((Real.sqrt α)⁻¹ : ℂ))) • (x * p - p * x)) -
        ((((Real.sqrt β)⁻¹ : ℂ) * ((Real.sqrt β)⁻¹ : ℂ)) • x ^ 2 -
          ((Complex.I * ((Real.sqrt α)⁻¹ : ℂ)) * (Complex.I * ((Real.sqrt α)⁻¹ : ℂ))) • p ^ 2 +
          (((Real.sqrt β)⁻¹ : ℂ) * (Complex.I * ((Real.sqrt α)⁻¹ : ℂ))) • (x * p - p * x)) =
      (-(2 * ((Real.sqrt β)⁻¹ : ℂ) * (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)))) •
        (x * p - p * x) := by module
  rw [hsub, h.1, smul_smul, smul_smul]; congr 1
  have hr : (Real.sqrt (Real.sqrt (α * β)))⁻¹ * (Real.sqrt (Real.sqrt (α * β)))⁻¹ *
      ((Real.sqrt β)⁻¹ * (Real.sqrt α)⁻¹) = (α * β)⁻¹ := by
    calc (Real.sqrt (Real.sqrt (α * β)))⁻¹ * (Real.sqrt (Real.sqrt (α * β)))⁻¹ *
          ((Real.sqrt β)⁻¹ * (Real.sqrt α)⁻¹)
        = (Real.sqrt (α * β))⁻¹ * (Real.sqrt (α * β))⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _), Real.sqrt_mul hα.le β,
            mul_inv, mul_comm (Real.sqrt α)⁻¹]
      _ = (α * β)⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (mul_pos hα hβ).le]
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hr; push_cast at hc
  calc (((Real.sqrt (Real.sqrt (α * β)))⁻¹ : ℂ) * ((Real.sqrt (Real.sqrt (α * β)))⁻¹ : ℂ)) *
        (-(2 * ((Real.sqrt β)⁻¹ : ℂ) * (Complex.I * ((Real.sqrt α)⁻¹ : ℂ)))) * Complex.I
      = -2 * (Complex.I * Complex.I) *
          ((((Real.sqrt (Real.sqrt (α * β)))⁻¹ : ℂ) *
            ((Real.sqrt (Real.sqrt (α * β)))⁻¹ : ℂ)) *
            (((Real.sqrt β)⁻¹ : ℂ) * ((Real.sqrt α)⁻¹ : ℂ))) := by ring
    _ = (2 * (α * β)⁻¹ : ℂ) := by rw [Complex.I_mul_I, hc]; push_cast; ring

private lemma comm_theta_x_sq_add_p_sq_of_eq {α : ℝ} {x p θ : A}
    (h : IsDeformedSu2Triple α α x p θ) : θ * (x ^ 2 + p ^ 2) = (x ^ 2 + p ^ 2) * θ := by
  rw [isDeformedSu2Triple_iff] at h
  rcases h with ⟨_, hpθ, hθx⟩
  refine sub_eq_zero.mp ?_
  rw [show θ * (x ^ 2 + p ^ 2) - (x ^ 2 + p ^ 2) * θ =
      (θ * x ^ 2 - x ^ 2 * θ) + (θ * p ^ 2 - p ^ 2 * θ) by simp only [mul_add, add_mul]; abel,
    comm_sq_right θ x, comm_sq_right θ p, hθx,
    show θ * p - p * θ = -((Complex.I * (α : ℂ)) • x) by rw [← neg_sub, hpθ]]
  simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]; abel

/-- Under `IsDeformedSu2Triple α α x p θ`, $\theta$ commutes with $\hat{J}^2$. -/
theorem comm_theta_jSqOfXP_of_eq {α : ℝ} {x p θ : A} (h : IsDeformedSu2Triple α α x p θ) :
    θ * jSqOfXP α α x p = jSqOfXP α α x p * θ := by
  rw [show jSqOfXP α α x p = (1 + 2 * α : ℂ) • (x ^ 2 + p ^ 2) + 1 by rw [jSqOfXP_def]; module,
    mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    comm_theta_x_sq_add_p_sq_of_eq h]

/-- Under `IsDeformedSu2Triple α α x p θ`, $\theta$ commutes with `sec4HamiltonianOfXP`. -/
theorem comm_theta_sec4HamiltonianOfXP_of_eq {α : ℝ} {x p θ : A}
    (h : IsDeformedSu2Triple α α x p θ) :
    θ * sec4HamiltonianOfXP α α x p = sec4HamiltonianOfXP α α x p * θ := by
  rw [show sec4HamiltonianOfXP α α x p =
      ((1 / 2 : ℂ) * (1 + α : ℂ)) • (x ^ 2 + p ^ 2) + (1 / 2 : ℂ) • 1 by
        rw [sec4HamiltonianOfXP_def]; module,
    mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one,
    one_mul, comm_theta_x_sq_add_p_sq_of_eq h]

/-- Quadratic Casimir element $C = \alpha\hat{x}^2 + \beta\hat{p}^2 + \theta^2$. -/
def su2Casimir (α β : ℝ) (x p θ : A) : A := (α : ℂ) • x ^ 2 + (β : ℂ) • p ^ 2 + θ ^ 2
lemma su2Casimir_def (α β : ℝ) (x p θ : A) :
    su2Casimir α β x p θ = (α : ℂ) • x ^ 2 + (β : ℂ) • p ^ 2 + θ ^ 2 := by rfl

private lemma casimir_comm_step {c₁ c₂ : ℂ} {u v w : A}
    (huv : u * v - v * u = -(Complex.I • (c₂ • w)))
    (hwv : w * v - v * w = (Complex.I * c₁) • u) :
    c₁ • (u ^ 2 * v - v * u ^ 2) + c₂ • (w ^ 2 * v - v * w ^ 2) = 0 := by
  rw [sq_comm_left u v, sq_comm_left w v, huv, hwv]
  simp only [mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_neg, smul_smul]
  module

private lemma sum_three_sq_comm (a b c : ℂ) (x p θ v : A) :
    (a • x ^ 2 + b • p ^ 2 + c • θ ^ 2) * v - v * (a • x ^ 2 + b • p ^ 2 + c • θ ^ 2) =
      a • (x ^ 2 * v - v * x ^ 2) + b • (p ^ 2 * v - v * p ^ 2) +
        c • (θ ^ 2 * v - v * θ ^ 2) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq, mul_assoc, smul_sub]; abel

private lemma sq_comm_self {R : Type*} [Ring R] (u : R) : u ^ 2 * u - u * u ^ 2 = 0 := by
  simp [sq, mul_assoc]

/-- `su2Casimir α β x p θ` commutes with `x` for all $\alpha, \beta \in \mathbb{R}$. -/
theorem su2Casimir_comm_x {α β : ℝ} {x p θ : A} (h : IsDeformedSu2Triple α β x p θ) :
    su2Casimir α β x p θ * x = x * su2Casimir α β x p θ := by
  rw [isDeformedSu2Triple_iff] at h
  refine sub_eq_zero.mp ?_
  have hs := sum_three_sq_comm (α : ℂ) (β : ℂ) 1 x p θ x
  rw [one_smul] at hs; rw [su2Casimir_def, hs, sq_comm_self, smul_zero, zero_add]
  exact casimir_comm_step (by rw [← neg_sub, h.1, one_smul]) h.2.2

/-- `su2Casimir α β x p θ` commutes with `p` for all $\alpha, \beta \in \mathbb{R}$. -/
theorem su2Casimir_comm_p {α β : ℝ} {x p θ : A} (h : IsDeformedSu2Triple α β x p θ) :
    su2Casimir α β x p θ * p = p * su2Casimir α β x p θ := by
  rw [isDeformedSu2Triple_iff] at h
  refine sub_eq_zero.mp ?_
  have hs := sum_three_sq_comm (α : ℂ) (β : ℂ) 1 x p θ p
  rw [one_smul] at hs; rw [su2Casimir_def, hs, sq_comm_self, smul_zero, add_zero, add_comm]
  exact casimir_comm_step (by rw [← neg_sub, h.2.1]; module) (by rw [h.1]; module)

/-- `su2Casimir α β x p θ` commutes with `θ` for all $\alpha, \beta \in \mathbb{R}$. -/
theorem su2Casimir_comm_theta {α β : ℝ} {x p θ : A} (h : IsDeformedSu2Triple α β x p θ) :
    su2Casimir α β x p θ * θ = θ * su2Casimir α β x p θ := by
  rw [isDeformedSu2Triple_iff] at h
  refine sub_eq_zero.mp ?_
  have hs := sum_three_sq_comm (α : ℂ) (β : ℂ) 1 x p θ θ
  rw [one_smul] at hs; rw [su2Casimir_def, hs, sq_comm_self, smul_zero, add_zero]
  exact casimir_comm_step (by rw [← neg_sub, h.2.2]; module) h.2.1

end LinearizedSu2Algebra

/-! ### Weight-shift theorems on arbitrary complex modules -/

section WeightShift

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Equal-parameter raising weight shift:
$\theta v = m v \implies \theta(\hat{J}_+ v) = (m + \alpha)\hat{J}_+ v$. -/
theorem theta_jPlus_of_eigenvec {α m : ℝ} {x p θ : V →ₗ[ℂ] V}
    (h : IsDeformedSu2Triple α α x p θ) {v : V} (hv : θ v = (m : ℂ) • v) :
    θ (jPlus α α x p v) = ((m + α : ℝ) : ℂ) • jPlus α α x p v := by
  have hcomm := LinearMap.congr_fun (comm_theta_jPlus_of_eq h) v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hcomm
  rw [hv, map_smul] at hcomm; rw [eq_add_of_sub_eq hcomm]; push_cast; module

/-- Equal-parameter lowering weight shift:
$\theta v = m v \implies \theta(\hat{J}_- v) = (m - \alpha)\hat{J}_- v$. -/
theorem theta_jMinus_of_eigenvec {α m : ℝ} {x p θ : V →ₗ[ℂ] V}
    (h : IsDeformedSu2Triple α α x p θ) {v : V} (hv : θ v = (m : ℂ) • v) :
    θ (jMinus α α x p v) = ((m - α : ℝ) : ℂ) • jMinus α α x p v := by
  have hcomm := LinearMap.congr_fun (comm_theta_jMinus_of_eq h) v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hcomm
  rw [hv, map_smul] at hcomm; rw [eq_add_of_sub_eq hcomm]; push_cast; module

/-- General-$(\alpha, \beta)$ raising weight shift on arbitrary complex modules:
$\theta v = m v \implies \theta(\hat{J}_+^{\mathrm{gen}} v) =
(m + \sqrt{\alpha\beta})\hat{J}_+^{\mathrm{gen}} v$. -/
theorem theta_genJPlus_of_eigenvec {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x p θ : V →ₗ[ℂ] V} (h : IsDeformedSu2Triple α β x p θ) {v : V}
    (hv : θ v = (m : ℂ) • v) :
    θ (genJPlus α β x p v) =
      ((m + Real.sqrt (α * β) : ℝ) : ℂ) • genJPlus α β x p v := by
  have hcomm := LinearMap.congr_fun (comm_theta_genJPlus hα hβ h) v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hcomm
  rw [hv, map_smul] at hcomm; rw [eq_add_of_sub_eq hcomm]; push_cast; module

/-- General-$(\alpha, \beta)$ lowering weight shift on arbitrary complex modules:
$\theta v = m v \implies \theta(\hat{J}_-^{\mathrm{gen}} v) =
(m - \sqrt{\alpha\beta})\hat{J}_-^{\mathrm{gen}} v$. -/
theorem theta_genJMinus_of_eigenvec {α β m : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {x p θ : V →ₗ[ℂ] V} (h : IsDeformedSu2Triple α β x p θ) {v : V}
    (hv : θ v = (m : ℂ) • v) :
    θ (genJMinus α β x p v) =
      ((m - Real.sqrt (α * β) : ℝ) : ℂ) • genJMinus α β x p v := by
  have hcomm := LinearMap.congr_fun (comm_theta_genJMinus hα hβ h) v
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at hcomm
  rw [hv, map_smul] at hcomm; rw [eq_add_of_sub_eq hcomm]; push_cast; module

end WeightShift

end Papers.arxiv_1211_0308

end

end

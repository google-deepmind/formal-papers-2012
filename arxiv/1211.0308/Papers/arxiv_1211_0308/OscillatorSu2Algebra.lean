/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_1211_0308.FockHamiltonian

/-!
# Section 4 Oscillator Algebra, $\theta(\hat{x}, \hat{p})$ Brackets, and Fock Specialization

Formalization of the first part of Section 4 of M. N. Hounkonnou, D. Ousmane Samary,
E. Baloïtcha, and S. Arjika, *$\theta(\hat{x}, \hat{p})$-deformation of the harmonic oscillator in
a $2D$-phase space* (`arXiv:1211.0308v1`, `main.tex`,
lines 590–648), proved in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_1211_0308.aOfXP`, `Papers.arxiv_1211_0308.aDagOfXP`,
  `Papers.arxiv_1211_0308.thetaOfXP`, `Papers.arxiv_1211_0308.sec4HamiltonianOfXP`,
  `Papers.arxiv_1211_0308.jSqOfXP`: standard oscillator combinations, deformation polynomial
  $\theta(\hat{x}, \hat{p})$, Section 4 Hamiltonian, and $\hat{J}^2$ in any associative
  $\mathbb{C}$-algebra.
* `Papers.arxiv_1211_0308.aOfXP_mul_aDagOfXP_eq_sec4HamiltonianOfXP`,
  `Papers.arxiv_1211_0308.aDagOfXP_mul_aOfXP_eq`: exact anti-normal vs. normal products under
  $[\hat{x}, \hat{p}] = i\theta(\hat{x}, \hat{p})$.
* `Papers.arxiv_1211_0308.comm_p_thetaOfXP`, `Papers.arxiv_1211_0308.comm_thetaOfXP_x`:
  exact anticommutator identities $[\hat{p}, \theta] = -i\alpha\{\hat{x}, \theta\}$ and
  $[\theta, \hat{x}] = -i\beta\{\hat{p}, \theta\}$.
* `Papers.arxiv_1211_0308.thetaOfXP_mul_jSqOfXP_of_eq`,
  `Papers.arxiv_1211_0308.jSqOfXP_mul_sec4HamiltonianOfXP_of_eq`: equal-parameter commutativity
  of $\theta$, $\hat{J}^2$, and $\hat{H}$.
* `Papers.arxiv_1211_0308.aCore`, `Papers.arxiv_1211_0308.aDagCore`,
  `Papers.arxiv_1211_0308.thetaCore`, `Papers.arxiv_1211_0308.sec4HamiltonianCore`,
  `Papers.arxiv_1211_0308.jSqCore`, `Papers.arxiv_1211_0308.thetaCore_isSymmetric`,
  `Papers.arxiv_1211_0308.thetaCore_eq_one_add_smul_hamiltonianCore`,
  `Papers.arxiv_1211_0308.thetaCore_fockBasis`,
  `Papers.arxiv_1211_0308.thetaCore_mul_jSqCore_of_eq`,
  `Papers.arxiv_1211_0308.jSqCore_mul_sec4HamiltonianCore_of_eq`,
  `Papers.arxiv_1211_0308.erratum6a_aDag_mul_a_fock_witness`,
  `Papers.arxiv_1211_0308.erratum6b_anticommutator_sign_fock_witness`,
  `Papers.arxiv_1211_0308.thetaCore_mul_jSqCore_ne_quarter_ninth`: Fock specialization on
  `fockCore`, diagonalization of $\theta$, and disproof witnesses.

## Source correspondence

Corresponds to `main.tex` (Section 4, lines 590–648):
* Lines 591–600: `aOfXP`, `aDagOfXP`, `sec4HamiltonianOfXP`,
  `aOfXP_mul_aDagOfXP_eq_sec4HamiltonianOfXP`, `aDagOfXP_mul_aOfXP_eq`,
  `sec4HamiltonianOfXP_neg_one_neg_one`.
* Lines 613–620: `comm_p_thetaOfXP`, `comm_thetaOfXP_x`,
  `erratum6b_anticommutator_sign_fock_witness`.
* Lines 642–643: `jSqOfXP`, `thetaOfXP_mul_jSqOfXP_of_eq`,
  `jSqOfXP_mul_sec4HamiltonianOfXP_of_eq`, `thetaCore_mul_jSqCore_of_eq`,
  `jSqCore_mul_sec4HamiltonianCore_of_eq`, `thetaCore_mul_jSqCore_ne_quarter_ninth`.

## Formalization Notes

1. **Normal vs. anti-normal product (`arXiv:1211.0308v1`, lines 592–598)**: line 598 equals
   $\hat{a}\hat{a}^\dagger$ rather than $\hat{a}^\dagger\hat{a}$
   (`erratum6a_aDag_mul_a_fock_witness`).
2. **Anticommutator sign and equal-parameter commutativity (`arXiv:1211.0308v1`,
   lines 614–620, 642–643)**: exact associative algebra yields
   $[\hat{p}, \theta] = -i\alpha\{\hat{x}, \theta\}$ rather than $+i\alpha\{\hat{x}, \theta\}$
   (`erratum6b_anticommutator_sign_fock_witness`), and `thetaCore` fails to commute with
   `jSqCore` for $\alpha \ne \beta$ (`thetaCore_mul_jSqCore_ne_quarter_ninth`).
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_1211_0308

/-! ### Standard oscillator combinations and exact $\theta(\hat{x}, \hat{p})$ algebra -/

section OscillatorAlgebra

private lemma sq_comm_left {R : Type*} [Ring R] (u v : R) :
    u ^ 2 * v - v * u ^ 2 = u * (u * v - v * u) + (u * v - v * u) * u := by
  simp only [sq, sub_mul, mul_sub, mul_assoc]; abel

private lemma comm_sq_right {R : Type*} [Ring R] (u v : R) :
    u * v ^ 2 - v ^ 2 * u = (u * v - v * u) * v + v * (u * v - v * u) := by
  simp only [sq, sub_mul, mul_sub, mul_assoc]; abel

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Standard oscillator combination $\hat{a} = \frac{1}{\sqrt{2}}(\hat{x} + i\hat{p})$. -/
def aOfXP (x p : A) : A := ((Real.sqrt 2)⁻¹ : ℂ) • (x + Complex.I • p)
lemma aOfXP_def (x p : A) : aOfXP x p = ((Real.sqrt 2)⁻¹ : ℂ) • (x + Complex.I • p) := by rfl

/-- Standard oscillator combination $\hat{a}^\dagger = \frac{1}{\sqrt{2}}(\hat{x} - i\hat{p})$. -/
def aDagOfXP (x p : A) : A := ((Real.sqrt 2)⁻¹ : ℂ) • (x - Complex.I • p)
lemma aDagOfXP_def (x p : A) :
    aDagOfXP x p = ((Real.sqrt 2)⁻¹ : ℂ) • (x - Complex.I • p) := by rfl

/-- Deformation polynomial $\theta(\hat{x}, \hat{p}) = 1 + \alpha\hat{x}^2 + \beta\hat{p}^2$. -/
def thetaOfXP (α β : ℝ) (x p : A) : A := 1 + (α : ℂ) • x ^ 2 + (β : ℂ) • p ^ 2
lemma thetaOfXP_def (α β : ℝ) (x p : A) :
    thetaOfXP α β x p = 1 + (α : ℂ) • x ^ 2 + (β : ℂ) • p ^ 2 := by rfl

/-- Section 4 Hamiltonian
$\hat{H} = \frac{1}{2}[(1+\alpha)\hat{x}^2 + (1+\beta)\hat{p}^2 + 1]$. -/
def sec4HamiltonianOfXP (α β : ℝ) (x p : A) : A :=
  (1 / 2 : ℂ) • ((1 + α : ℂ) • x ^ 2 + (1 + β : ℂ) • p ^ 2 + 1)
lemma sec4HamiltonianOfXP_def (α β : ℝ) (x p : A) :
    sec4HamiltonianOfXP α β x p =
      (1 / 2 : ℂ) • ((1 + α : ℂ) • x ^ 2 + (1 + β : ℂ) • p ^ 2 + 1) := by rfl

/-- Operator $\hat{J}^2 = (1 + 2\alpha)\hat{x}^2 + (1 + 2\beta)\hat{p}^2 + 1$. -/
def jSqOfXP (α β : ℝ) (x p : A) : A :=
  (1 + 2 * α : ℂ) • x ^ 2 + (1 + 2 * β : ℂ) • p ^ 2 + 1
lemma jSqOfXP_def (α β : ℝ) (x p : A) :
    jSqOfXP α β x p = (1 + 2 * α : ℂ) • x ^ 2 + (1 + 2 * β : ℂ) • p ^ 2 + 1 := by rfl

/-- At $\alpha = -1$ and $\beta = -1$, `sec4HamiltonianOfXP` reduces to $\frac{1}{2}\cdot 1$. -/
@[simp, grind =]
theorem sec4HamiltonianOfXP_neg_one_neg_one (x p : A) :
    sec4HamiltonianOfXP (-1) (-1) x p = (1 / 2 : ℂ) • 1 := by
  rw [sec4HamiltonianOfXP_def]; push_cast; simp

private lemma inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  simpa using congrArg (fun r : ℝ ↦ (r : ℂ)) (show (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num)

private lemma mul_add_sub_smul (a c : ℂ) (x p : A) :
    (a • x + c • p) * (a • x - c • p) =
      (a * a) • x ^ 2 - (c * c) • p ^ 2 - (a * c) • (x * p - p * x) := by
  simp only [add_mul, mul_sub, smul_mul_smul_comm, smul_sub, sq, mul_comm c a]; abel

private lemma mul_sub_add_smul (a c : ℂ) (x p : A) :
    (a • x - c • p) * (a • x + c • p) =
      (a * a) • x ^ 2 - (c * c) • p ^ 2 + (a * c) • (x * p - p * x) := by
  simp only [sub_mul, mul_add, smul_mul_smul_comm, smul_sub, sq, mul_comm c a]; abel

/-- Under $[\hat{x}, \hat{p}] = i\theta(\hat{x}, \hat{p})$, the anti-normal product
$\hat{a}\hat{a}^\dagger$ equals `sec4HamiltonianOfXP α β x p`. -/
theorem aOfXP_mul_aDagOfXP_eq_sec4HamiltonianOfXP {α β : ℝ} {x p : A}
    (hcomm : x * p - p * x = Complex.I • thetaOfXP α β x p) :
    aOfXP x p * aDagOfXP x p = sec4HamiltonianOfXP α β x p := by
  rw [aOfXP_def, aDagOfXP_def, smul_mul_smul_comm, inv_sqrt_two_mul_self_complex,
    sec4HamiltonianOfXP_def]
  congr 1
  have hexp := mul_add_sub_smul (1 : ℂ) Complex.I x p
  rw [one_smul, one_mul, one_mul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add] at hexp
  rw [hexp, hcomm, thetaOfXP_def, smul_smul, Complex.I_mul_I, neg_one_smul]; module

/-- Under $[\hat{x}, \hat{p}] = i\theta(\hat{x}, \hat{p})$, the normal-ordered product is
$\hat{a}^\dagger\hat{a} = \frac{1}{2}[(1-\alpha)\hat{x}^2 + (1-\beta)\hat{p}^2 - 1]$. -/
theorem aDagOfXP_mul_aOfXP_eq {α β : ℝ} {x p : A}
    (hcomm : x * p - p * x = Complex.I • thetaOfXP α β x p) :
    aDagOfXP x p * aOfXP x p =
      (1 / 2 : ℂ) • ((1 - α : ℂ) • x ^ 2 + (1 - β : ℂ) • p ^ 2 - 1) := by
  rw [aDagOfXP_def, aOfXP_def, smul_mul_smul_comm, inv_sqrt_two_mul_self_complex]
  congr 1
  have hexp := mul_sub_add_smul (1 : ℂ) Complex.I x p
  rw [one_smul, one_mul, one_mul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add] at hexp
  rw [hexp, hcomm, thetaOfXP_def, smul_smul, Complex.I_mul_I, neg_one_smul]; module

/-- Exact anticommutator identity
$[\hat{p}, \theta] = -i\alpha(\hat{x}\theta + \theta\hat{x})$. -/
theorem comm_p_thetaOfXP {α β : ℝ} {x p : A}
    (hcomm : x * p - p * x = Complex.I • thetaOfXP α β x p) :
    p * thetaOfXP α β x p - thetaOfXP α β x p * p =
      -(Complex.I * (α : ℂ)) • (x * thetaOfXP α β x p + thetaOfXP α β x p * x) := by
  have hpθ :
      p * thetaOfXP α β x p - thetaOfXP α β x p * p = (α : ℂ) • (p * x ^ 2 - x ^ 2 * p) := by
    rw [thetaOfXP_def]
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sq,
      mul_assoc, smul_sub]
    abel
  rw [hpθ, comm_sq_right p x, show p * x - x * p = -(Complex.I • thetaOfXP α β x p) by
    rw [← neg_sub, hcomm]]
  simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, smul_smul]
  module

/-- Exact anticommutator identity $[\theta, \hat{x}] = -i\beta(\hat{p}\theta + \theta\hat{p})$. -/
theorem comm_thetaOfXP_x {α β : ℝ} {x p : A}
    (hcomm : x * p - p * x = Complex.I • thetaOfXP α β x p) :
    thetaOfXP α β x p * x - x * thetaOfXP α β x p =
      -(Complex.I * (β : ℂ)) • (p * thetaOfXP α β x p + thetaOfXP α β x p * p) := by
  have hθx :
      thetaOfXP α β x p * x - x * thetaOfXP α β x p = (β : ℂ) • (p ^ 2 * x - x * p ^ 2) := by
    rw [thetaOfXP_def]
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sq,
      mul_assoc, smul_sub]
    abel
  rw [hθx, sq_comm_left p x, show p * x - x * p = -(Complex.I • thetaOfXP α β x p) by
    rw [← neg_sub, hcomm]]
  simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, smul_smul]
  module

private lemma affine_comm (a b c d : ℂ) (s : A) :
    (a • s + b • 1) * (c • s + d • 1) = (c • s + d • 1) * (a • s + b • 1) := by
  simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, mul_comm c a, mul_comm d a,
    mul_comm c b, mul_comm d b]; abel

/-- Equal-parameter commutativity of $\theta(\hat{x}, \hat{p})$ and $\hat{J}^2$. -/
theorem thetaOfXP_mul_jSqOfXP_of_eq (α : ℝ) (x p : A) :
    thetaOfXP α α x p * jSqOfXP α α x p = jSqOfXP α α x p * thetaOfXP α α x p := by
  rw [show thetaOfXP α α x p = (α : ℂ) • (x ^ 2 + p ^ 2) + (1 : ℂ) • 1 by
      rw [thetaOfXP_def]; module,
    show jSqOfXP α α x p = (1 + 2 * α : ℂ) • (x ^ 2 + p ^ 2) + (1 : ℂ) • 1 by
      rw [jSqOfXP_def]; module]
  exact affine_comm _ _ _ _ _

/-- Equal-parameter commutativity of $\hat{J}^2$ and `sec4HamiltonianOfXP`. -/
theorem jSqOfXP_mul_sec4HamiltonianOfXP_of_eq (α : ℝ) (x p : A) :
    jSqOfXP α α x p * sec4HamiltonianOfXP α α x p =
      sec4HamiltonianOfXP α α x p * jSqOfXP α α x p := by
  rw [show jSqOfXP α α x p = (1 + 2 * α : ℂ) • (x ^ 2 + p ^ 2) + (1 : ℂ) • 1 by
      rw [jSqOfXP_def]; module,
    show sec4HamiltonianOfXP α α x p =
      ((1 / 2 : ℂ) * (1 + α : ℂ)) • (x ^ 2 + p ^ 2) + (1 / 2 : ℂ) • 1 by
        rw [sec4HamiltonianOfXP_def]; module]
  exact affine_comm _ _ _ _ _

end OscillatorAlgebra

/-! ### Specialization on `fockCore`, diagonalization of $\theta$, and Fock witnesses -/

section FockSpecialization

/-- Standard combination $\hat{a} = \frac{1}{\sqrt{2}}(\hat{x} + i\hat{p})$ on `fockCore`. -/
def aCore (α β : ℝ) : fockCore →ₗ[ℂ] fockCore := aOfXP (posOpCore α β) (momOpCore α β)
lemma aCore_def (α β : ℝ) : aCore α β = aOfXP (posOpCore α β) (momOpCore α β) := by rfl

/-- Standard combination $\hat{a}^\dagger$ on `fockCore`. -/
def aDagCore (α β : ℝ) : fockCore →ₗ[ℂ] fockCore := aDagOfXP (posOpCore α β) (momOpCore α β)
lemma aDagCore_def (α β : ℝ) : aDagCore α β = aDagOfXP (posOpCore α β) (momOpCore α β) := by rfl

/-- Deformation operator $\theta(\hat{x}, \hat{p})$ on `fockCore`. -/
def thetaCore (α β : ℝ) : fockCore →ₗ[ℂ] fockCore := thetaOfXP α β (posOpCore α β) (momOpCore α β)
lemma thetaCore_def (α β : ℝ) :
    thetaCore α β = thetaOfXP α β (posOpCore α β) (momOpCore α β) := by rfl

/-- Explicit Section 4 Hamiltonian on `fockCore`. -/
def sec4HamiltonianCore (α β : ℝ) : fockCore →ₗ[ℂ] fockCore :=
  sec4HamiltonianOfXP α β (posOpCore α β) (momOpCore α β)
lemma sec4HamiltonianCore_def (α β : ℝ) :
    sec4HamiltonianCore α β = sec4HamiltonianOfXP α β (posOpCore α β) (momOpCore α β) := by rfl

/-- Squared angular-momentum operator $\hat{J}^2$ on `fockCore`. -/
def jSqCore (α β : ℝ) : fockCore →ₗ[ℂ] fockCore := jSqOfXP α β (posOpCore α β) (momOpCore α β)
lemma jSqCore_def (α β : ℝ) : jSqCore α β = jSqOfXP α β (posOpCore α β) (momOpCore α β) := by rfl

/-- Symmetry of `thetaCore α β` on `fockCore`. -/
theorem thetaCore_isSymmetric (α β : ℝ) : (thetaCore α β).IsSymmetric := by
  rw [thetaCore_def, thetaOfXP_def]
  exact (LinearMap.IsSymmetric.one.add
      (((posOpCore_isSymmetric α β).pow 2).smul (Complex.conj_ofReal _))).add
    (((momOpCore_isSymmetric α β).pow 2).smul (Complex.conj_ofReal _))

private lemma add_sq_sub_sub_sq {R : Type*} [Ring R] [Module ℂ R] (c : ℂ) (u v : R) :
    c • ((u + v) * (u + v)) + (-c) • ((u - v) * (u - v)) = (2 * c) • (v * u + u * v) := by
  simp only [add_mul, mul_add, sub_mul, mul_sub]; module

/-- Exact diagonalization $\theta(\hat{x}, \hat{p}) = 1 + \frac{q - 1}{2}\hat{H}_q$ on
`fockCore`. -/
theorem thetaCore_eq_one_add_smul_hamiltonianCore {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α * β < 1) :
    thetaCore α β =
      1 + (((qParam α β - 1) / 2 : ℝ) : ℂ) • hamiltonianCore (qParam α β) := by
  have hq1 : qParam α β - 1 ≠ 0 := sub_ne_zero.mpr (qParam_ne_one hα hβ hαβ)
  have hcα : (α : ℂ) * ((mAlpha α β : ℂ)⁻¹ * (mAlpha α β : ℂ)⁻¹) =
      (((qParam α β - 1) / 4 : ℝ) : ℂ) := by
    have hsq := mAlpha_sq_eq_four_mul_div hα hβ hαβ
    have hm : mAlpha α β ≠ 0 := (mAlpha_pos hα hβ hαβ).ne'
    simpa using congrArg (fun r : ℝ ↦ (r : ℂ))
      (show α * ((mAlpha α β)⁻¹ * (mAlpha α β)⁻¹) = (qParam α β - 1) / 4 by
        field_simp [hm, hq1] at hsq ⊢; linarith)
  have hcβ :
      (β : ℂ) * ((Complex.I * (mBeta α β : ℂ)⁻¹) * (Complex.I * (mBeta α β : ℂ)⁻¹)) =
        -(((qParam α β - 1) / 4 : ℝ) : ℂ) := by
    have hsq := mBeta_sq_eq_four_mul_div hα hβ hαβ
    have hm : mBeta α β ≠ 0 := (mBeta_pos hα hβ hαβ).ne'
    have hrc := congrArg (fun r : ℝ ↦ (r : ℂ))
      (show β * ((mBeta α β)⁻¹ * (mBeta α β)⁻¹) = (qParam α β - 1) / 4 by
        field_simp [hm, hq1] at hsq ⊢; linarith)
    push_cast at hrc ⊢
    calc (β : ℂ) * ((Complex.I * (mBeta α β : ℂ)⁻¹) * (Complex.I * (mBeta α β : ℂ)⁻¹))
        = (Complex.I * Complex.I) * ((β : ℂ) * ((mBeta α β : ℂ)⁻¹ * (mBeta α β : ℂ)⁻¹)) := by ring
      _ = -((qParam α β - 1 : ℂ) / 4) := by rw [Complex.I_mul_I, hrc]; ring
  rw [thetaCore_def, thetaOfXP_def, posOpCore_def, momOpCore_def, hamiltonianCore_def, sq, sq,
    smul_mul_smul_comm, smul_mul_smul_comm, smul_smul, smul_smul, hcα, hcβ, add_assoc,
    add_sq_sub_sub_sq (((qParam α β - 1) / 4 : ℝ) : ℂ) (createCore (qParam α β))
      (annihilCore (qParam α β)),
    show 2 * (((qParam α β - 1) / 4 : ℝ) : ℂ) = (((qParam α β - 1) / 2 : ℝ) : ℂ) by
      push_cast; ring]
  rfl

/-- Fock-basis eigenvalue equation
$\theta(\hat{x}, \hat{p})|n, q\rangle = \frac{q^n(1 + q)}{2}|n, q\rangle$. -/
theorem thetaCore_fockBasis {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β < 1) (n : ℕ) :
    thetaCore α β (fockBasisCore n) =
      ((qParam α β ^ n * (1 + qParam α β) / 2 : ℝ) : ℂ) • fockBasisCore n := by
  have h1q : 1 - qParam α β ≠ 0 := sub_ne_zero.mpr (qParam_ne_one hα hβ hαβ).symm
  rw [thetaCore_eq_one_add_smul_hamiltonianCore hα hβ hαβ, LinearMap.add_apply,
    one_apply_eq_self, LinearMap.smul_apply,
    hamiltonianCore_fockBasis (qParam_pos hα hβ hαβ).le n, smul_smul]
  have hscalar : (1 : ℝ) + (qParam α β - 1) / 2 *
      (QAnalogue.qInt (qParam α β) n + QAnalogue.qInt (qParam α β) (n + 1)) =
      qParam α β ^ n * (1 + qParam α β) / 2 := by
    rw [qInt_qParam_eq_one_sub_pow_div hα hβ hαβ n,
      qInt_qParam_eq_one_sub_pow_div hα hβ hαβ (n + 1), pow_succ]; field_simp [h1q]; ring
  calc fockBasisCore n +
        ((((qParam α β - 1) / 2 : ℝ) : ℂ) *
          ((QAnalogue.qInt (qParam α β) n + QAnalogue.qInt (qParam α β) (n + 1) : ℝ) : ℂ)) •
          fockBasisCore n
      = (((1 + (qParam α β - 1) / 2 *
          (QAnalogue.qInt (qParam α β) n + QAnalogue.qInt (qParam α β) (n + 1)) : ℝ) : ℂ)) •
          fockBasisCore n := by push_cast; rw [add_smul, one_smul]
    _ = ((qParam α β ^ n * (1 + qParam α β) / 2 : ℝ) : ℂ) • fockBasisCore n := by rw [hscalar]

/-- Equal-parameter Fock commutativity of `thetaCore` and `jSqCore`. -/
theorem thetaCore_mul_jSqCore_of_eq (α : ℝ) :
    thetaCore α α * jSqCore α α = jSqCore α α * thetaCore α α := by
  rw [thetaCore_def, jSqCore_def]; exact thetaOfXP_mul_jSqOfXP_of_eq α _ _

/-- Equal-parameter Fock commutativity of `jSqCore` and `sec4HamiltonianCore`. -/
theorem jSqCore_mul_sec4HamiltonianCore_of_eq (α : ℝ) :
    jSqCore α α * sec4HamiltonianCore α α = sec4HamiltonianCore α α * jSqCore α α := by
  rw [jSqCore_def, sec4HamiltonianCore_def]; exact jSqOfXP_mul_sec4HamiltonianOfXP_of_eq α _ _

private lemma half_half_fock_evals :
    posOpCore (1 / 2) (1 / 2) (fockBasisCore 0) = fockBasisCore 1 ∧
      momOpCore (1 / 2) (1 / 2) (fockBasisCore 0) = Complex.I • fockBasisCore 1 ∧
      thetaCore (1 / 2) (1 / 2) (fockBasisCore 0) = (2 : ℂ) • fockBasisCore 0 ∧
      thetaCore (1 / 2) (1 / 2) (fockBasisCore 1) = (6 : ℂ) • fockBasisCore 1 := by
  have hα : (0 : ℝ) < 1 / 2 := by norm_num
  have hαβ : (1 / 2 : ℝ) * (1 / 2) < 1 := by norm_num
  refine ⟨by rw [posOpCore_fockBasis_zero, mAlpha_half_half]; simp,
    by rw [momOpCore_fockBasis_zero, mBeta_half_half]; simp,
    by rw [thetaCore_fockBasis hα hα hαβ 0, qParam_half_half]; norm_num,
    by rw [thetaCore_fockBasis hα hα hαβ 1, qParam_half_half]; norm_num⟩

/-- Disproof witness for $\hat{H} = \hat{a}^\dagger\hat{a}$ at $\alpha = \beta = \frac{1}{2}$:
$\hat{a}^\dagger\hat{a}|0, 3\rangle = 0$ whereas `sec4HamiltonianCore` gives
$2|0, 3\rangle \ne 0$. -/
theorem erratum6a_aDag_mul_a_fock_witness :
    (aDagCore (1 / 2) (1 / 2) * aCore (1 / 2) (1 / 2)) (fockBasisCore 0) = 0 ∧
      sec4HamiltonianCore (1 / 2) (1 / 2) (fockBasisCore 0) = (2 : ℂ) • fockBasisCore 0 ∧
      (aDagCore (1 / 2) (1 / 2) * aCore (1 / 2) (1 / 2)) (fockBasisCore 0) ≠
        sec4HamiltonianCore (1 / 2) (1 / 2) (fockBasisCore 0) := by
  obtain ⟨hx0, hp0, hθ0, _⟩ := half_half_fock_evals
  have ha0 : aCore (1 / 2) (1 / 2) (fockBasisCore 0) = 0 := by
    rw [aCore_def, aOfXP_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      hx0, hp0, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]
  have hada : (aDagCore (1 / 2) (1 / 2) * aCore (1 / 2) (1 / 2)) (fockBasisCore 0) = 0 := by
    rw [mul_apply_eq_comp, ha0, map_zero]
  have hH0 :
      sec4HamiltonianCore (1 / 2) (1 / 2) (fockBasisCore 0) = (2 : ℂ) • fockBasisCore 0 := by
    have hH_eq : sec4HamiltonianCore (1 / 2) (1 / 2) =
        (3 / 2 : ℂ) • thetaCore (1 / 2) (1 / 2) - (1 : ℂ) • 1 := by
      rw [sec4HamiltonianCore_def, sec4HamiltonianOfXP_def, thetaCore_def, thetaOfXP_def]
      push_cast; module
    rw [hH_eq, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, hθ0]
    module
  refine ⟨hada, hH0, ?_⟩
  rw [hada, hH0]; exact fun h ↦
    fockBasisCore_ne_zero 0 ((smul_eq_zero.mp h.symm).resolve_left (by norm_num))

/-- Disproof witness for $[\hat{p}, \theta] = +i\alpha\{\hat{x}, \theta\}$ and for the exactness
of $[\theta, \hat{x}] = -i\beta\hat{p}$ on `fockCore` at $\alpha = \beta = \frac{1}{2}$. -/
theorem erratum6b_anticommutator_sign_fock_witness :
    (momOpCore (1 / 2) (1 / 2) * thetaCore (1 / 2) (1 / 2) -
          thetaCore (1 / 2) (1 / 2) * momOpCore (1 / 2) (1 / 2))
        (fockBasisCore 0) ≠
      (Complex.I * (1 / 2 : ℂ)) •
        ((posOpCore (1 / 2) (1 / 2) * thetaCore (1 / 2) (1 / 2) +
            thetaCore (1 / 2) (1 / 2) * posOpCore (1 / 2) (1 / 2))
          (fockBasisCore 0)) ∧
    (thetaCore (1 / 2) (1 / 2) * posOpCore (1 / 2) (1 / 2) -
          posOpCore (1 / 2) (1 / 2) * thetaCore (1 / 2) (1 / 2))
        (fockBasisCore 0) ≠
      -(Complex.I * (1 / 2 : ℂ)) • momOpCore (1 / 2) (1 / 2) (fockBasisCore 0) := by
  obtain ⟨hx0, hp0, hθ0, hθ1⟩ := half_half_fock_evals
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hlhs : (momOpCore (1 / 2) (1 / 2) * thetaCore (1 / 2) (1 / 2) -
          thetaCore (1 / 2) (1 / 2) * momOpCore (1 / 2) (1 / 2)) (fockBasisCore 0) =
        (-4 * Complex.I) • fockBasisCore 1 := by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, hθ0, hp0, map_smul, hθ1]; module
    have hrhs : (Complex.I * (1 / 2 : ℂ)) •
          ((posOpCore (1 / 2) (1 / 2) * thetaCore (1 / 2) (1 / 2) +
              thetaCore (1 / 2) (1 / 2) * posOpCore (1 / 2) (1 / 2)) (fockBasisCore 0)) =
        (4 * Complex.I) • fockBasisCore 1 := by
      simp only [LinearMap.add_apply, mul_apply_eq_comp, hθ0, hx0, map_smul, hθ1]; module
    rw [hlhs, hrhs] at heq
    have hsub : ((-8 : ℂ) * Complex.I) • fockBasisCore 1 = 0 := by
      calc ((-8 : ℂ) * Complex.I) • fockBasisCore 1
          = (-4 * Complex.I) • fockBasisCore 1 - (4 * Complex.I) • fockBasisCore 1 := by module
        _ = 0 := sub_eq_zero.mpr heq
    exact fockBasisCore_ne_zero 1
      ((smul_eq_zero.mp hsub).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero))
  · have hlhs : (thetaCore (1 / 2) (1 / 2) * posOpCore (1 / 2) (1 / 2) -
          posOpCore (1 / 2) (1 / 2) * thetaCore (1 / 2) (1 / 2)) (fockBasisCore 0) =
        (4 : ℂ) • fockBasisCore 1 := by
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, hθ0, hx0, map_smul, hθ1]; module
    have hrhs : -(Complex.I * (1 / 2 : ℂ)) • momOpCore (1 / 2) (1 / 2) (fockBasisCore 0) =
        (1 / 2 : ℂ) • fockBasisCore 1 := by
      rw [hp0, smul_smul, show -(Complex.I * (1 / 2 : ℂ)) * Complex.I = 1 / 2 by
        calc _ = -(Complex.I * Complex.I) * (1 / 2 : ℂ) := by ring
          _ = 1 / 2 := by rw [Complex.I_mul_I]; ring]
    rw [hlhs, hrhs] at heq
    have hsub : (7 / 2 : ℂ) • fockBasisCore 1 = 0 := by
      calc (7 / 2 : ℂ) • fockBasisCore 1
          = (4 : ℂ) • fockBasisCore 1 - (1 / 2 : ℂ) • fockBasisCore 1 := by module
        _ = 0 := sub_eq_zero.mpr heq
    exact fockBasisCore_ne_zero 1 ((smul_eq_zero.mp hsub).resolve_left (by norm_num))

private lemma sq_op_inner_two_zero (α β : ℝ) :
    let s : ℂ := (Real.sqrt (QAnalogue.qInt (qParam α β) 2) : ℂ)
    ⟪fockBasisCore 2, (posOpCore α β ^ 2) (fockBasisCore 0)⟫_ℂ =
        ((mAlpha α β : ℂ)⁻¹ * (mAlpha α β : ℂ)⁻¹) * s ∧
      ⟪fockBasisCore 2, (momOpCore α β ^ 2) (fockBasisCore 0)⟫_ℂ =
        -((mBeta α β : ℂ)⁻¹ * (mBeta α β : ℂ)⁻¹) * s := by
  let s : ℂ := (Real.sqrt (QAnalogue.qInt (qParam α β) 2) : ℂ)
  have hq1 : QAnalogue.qInt (qParam α β) 1 = 1 := QAnalogue.qInt_one_right _
  refine ⟨?_, ?_⟩
  · rw [sq, mul_apply_eq_comp, posOpCore_fockBasis_zero, hq1, Real.sqrt_one, Complex.ofReal_one,
      mul_one, map_smul, inner_smul_right (E := fockCore), posOpCore_matrixElement]
    simp [mul_assoc]
  · rw [sq, mul_apply_eq_comp, momOpCore_fockBasis_zero, hq1, Real.sqrt_one, Complex.ofReal_one,
      mul_one, map_smul, inner_smul_right (E := fockCore), momOpCore_matrixElement]
    simp only [Nat.reduceAdd, ↓reduceIte, mul_one, Nat.reduceEqDiff, mul_zero, sub_zero]
    calc (Complex.I * (mBeta α β : ℂ)⁻¹) * ((Complex.I * (mBeta α β : ℂ)⁻¹) * s)
        = (Complex.I * Complex.I) * ((mBeta α β : ℂ)⁻¹ * (mBeta α β : ℂ)⁻¹) * s := by ring
      _ = -((mBeta α β : ℂ)⁻¹ * (mBeta α β : ℂ)⁻¹) * s := by rw [Complex.I_mul_I]; ring

/-- Unequal-parameter non-commutativity witness on `fockCore` at $\alpha = \frac{1}{4}$,
$\beta = \frac{1}{9}$. -/
theorem thetaCore_mul_jSqCore_ne_quarter_ninth :
    (thetaCore (1 / 4) (1 / 9) * jSqCore (1 / 4) (1 / 9)) (fockBasisCore 0) ≠
      (jSqCore (1 / 4) (1 / 9) * thetaCore (1 / 4) (1 / 9)) (fockBasisCore 0) := by
  have hα : (0 : ℝ) < 1 / 4 := by norm_num
  have hβ : (0 : ℝ) < 1 / 9 := by norm_num
  have hαβ : (1 / 4 : ℝ) * (1 / 9) < 1 := by norm_num
  have hs : Real.sqrt ((1 / 4 : ℝ) * (1 / 9)) = 1 / 6 := by
    rw [show (1 / 4 : ℝ) * (1 / 9) = (1 / 6 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq : qParam (1 / 4) (1 / 9) = 7 / 5 := by rw [qParam_def, hs]; norm_num
  have hθ0 :
      thetaCore (1 / 4) (1 / 9) (fockBasisCore 0) = ((6 / 5 : ℝ) : ℂ) • fockBasisCore 0 := by
    rw [thetaCore_fockBasis hα hβ hαβ 0, hq]; norm_num
  have hθ2 : thetaCore (1 / 4) (1 / 9) (fockBasisCore 2) =
      ((294 / 125 : ℝ) : ℂ) • fockBasisCore 2 := by
    rw [thetaCore_fockBasis hα hβ hαβ 2, hq]; norm_num
  obtain ⟨hx2, hp2⟩ := sq_op_inner_two_zero (1 / 4) (1 / 9)
  have hj_ne : ⟪fockBasisCore 2, jSqCore (1 / 4) (1 / 9) (fockBasisCore 0)⟫_ℂ ≠ 0 := by
    have hs_ne : (Real.sqrt (QAnalogue.qInt (qParam (1 / 4) (1 / 9)) 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (qInt_qParam_pos hα hβ hαβ two_pos)).ne'
    have hma :
        (mAlpha (1 / 4) (1 / 9) : ℂ)⁻¹ * (mAlpha (1 / 4) (1 / 9) : ℂ)⁻¹ = (2 / 5 : ℂ) := by
      simpa using congrArg (fun r : ℝ ↦ (r : ℂ))
        (show (mAlpha (1 / 4) (1 / 9))⁻¹ * (mAlpha (1 / 4) (1 / 9))⁻¹ = 2 / 5 by
          rw [← mul_inv, ← sq, mAlpha_sq hα hβ hαβ, hs]; norm_num)
    have hmb :
        (mBeta (1 / 4) (1 / 9) : ℂ)⁻¹ * (mBeta (1 / 4) (1 / 9) : ℂ)⁻¹ = (9 / 10 : ℂ) := by
      simpa using congrArg (fun r : ℝ ↦ (r : ℂ))
        (show (mBeta (1 / 4) (1 / 9))⁻¹ * (mBeta (1 / 4) (1 / 9))⁻¹ = 9 / 10 by
          rw [← mul_inv, ← sq, mBeta_sq hα hβ hαβ, hs]; norm_num)
    rw [jSqCore_def, jSqOfXP_def]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, inner_add_right,
      inner_smul_right, hx2, hp2, hma, hmb, inner_fockBasisCore, Nat.reduceEqDiff, ↓reduceIte,
      add_zero]
    push_cast; intro h0
    exact (mul_ne_zero (by norm_num) hs_ne)
      (by linear_combination h0 : (-(1 / 2 : ℂ)) * _ = 0)
  intro heq
  have hin := congrArg (fun v : fockCore ↦ ⟪fockBasisCore 2, v⟫_ℂ) heq
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← thetaCore_isSymmetric _ _ _, hθ2,
    inner_smul_left (E := fockCore), Complex.conj_ofReal, hθ0, map_smul,
    inner_smul_right (E := fockCore)] at hin
  exact hj_ne ((mul_eq_zero.mp (show (((294 / 125 : ℝ) : ℂ) - ((6 / 5 : ℝ) : ℂ)) *
      ⟪fockBasisCore 2, jSqCore (1 / 4) (1 / 9) (fockBasisCore 0)⟫_ℂ = 0 by
    linear_combination hin)).resolve_left (by norm_num))

end FockSpecialization

end Papers.arxiv_1211_0308

end

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert M. Yamaleev, "Summation formula for
   solutions of Riccati-Abel equation", arXiv:1210.2228 (v1), https://arxiv.org/abs/1210.2228.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Shared Polynomials, Vandermonde Determinants, and Companion-Matrix Exponentials

Shared algebraic and analytic infrastructure for `Papers.arxiv_1210_2228`:
characteristic polynomials for the ordinary Riccati equation (`riccatiPoly`) and the
cubic Riccati-Abel equation (`riccatiAbelPoly`), the cubic Vandermonde factor
(`vandermondeCubic`), and general formulas for exponentials of polynomials in Frobenius
companion matrices (`Matrix.companion`).

## Main declarations

* `riccatiPoly`, `riccatiAbelPoly`, `vandermondeCubic`: characteristic polynomials and
  cyclic Vandermonde determinant `(x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)`.
* `aeval_companion_self_eq_zero`, `aeval_companion_eq_sum_col`,
  `exp_aeval_companion_eq_sum_col`: Euler-type basis expansion of `NormedSpace.exp (q(E))`
  in powers `I, E, ..., E^d` with coefficients given by column `0`.
* `sum_exp_aeval_companion_mul_root_pow`: eigenvalue identity evaluating the Euler
  expansion at any root `x` of `p` as `NormedSpace.exp (q.eval x)`.
* `hasDerivAt_exp_smul_apply`, `hasFDerivAt_exp_commute_combo_apply`: entrywise
  derivatives of one- and two-parameter matrix exponentials for commuting matrices.

## Source correspondence

Formalizes shared notation and tools supporting `main.tex`
(`arXiv:1210.2228v1`), Sections 2–4: Eqs. (2.3), (2.14)–(2.15), (3.4)–(3.5), (4.1)–(4.3),
(4.11).
-/

public section

open Polynomial
open scoped Matrix
open PaperLib

namespace Papers.arxiv_1210_2228

section CharacteristicPolynomials

variable {R : Type*}

/-- The quadratic characteristic polynomial `X^2 - a₁ X + a₀` associated to the
constant-coefficient ordinary Riccati equation `u' = u^2 - a₁ u + a₀`. -/
noncomputable def riccatiPoly [Ring R] (a₀ a₁ : R) : R[X] :=
  X ^ 2 - C a₁ * X + C a₀

/-- Definitional unfolding of `riccatiPoly`. -/
lemma riccatiPoly_def [Ring R] (a₀ a₁ : R) :
    riccatiPoly a₀ a₁ = X ^ 2 - C a₁ * X + C a₀ := by
  rfl

/-- Evaluation of `riccatiPoly`. -/
@[simp]
lemma eval_riccatiPoly [CommRing R] (a₀ a₁ x : R) :
    (riccatiPoly a₀ a₁).eval x = x ^ 2 - a₁ * x + a₀ := by
  simp [riccatiPoly_def]

private lemma degree_riccatiTail_lt [Ring R] (a₀ a₁ : R) :
    (-(C a₁ * X) + C a₀).degree < ((2 : ℕ) : WithBot ℕ) := by
  have h1 : (-(C a₁ * X)).degree < ((2 : ℕ) : WithBot ℕ) := by
    rw [degree_neg]
    exact (degree_C_mul_X_le _).trans_lt (by decide)
  have h0 : (C a₀).degree < ((2 : ℕ) : WithBot ℕ) :=
    degree_C_le.trans_lt (by decide)
  exact (degree_add_le _ _).trans_lt (max_lt h1 h0)

private lemma riccatiPoly_split [Ring R] (a₀ a₁ : R) :
    riccatiPoly a₀ a₁ = X ^ 2 + (-(C a₁ * X) + C a₀) := by
  rw [riccatiPoly_def, sub_eq_add_neg, add_assoc]

/-- `riccatiPoly a₀ a₁` is monic over any ring `R`. -/
lemma monic_riccatiPoly [Ring R] (a₀ a₁ : R) : (riccatiPoly a₀ a₁).Monic := by
  rw [riccatiPoly_split]
  nontriviality R
  exact (monic_X_pow 2).add_of_left <| by
    simpa [degree_X_pow] using degree_riccatiTail_lt a₀ a₁

/-- The degree of `riccatiPoly a₀ a₁` over a nontrivial ring equals `2`. -/
@[simp]
lemma degree_riccatiPoly [Ring R] [Nontrivial R] (a₀ a₁ : R) :
    (riccatiPoly a₀ a₁).degree = (2 : ℕ) := by
  have hlt : (-(C a₁ * X) + C a₀).degree < (X ^ 2 : R[X]).degree := by
    rw [degree_X_pow]
    exact degree_riccatiTail_lt a₀ a₁
  rw [riccatiPoly_split, degree_add_eq_left_of_degree_lt hlt, degree_X_pow]

/-- The `natDegree` of `riccatiPoly a₀ a₁` over a nontrivial ring equals `2`. -/
@[simp]
lemma natDegree_riccatiPoly [Ring R] [Nontrivial R] (a₀ a₁ : R) :
    (riccatiPoly a₀ a₁).natDegree = 2 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_riccatiPoly a₀ a₁)

/-- Zeroth coefficient of `riccatiPoly a₀ a₁`. -/
@[simp]
lemma coeff_riccatiPoly_zero [Ring R] (a₀ a₁ : R) :
    (riccatiPoly a₀ a₁).coeff 0 = a₀ := by
  simp [riccatiPoly_def]

/-- First coefficient of `riccatiPoly a₀ a₁`. -/
@[simp]
lemma coeff_riccatiPoly_one [Ring R] (a₀ a₁ : R) :
    (riccatiPoly a₀ a₁).coeff 1 = -a₁ := by
  simp [riccatiPoly_def]

/-- Factored form of `riccatiPoly a₀ a₁` when `a₁ = x₁ + x₂` and `a₀ = x₁ * x₂`. -/
lemma riccatiPoly_eq_mul_of_roots [CommRing R] {a₀ a₁ x₁ x₂ : R}
    (h₁ : a₁ = x₁ + x₂) (h₀ : a₀ = x₁ * x₂) :
    riccatiPoly a₀ a₁ = (X - C x₁) * (X - C x₂) := by
  rw [riccatiPoly_def, h₁, h₀]
  simp only [map_add, map_mul]
  ring

/-- The cubic characteristic polynomial `X^3 - a₂ X^2 + a₁ X - a₀` associated to the
constant-coefficient Riccati-Abel equation `u' = u^3 - a₂ u^2 + a₁ u - a₀`. -/
noncomputable def riccatiAbelPoly [Ring R] (a₀ a₁ a₂ : R) : R[X] :=
  X ^ 3 - C a₂ * X ^ 2 + C a₁ * X - C a₀

/-- Definitional unfolding of `riccatiAbelPoly`. -/
lemma riccatiAbelPoly_def [Ring R] (a₀ a₁ a₂ : R) :
    riccatiAbelPoly a₀ a₁ a₂ = X ^ 3 - C a₂ * X ^ 2 + C a₁ * X - C a₀ := by
  rfl

/-- Evaluation of `riccatiAbelPoly`. -/
@[simp]
lemma eval_riccatiAbelPoly [CommRing R] (a₀ a₁ a₂ x : R) :
    (riccatiAbelPoly a₀ a₁ a₂).eval x = x ^ 3 - a₂ * x ^ 2 + a₁ * x - a₀ := by
  simp [riccatiAbelPoly_def]

private lemma degree_riccatiAbelTail_lt [Ring R] (a₀ a₁ a₂ : R) :
    (-(C a₂ * X ^ 2) + C a₁ * X - C a₀).degree < ((3 : ℕ) : WithBot ℕ) := by
  have h2 : (-(C a₂ * X ^ 2)).degree < ((3 : ℕ) : WithBot ℕ) := by
    rw [degree_neg]
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by decide)
  have h1 : (C a₁ * X).degree < ((3 : ℕ) : WithBot ℕ) :=
    (degree_C_mul_X_le _).trans_lt (by decide)
  have h0 : (C a₀).degree < ((3 : ℕ) : WithBot ℕ) :=
    degree_C_le.trans_lt (by decide)
  exact (degree_sub_le _ _).trans_lt <|
    max_lt ((degree_add_le _ _).trans_lt (max_lt h2 h1)) h0

private lemma riccatiAbelPoly_split [Ring R] (a₀ a₁ a₂ : R) :
    riccatiAbelPoly a₀ a₁ a₂ = X ^ 3 + (-(C a₂ * X ^ 2) + C a₁ * X - C a₀) := by
  rw [riccatiAbelPoly_def, sub_eq_add_neg (X ^ 3), add_assoc (X ^ 3), add_sub_assoc]

/-- `riccatiAbelPoly a₀ a₁ a₂` is monic over any ring `R`. -/
lemma monic_riccatiAbelPoly [Ring R] (a₀ a₁ a₂ : R) :
    (riccatiAbelPoly a₀ a₁ a₂).Monic := by
  rw [riccatiAbelPoly_split]
  nontriviality R
  exact (monic_X_pow 3).add_of_left <| by
    simpa [degree_X_pow] using degree_riccatiAbelTail_lt a₀ a₁ a₂

/-- The degree of `riccatiAbelPoly a₀ a₁ a₂` over a nontrivial ring equals `3`. -/
@[simp]
lemma degree_riccatiAbelPoly [Ring R] [Nontrivial R] (a₀ a₁ a₂ : R) :
    (riccatiAbelPoly a₀ a₁ a₂).degree = (3 : ℕ) := by
  have hlt : (-(C a₂ * X ^ 2) + C a₁ * X - C a₀).degree < (X ^ 3 : R[X]).degree := by
    rw [degree_X_pow]
    exact degree_riccatiAbelTail_lt a₀ a₁ a₂
  rw [riccatiAbelPoly_split, degree_add_eq_left_of_degree_lt hlt, degree_X_pow]

/-- The `natDegree` of `riccatiAbelPoly a₀ a₁ a₂` over a nontrivial ring equals `3`. -/
@[simp]
lemma natDegree_riccatiAbelPoly [Ring R] [Nontrivial R] (a₀ a₁ a₂ : R) :
    (riccatiAbelPoly a₀ a₁ a₂).natDegree = 3 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_riccatiAbelPoly a₀ a₁ a₂)

/-- Zeroth coefficient of `riccatiAbelPoly a₀ a₁ a₂`. -/
@[simp]
lemma coeff_riccatiAbelPoly_zero [Ring R] (a₀ a₁ a₂ : R) :
    (riccatiAbelPoly a₀ a₁ a₂).coeff 0 = -a₀ := by
  simp [riccatiAbelPoly_def]

/-- First coefficient of `riccatiAbelPoly a₀ a₁ a₂`. -/
@[simp]
lemma coeff_riccatiAbelPoly_one [Ring R] (a₀ a₁ a₂ : R) :
    (riccatiAbelPoly a₀ a₁ a₂).coeff 1 = a₁ := by
  simp [riccatiAbelPoly_def]

/-- Second coefficient of `riccatiAbelPoly a₀ a₁ a₂`. -/
@[simp]
lemma coeff_riccatiAbelPoly_two [Ring R] (a₀ a₁ a₂ : R) :
    (riccatiAbelPoly a₀ a₁ a₂).coeff 2 = -a₂ := by
  simp [riccatiAbelPoly_def]

/-- Factored form of `riccatiAbelPoly a₀ a₁ a₂` in terms of its roots `x₁, x₂, x₃`. -/
lemma riccatiAbelPoly_eq_mul_of_roots [CommRing R] {a₀ a₁ a₂ x₁ x₂ x₃ : R}
    (h₂ : a₂ = x₁ + x₂ + x₃) (h₁ : a₁ = x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
    (h₀ : a₀ = x₁ * x₂ * x₃) :
    riccatiAbelPoly a₀ a₁ a₂ = (X - C x₁) * (X - C x₂) * (X - C x₃) := by
  rw [riccatiAbelPoly_def, h₂, h₁, h₀]
  simp only [map_add, map_mul]
  ring

/-- The cyclic Vandermonde factor `V = (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)` from Eq. (3.4). -/
def vandermondeCubic [Ring R] (x₁ x₂ x₃ : R) : R :=
  (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)

/-- Definitional unfolding of `vandermondeCubic`. -/
lemma vandermondeCubic_def [Ring R] (x₁ x₂ x₃ : R) :
    vandermondeCubic x₁ x₂ x₃ = (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) := by
  rfl

/-- Connection between `vandermondeCubic` and the determinant of `Matrix.vandermonde`. -/
lemma vandermondeCubic_eq_det_vandermonde [CommRing R] (x₁ x₂ x₃ : R) :
    vandermondeCubic x₁ x₂ x₃ = (Matrix.vandermonde ![x₁, x₂, x₃]).det := by
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide
  rw [vandermondeCubic_def, Matrix.det_vandermonde, Fin.prod_univ_three, h0, h1, h2]
  simp [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2)]
  ring

/-- Nonvanishing of `vandermondeCubic` when the three roots are pairwise distinct in a domain. -/
lemma vandermondeCubic_ne_zero [CommRing R] [IsDomain R] {x₁ x₂ x₃ : R}
    (h₁₂ : x₁ ≠ x₂) (h₂₃ : x₂ ≠ x₃) (h₁₃ : x₁ ≠ x₃) :
    vandermondeCubic x₁ x₂ x₃ ≠ 0 := by
  rw [vandermondeCubic_def]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁₂) (sub_ne_zero.mpr h₂₃))
    (sub_ne_zero.mpr h₁₃.symm)

end CharacteristicPolynomials

section CompanionMatrixExp

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A monic polynomial `p` of degree `d + 1` annihilates `Matrix.companion (d + 1) p`. -/
lemma aeval_companion_self_eq_zero {d : ℕ} {p : 𝕜[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) :
    Polynomial.aeval (Matrix.companion (d + 1) p) p = 0 :=
  (Matrix.aeval_companion_eq_zero_iff_dvd hp hdeg p).mpr dvd_rfl

/-- Every polynomial `q(E)` in a companion matrix `E = Matrix.companion (d + 1) p` (where `p`
is monic of degree `d + 1`) expands uniquely in `I, E, ..., E^d` with coefficients given by
column `0` of `q(E)`. -/
lemma aeval_companion_eq_sum_col {d : ℕ} {p : 𝕜[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (q : 𝕜[X]) :
    Polynomial.aeval (Matrix.companion (d + 1) p) q =
      ∑ j : Fin (d + 1),
        (Polynomial.aeval (Matrix.companion (d + 1) p) q) j 0 •
          Matrix.companion (d + 1) p ^ j.1 := by
  let E := Matrix.companion (d + 1) p
  let r : 𝕜[X] := q %ₘ p
  have hr_deg : r.degree < (d + 1 : ℕ) := hdeg ▸ Polynomial.degree_modByMonic_lt q hp
  have h_aeval : Polynomial.aeval E q = Polynomial.aeval E r := by
    have hdiv := Polynomial.modByMonic_add_div q p
    have h1 := congrArg (Polynomial.aeval E) hdiv
    rw [map_add, map_mul, aeval_companion_self_eq_zero hp hdeg, zero_mul, add_zero] at h1
    exact h1.symm
  have hr_sum : r = ∑ j : Fin (d + 1), C (r.coeff j.1) * X ^ j.1 := by
    ext m
    rw [Matrix.coeff_sum_fin_C_mul_X_pow]
    split_ifs with hm
    · rfl
    · exact Polynomial.coeff_eq_zero_of_degree_lt
        (lt_of_lt_of_le hr_deg (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hm)))
  have hr_aeval : Polynomial.aeval E r = ∑ j : Fin (d + 1), r.coeff j.1 • E ^ j.1 := by
    conv_lhs => rw [hr_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]
  have hr_col : ∀ j : Fin (d + 1), (Polynomial.aeval E r) j 0 = r.coeff j.1 := by
    intro j
    have hcol := Matrix.aeval_companion_mulVec_single_zero_of_degree_lt p hr_deg j
    rw [Matrix.mulVec, dotProduct] at hcol
    have h0 : ∑ k : Fin (d + 1),
        (Polynomial.aeval E r) j k * Pi.single (M := fun _ ↦ 𝕜) 0 1 k =
        (Polynomial.aeval E r) j 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    rwa [h0] at hcol
  rw [h_aeval]
  calc
    Polynomial.aeval E r = ∑ j : Fin (d + 1), r.coeff j.1 • E ^ j.1 := hr_aeval
    _ = ∑ j : Fin (d + 1), (Polynomial.aeval E r) j 0 • E ^ j.1 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hr_col j]

private lemma companion_pow_eq_sum_col {d : ℕ} {p : 𝕜[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (q : 𝕜[X]) (k : ℕ) :
    (Polynomial.aeval (Matrix.companion (d + 1) p) q) ^ k =
      ∑ j : Fin (d + 1),
        ((Polynomial.aeval (Matrix.companion (d + 1) p) q) ^ k) j 0 •
          Matrix.companion (d + 1) p ^ j.1 := by
  simpa [map_pow] using aeval_companion_eq_sum_col hp hdeg (q ^ k)

/-- **Generalized Euler formula** for companion matrices: for any polynomial `q : 𝕜[X]`,
`NormedSpace.exp (q(E))` equals `∑ j, (NormedSpace.exp (q(E))) j 0 • E^j`. -/
theorem exp_aeval_companion_eq_sum_col {d : ℕ} {p : 𝕜[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) (q : 𝕜[X]) :
    NormedSpace.exp (Polynomial.aeval (Matrix.companion (d + 1) p) q) =
      ∑ j : Fin (d + 1),
        (NormedSpace.exp (Polynomial.aeval (Matrix.companion (d + 1) p) q)) j 0 •
          Matrix.companion (d + 1) p ^ j.1 := by
  let E := Matrix.companion (d + 1) p
  let A := Polynomial.aeval E q
  ext i m
  rw [Matrix.sum_apply]
  simp_rw [Matrix.smul_apply, smul_eq_mul]
  have hsum_im : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ • (A ^ k) i m))
      ((NormedSpace.exp A) i m) :=
    Matrix.exp_series_hasSum_exp_apply A i m
  have hsum_j0 : ∀ j : Fin (d + 1),
      HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ • (A ^ k) j 0) * (E ^ j.1) i m)
        ((NormedSpace.exp A) j 0 * (E ^ j.1) i m) := by
    intro j
    exact (Matrix.exp_series_hasSum_exp_apply A j 0).mul_right ((E ^ j.1) i m)
  have hsum_rhs : HasSum
      (fun k : ℕ ↦ ∑ j : Fin (d + 1), ((k.factorial : ℚ)⁻¹ • (A ^ k) j 0) * (E ^ j.1) i m)
      (∑ j : Fin (d + 1), (NormedSpace.exp A) j 0 * (E ^ j.1) i m) :=
    hasSum_sum fun j _ ↦ hsum_j0 j
  have h_eq : ∀ k : ℕ, ((k.factorial : ℚ)⁻¹ • (A ^ k) i m) =
      ∑ j : Fin (d + 1), ((k.factorial : ℚ)⁻¹ • (A ^ k) j 0) * (E ^ j.1) i m := by
    intro k
    have hk := congrFun (congrFun (companion_pow_eq_sum_col hp hdeg q k) i) m
    rw [Matrix.sum_apply] at hk
    simp_rw [Matrix.smul_apply, smul_eq_mul] at hk
    rw [hk, Rat.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Rat.smul_def, mul_assoc]
  exact hsum_im.unique (by simpa only [← h_eq] using hsum_rhs)

private lemma vandermondeRow_vecMul_companion {d : ℕ} {p : 𝕜[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) {x : 𝕜} (hx : p.IsRoot x) :
    (fun i : Fin (d + 1) ↦ x ^ i.1) ᵥ* Matrix.companion (d + 1) p =
      x • (fun i : Fin (d + 1) ↦ x ^ i.1) := by
  ext j
  rw [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j.1 + 1 < d + 1
  · let r : Fin d := ⟨j.1, Nat.lt_of_add_lt_add_right hj⟩
    have hj_eq : j = r.castSucc := rfl
    rw [hj_eq]
    simp_rw [Matrix.companion_castSucc_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single r.succ]
    · simp [r, pow_succ']
    · intro i _ hi
      exact ite_eq_right hi
    · intro hr
      exact absurd (Finset.mem_univ r.succ) hr
  · have hj_last : j = Fin.last d := Fin.ext (by simp [Fin.val_last]; omega)
    rw [hj_last]
    simp_rw [Matrix.companion_last_apply]
    have hnd : p.natDegree = d + 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
    have hcoeff_nd : p.coeff (d + 1) = 1 := by
      rw [← hnd]
      exact hp.coeff_natDegree
    have heval : p.eval x =
        x ^ (d + 1) + ∑ i : Fin (d + 1), p.coeff i.1 * x ^ i.1 := by
      rw [Polynomial.eval_eq_sum_range, hnd, Finset.sum_range_succ, hcoeff_nd, one_mul, add_comm,
        ← Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff k * x ^ k)]
    have hx0 : p.eval x = 0 := hx
    rw [heval] at hx0
    have hsum_eq : ∑ i : Fin (d + 1), p.coeff i.1 * x ^ i.1 = -x ^ (d + 1) :=
      eq_neg_of_add_eq_zero_right hx0
    calc
      ∑ i : Fin (d + 1), x ^ i.1 * (-p.coeff i.1) =
          -(∑ i : Fin (d + 1), p.coeff i.1 * x ^ i.1) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ = x ^ (d + 1) := by rw [hsum_eq, neg_neg]
      _ = x * x ^ (Fin.last d).1 := by
        rw [Fin.val_last, pow_succ']

private lemma vandermondeRow_vecMul_companion_pow {d : ℕ} {p : 𝕜[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) {x : 𝕜} (hx : p.IsRoot x) (k : ℕ) :
    (fun i : Fin (d + 1) ↦ x ^ i.1) ᵥ* (Matrix.companion (d + 1) p ^ k) =
      (x ^ k) • (fun i : Fin (d + 1) ↦ x ^ i.1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul,
      vandermondeRow_vecMul_companion hp hdeg hx, smul_smul, pow_succ', mul_comm x]

private lemma vandermondeRow_vecMul_aeval_companion {d : ℕ} {p : 𝕜[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) {x : 𝕜} (hx : p.IsRoot x) (q : 𝕜[X]) :
    (fun i : Fin (d + 1) ↦ x ^ i.1) ᵥ* Polynomial.aeval (Matrix.companion (d + 1) p) q =
      (q.eval x) • (fun i : Fin (d + 1) ↦ x ^ i.1) := by
  let v : Fin (d + 1) → 𝕜 := fun i ↦ x ^ i.1
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    rw [map_add, Matrix.vecMul_add, ih₁, ih₂, Polynomial.eval_add, add_smul]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.vecMul_smul, vandermondeRow_vecMul_companion_pow hp hdeg hx n, smul_comm,
      Polynomial.eval_monomial, smul_smul, mul_comm a]

/-- **Eigenvalue formula** for the generalized Euler expansion: if `x` is a root of `p`, then
evaluating the column-0 polynomial of `NormedSpace.exp (q(E))` at `x` equals
`NormedSpace.exp (q.eval x)`. -/
theorem sum_exp_aeval_companion_mul_root_pow {d : ℕ} {p : 𝕜[X]} (hp : p.Monic)
    (hdeg : p.degree = (d + 1 : ℕ)) {x : 𝕜} (hx : p.IsRoot x) (q : 𝕜[X]) :
    ∑ j : Fin (d + 1),
        (NormedSpace.exp (Polynomial.aeval (Matrix.companion (d + 1) p) q)) j 0 * x ^ j.1 =
      NormedSpace.exp (q.eval x) := by
  let E := Matrix.companion (d + 1) p
  let A := Polynomial.aeval E q
  let v : Fin (d + 1) → 𝕜 := fun i ↦ x ^ i.1
  have hv_pow : ∀ k : ℕ, (v ᵥ* (A ^ k)) 0 = (q.eval x) ^ k := by
    intro k
    have hk : v ᵥ* A ^ k = (q.eval x) ^ k • v := by
      simpa [map_pow] using vandermondeRow_vecMul_aeval_companion hp hdeg hx (q ^ k)
    rw [hk, Pi.smul_apply, smul_eq_mul]
    simp [v]
  have hsum_lhs : HasSum
      (fun k : ℕ ↦ ∑ j : Fin (d + 1), ((k.factorial : ℚ)⁻¹ • (A ^ k) j 0) * x ^ j.1)
      (∑ j : Fin (d + 1), (NormedSpace.exp A) j 0 * x ^ j.1) :=
    hasSum_sum fun j _ ↦ (Matrix.exp_series_hasSum_exp_apply A j 0).mul_right (x ^ j.1)
  have h_term : ∀ k : ℕ,
      (∑ j : Fin (d + 1), ((k.factorial : ℚ)⁻¹ • (A ^ k) j 0) * x ^ j.1) =
        (k.factorial : ℚ)⁻¹ • (q.eval x) ^ k := by
    intro k
    have hk0 := hv_pow k
    rw [Matrix.vecMul, dotProduct] at hk0
    calc
      ∑ j : Fin (d + 1), ((k.factorial : ℚ)⁻¹ • (A ^ k) j 0) * x ^ j.1 =
          (k.factorial : ℚ)⁻¹ • ∑ j : Fin (d + 1), x ^ j.1 * (A ^ k) j 0 := by
        rw [Rat.smul_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Rat.smul_def]
        ring
      _ = (k.factorial : ℚ)⁻¹ • (q.eval x) ^ k := by rw [hk0]
  have hsum_rhs : HasSum (fun k : ℕ ↦ (k.factorial : ℚ)⁻¹ • (q.eval x) ^ k)
      (NormedSpace.exp (q.eval x)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (q.eval x)
  exact hsum_lhs.unique (by simpa only [h_term] using hsum_rhs)

/-- Entrywise derivative of a one-parameter matrix exponential
`φ ↦ (NormedSpace.exp (φ • A)) i j`. -/
theorem hasDerivAt_exp_smul_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (φ : 𝕜)
    (i j : Fin n) :
    HasDerivAt (fun t : 𝕜 ↦ (NormedSpace.exp (t • A)) i j)
      ((A * NormedSpace.exp (φ • A)) i j) φ := by
  open scoped Matrix.Norms.Operator in
  let evalIJ : Matrix (Fin n) (Fin n) 𝕜 →L[𝕜] 𝕜 :=
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (continuous_apply j).comp (continuous_apply i) }
  open scoped Matrix.Norms.Operator in
  exact evalIJ.hasFDerivAt.comp_hasDerivAt φ (hasDerivAt_exp_smul_const' A φ)

private lemma commute_exp_smul_of_commute {n : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hAB : Commute A B) (t : 𝕜) : Commute (NormedSpace.exp (t • A)) B := by
  ext i j
  have hleft : HasSum
      (fun k : ℕ ↦ ∑ m : Fin n, ((k.factorial : ℚ)⁻¹ • ((t • A) ^ k) i m) * B m j)
      ((NormedSpace.exp (t • A) * B) i j) := by
    rw [Matrix.mul_apply]
    exact hasSum_sum fun m _ ↦ (Matrix.exp_series_hasSum_exp_apply (t • A) i m).mul_right (B m j)
  have hright : HasSum
      (fun k : ℕ ↦ ∑ m : Fin n, B i m * ((k.factorial : ℚ)⁻¹ • ((t • A) ^ k) m j))
      ((B * NormedSpace.exp (t • A)) i j) := by
    rw [Matrix.mul_apply]
    exact hasSum_sum fun m _ ↦ (Matrix.exp_series_hasSum_exp_apply (t • A) m j).mul_left (B i m)
  have hterm : ∀ k : ℕ,
      (∑ m : Fin n, ((k.factorial : ℚ)⁻¹ • ((t • A) ^ k) i m) * B m j) =
        (∑ m : Fin n, B i m * ((k.factorial : ℚ)⁻¹ • ((t • A) ^ k) m j)) := by
    intro k
    have hck : ((t • A) ^ k * B) i j = (B * (t • A) ^ k) i j :=
      congrFun (congrFun ((hAB.smul_left t).pow_left k).eq i) j
    rw [Matrix.mul_apply, Matrix.mul_apply] at hck
    calc
      ∑ m : Fin n, ((k.factorial : ℚ)⁻¹ • ((t • A) ^ k) i m) * B m j =
          (k.factorial : ℚ)⁻¹ • ∑ m : Fin n, ((t • A) ^ k) i m * B m j := by
        rw [Rat.smul_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Rat.smul_def, mul_assoc]
      _ = (k.factorial : ℚ)⁻¹ • ∑ m : Fin n, B i m * ((t • A) ^ k) m j := by rw [hck]
      _ = ∑ m : Fin n, B i m * ((k.factorial : ℚ)⁻¹ • ((t • A) ^ k) m j) := by
        rw [Rat.smul_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Rat.smul_def]
        ring
  exact hleft.unique (by simpa only [← hterm] using hright)

/-- Entrywise Fréchet derivative of a commuting two-parameter matrix exponential
`ψ ↦ (NormedSpace.exp (ψ.1 • A + ψ.2 • B)) i j` on `𝕜 × 𝕜`. -/
theorem hasFDerivAt_exp_commute_combo_apply {n : ℕ} {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hAB : Commute A B) (ψ : 𝕜 × 𝕜) (i j : Fin n) :
    HasFDerivAt (fun p : 𝕜 × 𝕜 ↦ (NormedSpace.exp (p.1 • A + p.2 • B)) i j)
      (((A * NormedSpace.exp (ψ.1 • A + ψ.2 • B)) i j) • ContinuousLinearMap.fst 𝕜 𝕜 𝕜 +
       ((B * NormedSpace.exp (ψ.1 • A + ψ.2 • B)) i j) • ContinuousLinearMap.snd 𝕜 𝕜 𝕜) ψ := by
  let f : 𝕜 → Matrix (Fin n) (Fin n) 𝕜 := fun t ↦ NormedSpace.exp (t • A)
  let g : 𝕜 → Matrix (Fin n) (Fin n) 𝕜 := fun t ↦ NormedSpace.exp (t • B)
  have hfg : ∀ p : 𝕜 × 𝕜,
      NormedSpace.exp (p.1 • A + p.2 • B) = f p.1 * g p.2 := fun p ↦
    Matrix.exp_add_of_commute (p.1 • A) (p.2 • B) ((hAB.smul_left p.1).smul_right p.2)
  have hfun : (fun p : 𝕜 × 𝕜 ↦ (NormedSpace.exp (p.1 • A + p.2 • B)) i j) =
      fun p : 𝕜 × 𝕜 ↦ ∑ k : Fin n, f p.1 i k * g p.2 k j := by
    ext p
    rw [hfg p, Matrix.mul_apply]
  have hterm : ∀ k : Fin n, HasFDerivAt (fun p : 𝕜 × 𝕜 ↦ f p.1 i k * g p.2 k j)
      (((A * f ψ.1) i k * g ψ.2 k j) • ContinuousLinearMap.fst 𝕜 𝕜 𝕜 +
       (f ψ.1 i k * (B * g ψ.2) k j) • ContinuousLinearMap.snd 𝕜 𝕜 𝕜) ψ := by
    intro k
    have hf1 : HasFDerivAt (fun p : 𝕜 × 𝕜 ↦ f p.1 i k)
        (((A * f ψ.1) i k) • ContinuousLinearMap.fst 𝕜 𝕜 𝕜) ψ := by
      have h1 := (hasDerivAt_exp_smul_apply A ψ.1 i k).hasFDerivAt.comp ψ
        (ContinuousLinearMap.fst 𝕜 𝕜 𝕜).hasFDerivAt
      have h1d : ContinuousLinearMap.toSpanSingleton 𝕜 ((A * NormedSpace.exp (ψ.1 • A)) i k) ∘SL
          ContinuousLinearMap.fst 𝕜 𝕜 𝕜 =
          ((A * f ψ.1) i k) • ContinuousLinearMap.fst 𝕜 𝕜 𝕜 :=
        ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [f, mul_comm]
      rwa [h1d] at h1
    have hg2 : HasFDerivAt (fun p : 𝕜 × 𝕜 ↦ g p.2 k j)
        (((B * g ψ.2) k j) • ContinuousLinearMap.snd 𝕜 𝕜 𝕜) ψ := by
      have h2 := (hasDerivAt_exp_smul_apply B ψ.2 k j).hasFDerivAt.comp ψ
        (ContinuousLinearMap.snd 𝕜 𝕜 𝕜).hasFDerivAt
      have h2d : ContinuousLinearMap.toSpanSingleton 𝕜 ((B * NormedSpace.exp (ψ.2 • B)) k j) ∘SL
          ContinuousLinearMap.snd 𝕜 𝕜 𝕜 =
          ((B * g ψ.2) k j) • ContinuousLinearMap.snd 𝕜 𝕜 𝕜 :=
        ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by simp [g, mul_comm]
      rwa [h2d] at h2
    have hm := hf1.mul hg2
    have hmd : (f ψ.1 i k • (((B * g ψ.2) k j) • ContinuousLinearMap.snd 𝕜 𝕜 𝕜) +
        g ψ.2 k j • (((A * f ψ.1) i k) • ContinuousLinearMap.fst 𝕜 𝕜 𝕜)) =
        (((A * f ψ.1) i k * g ψ.2 k j) • ContinuousLinearMap.fst 𝕜 𝕜 𝕜 +
         (f ψ.1 i k * (B * g ψ.2) k j) • ContinuousLinearMap.snd 𝕜 𝕜 𝕜) :=
      ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ by
        simp [smul_eq_mul]
        ring
    rwa [hmd] at hm
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  have hsumd : (∑ k : Fin n, (((A * f ψ.1) i k * g ψ.2 k j) • ContinuousLinearMap.fst 𝕜 𝕜 𝕜 +
      (f ψ.1 i k * (B * g ψ.2) k j) • ContinuousLinearMap.snd 𝕜 𝕜 𝕜)) =
      (((A * NormedSpace.exp (ψ.1 • A + ψ.2 • B)) i j) • ContinuousLinearMap.fst 𝕜 𝕜 𝕜 +
       ((B * NormedSpace.exp (ψ.1 • A + ψ.2 • B)) i j) • ContinuousLinearMap.snd 𝕜 𝕜 𝕜) := by
    refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul, Finset.sum_add_distrib]
    have hcomm_deriv : f ψ.1 * (B * g ψ.2) = B * (f ψ.1 * g ψ.2) := by
      calc
        f ψ.1 * (B * g ψ.2) = (f ψ.1 * B) * g ψ.2 := (Matrix.mul_assoc _ _ _).symm
        _ = (B * f ψ.1) * g ψ.2 := by rw [(commute_exp_smul_of_commute hAB ψ.1).eq]
        _ = B * (f ψ.1 * g ψ.2) := Matrix.mul_assoc _ _ _
    have hA : (∑ x : Fin n, (A * f ψ.1) i x * g ψ.2 x j * dx) =
        (A * NormedSpace.exp (ψ.1 • A + ψ.2 • B)) i j * dx := by
      rw [← Finset.sum_mul, hfg ψ, ← Matrix.mul_assoc, Matrix.mul_apply]
    have hB : (∑ x : Fin n, f ψ.1 i x * (B * g ψ.2) x j * dy) =
        (B * NormedSpace.exp (ψ.1 • A + ψ.2 • B)) i j * dy := by
      rw [← Finset.sum_mul, hfg ψ, ← Matrix.mul_apply, hcomm_deriv]
    rw [hA, hB]
  rw [hfun, ← hsumd]
  exact hsum

end CompanionMatrixExp

end Papers.arxiv_1210_2228

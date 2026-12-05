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

public import Papers.arxiv_1210_2228.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Third-Order Generalized Complex Algebra and Generalized Trigonometric Functions

Formalizes the $3 \times 3$ companion matrix generator of the third-order generalized complex
algebra, its Euler-type matrix exponential into generalized trigonometric functions
`(g₀, g₁, g₂)`, their Fréchet and partial derivatives, the Erratum 4 witness, and the addition
formulas for `(g₀, g₁, g₂)` and `(sg, tg)`.

## Main declarations

* `companion3`, `companion3_entries`, `companion3_sq_entries`, `companion3_cubic_eq`,
  `commute_companion3_sq`: $3 \times 3$ companion matrix of `riccatiAbelPoly` and properties.
* `genTrig3Exp`, `genTrig3₀`, `genTrig3₁`, `genTrig3₂`, `genTrig3Matrix`, `genTrig3_euler`,
  `genTrig3Matrix_inj`: matrix exponential, column-0 functions, Euler matrix, and uniqueness.
* `hasFDerivAt_genTrig3₀`, `hasFDerivAt_genTrig3₁`, `hasFDerivAt_genTrig3₂`,
  `hasDerivAt_genTrig3₀_fst`, `hasDerivAt_genTrig3₁_fst`, `hasDerivAt_genTrig3₂_fst`,
  `hasDerivAt_genTrig3₀_snd`, `hasDerivAt_genTrig3₁_snd`, `hasDerivAt_genTrig3₂_snd`,
  `erratum_4_4_counterexample`: Fréchet derivatives, directional PDEs, and Erratum 4 witness.
* `genTrig3Exp_add`, `genTrig3_add_vec`, `genTrig3_add`, `tg3`, `sg3`, `sg3_add`, `tg3_add`:
  addition formulas for the exponential, `(g₀, g₁, g₂)`, and ratios `g₀ / g₂`, `g₁ / g₂`.

## Source correspondence

`main.tex` (`arXiv:1210.2228v1`), Section 4.1, Eqs. (4.1)–(4.10)
(`main.tex:565-693`).

## Formalization Notes

* Eq. (4.4) (`main.tex:597-612`): `(3, 3)` entry `a₁` is corrected to `a₂`
  (`hasDerivAt_genTrig3₂_fst`), witnessed by `erratum_4_4_counterexample`.
* Eq. (4.8) (`main.tex:668`): `r₀ = f₀ / r₂` is a slip for `g₀(ψ_b) / g₂(ψ_b)` (`main.tex:684`).
- All statements hold under standard Lean axioms.
-/

public section

open Polynomial
open scoped Matrix
open PaperLib

namespace Papers.arxiv_1210_2228

section Companion3

variable {R : Type*} [CommRing R]

/-- The $3 \times 3$ Frobenius companion matrix of `riccatiAbelPoly a₀ a₁ a₂`. -/
noncomputable def companion3 (a₀ a₁ a₂ : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.companion 3 (riccatiAbelPoly a₀ a₁ a₂)

/-- Definitional unfolding of `companion3`. -/
lemma companion3_def (a₀ a₁ a₂ : R) :
    companion3 a₀ a₁ a₂ = Matrix.companion 3 (riccatiAbelPoly a₀ a₁ a₂) := by rfl

/-- Explicit $3 \times 3$ matrix representation of `companion3 a₀ a₁ a₂`. -/
lemma companion3_entries (a₀ a₁ a₂ : R) :
    companion3 a₀ a₁ a₂ = Matrix.of ![![0, 0, a₀], ![1, 0, -a₁], ![0, 1, a₂]] := by
  rw [companion3_def]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.companion_apply]

/-- Entrywise evaluation of `companion3 a₀ a₁ a₂`. -/
@[simp]
lemma companion3_apply (a₀ a₁ a₂ : R) (i j : Fin 3) :
    companion3 a₀ a₁ a₂ i j = ![![0, 0, a₀], ![1, 0, -a₁], ![0, 1, a₂]] i j := by
  rw [companion3_entries]; rfl

/-- Explicit $3 \times 3$ matrix representation of `(companion3 a₀ a₁ a₂) ^ 2`. -/
lemma companion3_sq_entries (a₀ a₁ a₂ : R) :
    companion3 a₀ a₁ a₂ ^ 2 =
      Matrix.of ![![0, a₀, a₀ * a₂], ![0, -a₁, a₀ - a₁ * a₂], ![1, a₂, -a₁ + a₂ ^ 2]] := by
  rw [sq]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Entrywise evaluation of `(companion3 a₀ a₁ a₂) ^ 2`. -/
@[simp]
lemma companion3_sq_apply (a₀ a₁ a₂ : R) (i j : Fin 3) :
    (companion3 a₀ a₁ a₂ ^ 2) i j =
      ![![0, a₀, a₀ * a₂], ![0, -a₁, a₀ - a₁ * a₂], ![1, a₂, -a₁ + a₂ ^ 2]] i j := by
  rw [companion3_sq_entries]; rfl

/-- `companion3 a₀ a₁ a₂` satisfies `E ^ 3 - a₂ • E ^ 2 + a₁ • E - a₀ • 1 = 0`. -/
theorem companion3_cubic_eq (a₀ a₁ a₂ : R) :
    companion3 a₀ a₁ a₂ ^ 3 - a₂ • companion3 a₀ a₁ a₂ ^ 2 +
      a₁ • companion3 a₀ a₁ a₂ - a₀ • 1 = 0 := by
  rw [pow_succ]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- `companion3 a₀ a₁ a₂` commutes with its square. -/
lemma commute_companion3_sq (a₀ a₁ a₂ : R) :
    Commute (companion3 a₀ a₁ a₂) (companion3 a₀ a₁ a₂ ^ 2) :=
  (Commute.refl _).pow_right 2

end Companion3

section GenTrig3

section MatrixDef

variable {R : Type*} [CommRing R]

/-- The Euler-basis linear combination `g₀ • 1 + g₁ • E + g₂ • E ^ 2` for
`E = companion3 a₀ a₁ a₂`. -/
noncomputable def genTrig3Matrix (a₀ a₁ a₂ g₀ g₁ g₂ : R) : Matrix (Fin 3) (Fin 3) R :=
  g₀ • 1 + g₁ • companion3 a₀ a₁ a₂ + g₂ • companion3 a₀ a₁ a₂ ^ 2

/-- Definitional unfolding of `genTrig3Matrix`. -/
lemma genTrig3Matrix_def (a₀ a₁ a₂ g₀ g₁ g₂ : R) :
    genTrig3Matrix a₀ a₁ a₂ g₀ g₁ g₂ =
      g₀ • 1 + g₁ • companion3 a₀ a₁ a₂ + g₂ • companion3 a₀ a₁ a₂ ^ 2 := by rfl

/-- Explicit $3 \times 3$ matrix representation of `genTrig3Matrix a₀ a₁ a₂ g₀ g₁ g₂`. -/
lemma genTrig3Matrix_entries (a₀ a₁ a₂ g₀ g₁ g₂ : R) :
    genTrig3Matrix a₀ a₁ a₂ g₀ g₁ g₂ =
      Matrix.of ![![g₀, g₂ * a₀, g₁ * a₀ + g₂ * a₀ * a₂],
        ![g₁, g₀ - g₂ * a₁, -g₁ * a₁ + g₂ * (a₀ - a₁ * a₂)],
        ![g₂, g₁ + g₂ * a₂, g₀ + g₁ * a₂ + g₂ * (-a₁ + a₂ ^ 2)]] := by
  rw [genTrig3Matrix_def]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Entrywise evaluation of `genTrig3Matrix a₀ a₁ a₂ g₀ g₁ g₂`. -/
@[simp]
lemma genTrig3Matrix_apply (a₀ a₁ a₂ g₀ g₁ g₂ : R) (i j : Fin 3) :
    genTrig3Matrix a₀ a₁ a₂ g₀ g₁ g₂ i j =
      ![![g₀, g₂ * a₀, g₁ * a₀ + g₂ * a₀ * a₂],
        ![g₁, g₀ - g₂ * a₁, -g₁ * a₁ + g₂ * (a₀ - a₁ * a₂)],
        ![g₂, g₁ + g₂ * a₂, g₀ + g₁ * a₂ + g₂ * (-a₁ + a₂ ^ 2)]] i j := by
  rw [genTrig3Matrix_entries]; rfl

/-- Uniqueness of coordinates in `genTrig3Matrix`, read off from column `0`. -/
theorem genTrig3Matrix_inj {a₀ a₁ a₂ g₀ g₁ g₂ h₀ h₁ h₂ : R}
    (h : genTrig3Matrix a₀ a₁ a₂ g₀ g₁ g₂ = genTrig3Matrix a₀ a₁ a₂ h₀ h₁ h₂) :
    g₀ = h₀ ∧ g₁ = h₁ ∧ g₂ = h₂ :=
  ⟨by simpa using congrFun (congrFun h 0) 0,
   by simpa using congrFun (congrFun h 1) 0,
   by simpa using congrFun (congrFun h 2) 0⟩

end MatrixDef

section ExpFunctions

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The two-parameter matrix exponential `NormedSpace.exp (φ₁ • E + φ₂ • E ^ 2)` generated by
`E = companion3 a₀ a₁ a₂`. -/
noncomputable def genTrig3Exp (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  NormedSpace.exp (φ₁ • companion3 a₀ a₁ a₂ + φ₂ • companion3 a₀ a₁ a₂ ^ 2)

/-- Definitional unfolding of `genTrig3Exp`. -/
lemma genTrig3Exp_def (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    genTrig3Exp a₀ a₁ a₂ φ₁ φ₂ =
      NormedSpace.exp (φ₁ • companion3 a₀ a₁ a₂ + φ₂ • companion3 a₀ a₁ a₂ ^ 2) := by rfl

/-- Evaluation of `genTrig3Exp` at `(0, 0)` equals the identity matrix. -/
@[simp]
lemma genTrig3Exp_zero (a₀ a₁ a₂ : 𝕜) : genTrig3Exp a₀ a₁ a₂ 0 0 = 1 := by
  simp [genTrig3Exp_def]

/-- Zeroth generalized trigonometric function, defined as the `(0, 0)` entry of `genTrig3Exp`. -/
noncomputable def genTrig3₀ (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) : 𝕜 :=
  genTrig3Exp a₀ a₁ a₂ φ₁ φ₂ 0 0

/-- Definitional unfolding of `genTrig3₀`. -/
lemma genTrig3₀_def (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ = genTrig3Exp a₀ a₁ a₂ φ₁ φ₂ 0 0 := by rfl

/-- First generalized trigonometric function, defined as the `(1, 0)` entry of `genTrig3Exp`. -/
noncomputable def genTrig3₁ (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) : 𝕜 :=
  genTrig3Exp a₀ a₁ a₂ φ₁ φ₂ 1 0

/-- Definitional unfolding of `genTrig3₁`. -/
lemma genTrig3₁_def (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ = genTrig3Exp a₀ a₁ a₂ φ₁ φ₂ 1 0 := by rfl

/-- Second generalized trigonometric function, defined as the `(2, 0)` entry of `genTrig3Exp`. -/
noncomputable def genTrig3₂ (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) : 𝕜 :=
  genTrig3Exp a₀ a₁ a₂ φ₁ φ₂ 2 0

/-- Definitional unfolding of `genTrig3₂`. -/
lemma genTrig3₂_def (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ = genTrig3Exp a₀ a₁ a₂ φ₁ φ₂ 2 0 := by rfl

/-- `genTrig3₀ a₀ a₁ a₂ 0 0 = 1`. -/
@[simp]
lemma genTrig3₀_zero (a₀ a₁ a₂ : 𝕜) : genTrig3₀ a₀ a₁ a₂ 0 0 = 1 := by simp [genTrig3₀_def]

/-- `genTrig3₁ a₀ a₁ a₂ 0 0 = 0`. -/
@[simp]
lemma genTrig3₁_zero (a₀ a₁ a₂ : 𝕜) : genTrig3₁ a₀ a₁ a₂ 0 0 = 0 := by simp [genTrig3₁_def]

/-- `genTrig3₂ a₀ a₁ a₂ 0 0 = 0`. -/
@[simp]
lemma genTrig3₂_zero (a₀ a₁ a₂ : 𝕜) : genTrig3₂ a₀ a₁ a₂ 0 0 = 0 := by simp [genTrig3₂_def]

/-- Generalized Euler expansion: `genTrig3Exp a₀ a₁ a₂ φ₁ φ₂` equals the Euler-basis matrix
`genTrig3Matrix a₀ a₁ a₂ g₀ g₁ g₂`. -/
theorem genTrig3_euler (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    genTrig3Exp a₀ a₁ a₂ φ₁ φ₂ =
      genTrig3Matrix a₀ a₁ a₂ (genTrig3₀ a₀ a₁ a₂ φ₁ φ₂)
        (genTrig3₁ a₀ a₁ a₂ φ₁ φ₂) (genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) := by
  let p := riccatiAbelPoly a₀ a₁ a₂
  let q : 𝕜[X] := C φ₁ * X + C φ₂ * X ^ 2
  have hdeg : p.degree = ((2 + 1 : ℕ) : WithBot ℕ) := degree_riccatiAbelPoly a₀ a₁ a₂
  have hq : Polynomial.aeval (Matrix.companion (2 + 1) p) q =
      φ₁ • companion3 a₀ a₁ a₂ + φ₂ • companion3 a₀ a₁ a₂ ^ 2 := by
    rw [companion3_def]
    simp only [q, p, map_add, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hexp := exp_aeval_companion_eq_sum_col (d := 2) (monic_riccatiAbelPoly a₀ a₁ a₂) hdeg q
  rw [hq] at hexp
  rw [genTrig3Exp_def, hexp, Fin.sum_univ_three, genTrig3Matrix_def, genTrig3₀_def,
    genTrig3₁_def, genTrig3₂_def, genTrig3Exp_def, companion3_def]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two]

end ExpFunctions

end GenTrig3

section Differentiation

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma companion3_mul_genTrig3Exp_col0 (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    (companion3 a₀ a₁ a₂ * genTrig3Exp a₀ a₁ a₂ φ₁ φ₂) 0 0 =
        a₀ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ∧
      (companion3 a₀ a₁ a₂ * genTrig3Exp a₀ a₁ a₂ φ₁ φ₂) 1 0 =
        genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ - a₁ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ∧
      (companion3 a₀ a₁ a₂ * genTrig3Exp a₀ a₁ a₂ φ₁ φ₂) 2 0 =
        genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ + a₂ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ := by
  rw [genTrig3₀_def, genTrig3₁_def, genTrig3₂_def]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, sub_eq_add_neg]

private lemma companion3_sq_mul_genTrig3Exp_col0 (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    (companion3 a₀ a₁ a₂ ^ 2 * genTrig3Exp a₀ a₁ a₂ φ₁ φ₂) 0 0 =
        a₀ * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ + a₀ * a₂ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ∧
      (companion3 a₀ a₁ a₂ ^ 2 * genTrig3Exp a₀ a₁ a₂ φ₁ φ₂) 1 0 =
        -a₁ * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ + (a₀ - a₁ * a₂) * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ∧
      (companion3 a₀ a₁ a₂ ^ 2 * genTrig3Exp a₀ a₁ a₂ φ₁ φ₂) 2 0 =
        genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + a₂ * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
          (-a₁ + a₂ ^ 2) * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ := by
  rw [genTrig3₀_def, genTrig3₁_def, genTrig3₂_def]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Joint Fréchet derivative of `genTrig3₀ a₀ a₁ a₂` on `𝕜 × 𝕜`. -/
theorem hasFDerivAt_genTrig3₀ (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    HasFDerivAt (fun ψ : 𝕜 × 𝕜 ↦ genTrig3₀ a₀ a₁ a₂ ψ.1 ψ.2)
      ((a₀ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) • ContinuousLinearMap.fst 𝕜 𝕜 𝕜 +
       (a₀ * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ + a₀ * a₂ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) •
         ContinuousLinearMap.snd 𝕜 𝕜 𝕜) (φ₁, φ₂) := by
  have hf := hasFDerivAt_exp_commute_combo_apply (commute_companion3_sq a₀ a₁ a₂) (φ₁, φ₂) 0 0
  have h1 := (companion3_mul_genTrig3Exp_col0 a₀ a₁ a₂ φ₁ φ₂).1
  have h2 := (companion3_sq_mul_genTrig3Exp_col0 a₀ a₁ a₂ φ₁ φ₂).1
  rw [genTrig3Exp_def] at h1 h2; simpa only [genTrig3₀_def, genTrig3Exp_def, h1, h2] using hf

/-- Joint Fréchet derivative of `genTrig3₁ a₀ a₁ a₂` on `𝕜 × 𝕜`. -/
theorem hasFDerivAt_genTrig3₁ (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    HasFDerivAt (fun ψ : 𝕜 × 𝕜 ↦ genTrig3₁ a₀ a₁ a₂ ψ.1 ψ.2)
      ((genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ - a₁ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) •
         ContinuousLinearMap.fst 𝕜 𝕜 𝕜 +
       (-a₁ * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ + (a₀ - a₁ * a₂) * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) •
         ContinuousLinearMap.snd 𝕜 𝕜 𝕜) (φ₁, φ₂) := by
  have hf := hasFDerivAt_exp_commute_combo_apply (commute_companion3_sq a₀ a₁ a₂) (φ₁, φ₂) 1 0
  have h1 := (companion3_mul_genTrig3Exp_col0 a₀ a₁ a₂ φ₁ φ₂).2.1
  have h2 := (companion3_sq_mul_genTrig3Exp_col0 a₀ a₁ a₂ φ₁ φ₂).2.1
  rw [genTrig3Exp_def] at h1 h2; simpa only [genTrig3₁_def, genTrig3Exp_def, h1, h2] using hf

/-- Joint Fréchet derivative of `genTrig3₂ a₀ a₁ a₂` on `𝕜 × 𝕜`. -/
theorem hasFDerivAt_genTrig3₂ (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    HasFDerivAt (fun ψ : 𝕜 × 𝕜 ↦ genTrig3₂ a₀ a₁ a₂ ψ.1 ψ.2)
      ((genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ + a₂ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) •
         ContinuousLinearMap.fst 𝕜 𝕜 𝕜 +
       (genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + a₂ * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
         (-a₁ + a₂ ^ 2) * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) •
         ContinuousLinearMap.snd 𝕜 𝕜 𝕜) (φ₁, φ₂) := by
  have hf := hasFDerivAt_exp_commute_combo_apply (commute_companion3_sq a₀ a₁ a₂) (φ₁, φ₂) 2 0
  have h1 := (companion3_mul_genTrig3Exp_col0 a₀ a₁ a₂ φ₁ φ₂).2.2
  have h2 := (companion3_sq_mul_genTrig3Exp_col0 a₀ a₁ a₂ φ₁ φ₂).2.2
  rw [genTrig3Exp_def] at h1 h2; simpa only [genTrig3₂_def, genTrig3Exp_def, h1, h2] using hf

/-- Partial derivative of `genTrig3₀` with respect to `φ₁`. -/
theorem hasDerivAt_genTrig3₀_fst (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ genTrig3₀ a₀ a₁ a₂ t φ₂) (a₀ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) φ₁ := by
  simpa! [Function.comp_def] using (hasFDerivAt_genTrig3₀ a₀ a₁ a₂ φ₁ φ₂).comp_hasDerivAt φ₁
    ((hasDerivAt_id φ₁).prodMk (hasDerivAt_const φ₁ φ₂))

/-- Partial derivative of `genTrig3₁` with respect to `φ₁`. -/
theorem hasDerivAt_genTrig3₁_fst (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ genTrig3₁ a₀ a₁ a₂ t φ₂)
      (genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ - a₁ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) φ₁ := by
  simpa! [Function.comp_def] using (hasFDerivAt_genTrig3₁ a₀ a₁ a₂ φ₁ φ₂).comp_hasDerivAt φ₁
    ((hasDerivAt_id φ₁).prodMk (hasDerivAt_const φ₁ φ₂))

/-- Partial derivative of `genTrig3₂` with respect to `φ₁`. -/
theorem hasDerivAt_genTrig3₂_fst (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ genTrig3₂ a₀ a₁ a₂ t φ₂)
      (genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ + a₂ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) φ₁ := by
  simpa! [Function.comp_def] using (hasFDerivAt_genTrig3₂ a₀ a₁ a₂ φ₁ φ₂).comp_hasDerivAt φ₁
    ((hasDerivAt_id φ₁).prodMk (hasDerivAt_const φ₁ φ₂))

/-- Partial derivative of `genTrig3₀` with respect to `φ₂`. -/
theorem hasDerivAt_genTrig3₀_snd (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ genTrig3₀ a₀ a₁ a₂ φ₁ t)
      (a₀ * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ + a₀ * a₂ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) φ₂ := by
  simpa! [Function.comp_def] using (hasFDerivAt_genTrig3₀ a₀ a₁ a₂ φ₁ φ₂).comp_hasDerivAt φ₂
    ((hasDerivAt_const φ₂ φ₁).prodMk (hasDerivAt_id φ₂))

/-- Partial derivative of `genTrig3₁` with respect to `φ₂`. -/
theorem hasDerivAt_genTrig3₁_snd (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ genTrig3₁ a₀ a₁ a₂ φ₁ t)
      (-a₁ * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ + (a₀ - a₁ * a₂) * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) φ₂ := by
  simpa! [Function.comp_def] using (hasFDerivAt_genTrig3₁ a₀ a₁ a₂ φ₁ φ₂).comp_hasDerivAt φ₂
    ((hasDerivAt_const φ₂ φ₁).prodMk (hasDerivAt_id φ₂))

/-- Partial derivative of `genTrig3₂` with respect to `φ₂`. -/
theorem hasDerivAt_genTrig3₂_snd (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    HasDerivAt (fun t : 𝕜 ↦ genTrig3₂ a₀ a₁ a₂ φ₁ t)
      (genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + a₂ * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
        (-a₁ + a₂ ^ 2) * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) φ₂ := by
  simpa! [Function.comp_def] using (hasFDerivAt_genTrig3₂ a₀ a₁ a₂ φ₁ φ₂).comp_hasDerivAt φ₂
    ((hasDerivAt_const φ₂ φ₁).prodMk (hasDerivAt_id φ₂))

private lemma companion3_0_0_1_pow_ge_two :
    ∀ k : ℕ, 2 ≤ k → companion3 (0 : ℝ) 0 1 ^ k = companion3 (0 : ℝ) 0 1 ^ 2 := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk with h2 | hgt
    · rw [← h2]
    · rw [pow_succ, ih (Nat.lt_succ_iff.mp hgt)]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma companion3_0_0_1_pow_col0 (k : ℕ) :
    (companion3 (0 : ℝ) 0 1 ^ k) 0 0 = (if k = 0 then 1 else 0) ∧
      (companion3 (0 : ℝ) 0 1 ^ k) 1 0 = (if k = 1 then 1 else 0) ∧
      (companion3 (0 : ℝ) 0 1 ^ k) 2 0 = (if k < 2 then 0 else 1) := by
  rcases k with _ | _ | m <;> [simp; simp;
    (rw [companion3_0_0_1_pow_ge_two (m + 2) (by omega)]; simp)]

/-- Witness at `(a₀, a₁, a₂) = (0, 0, 1)` and `(φ₁, φ₂) = (1, 0)` over `ℝ` showing that the
partial derivative of `genTrig3₂` with respect to `φ₁` equals `genTrig3₁ + a₂ * genTrig3₂`
and differs from `genTrig3₁ + a₁ * genTrig3₂`. -/
theorem erratum_4_4_counterexample :
    genTrig3₀ (0 : ℝ) 0 1 1 0 = 1 ∧
      genTrig3₁ (0 : ℝ) 0 1 1 0 = 1 ∧
      genTrig3₂ (0 : ℝ) 0 1 1 0 = Real.exp 1 - 2 ∧
      0 < genTrig3₂ (0 : ℝ) 0 1 1 0 ∧
      HasDerivAt (fun t : ℝ ↦ genTrig3₂ (0 : ℝ) 0 1 t 0) (Real.exp 1 - 1) 1 ∧
      deriv (fun t : ℝ ↦ genTrig3₂ (0 : ℝ) 0 1 t 0) 1 = Real.exp 1 - 1 ∧
      deriv (fun t : ℝ ↦ genTrig3₂ (0 : ℝ) 0 1 t 0) 1 ≠
        genTrig3₁ (0 : ℝ) 0 1 1 0 + (0 : ℝ) * genTrig3₂ (0 : ℝ) 0 1 1 0 := by
  let E : Matrix (Fin 3) (Fin 3) ℝ := companion3 0 0 1
  have harg : (1 : ℝ) • E + (0 : ℝ) • E ^ 2 = E := by simp
  have hg0 : genTrig3₀ (0 : ℝ) 0 1 1 0 = 1 := by
    rw [genTrig3₀_def, genTrig3Exp_def, harg]
    have hs := Matrix.exp_series_hasSum_exp_apply E 0 0
    have hterm : ∀ k : ℕ, (k.factorial : ℚ)⁻¹ • (E ^ k) 0 0 = if k = 0 then (1 : ℝ) else 0 :=
      fun k ↦ by rw [(companion3_0_0_1_pow_col0 k).1]; rcases k with _ | k <;> simp
    simp_rw [hterm] at hs; exact hs.unique (hasSum_ite_eq 0 (1 : ℝ))
  have hg1 : genTrig3₁ (0 : ℝ) 0 1 1 0 = 1 := by
    rw [genTrig3₁_def, genTrig3Exp_def, harg]
    have hs := Matrix.exp_series_hasSum_exp_apply E 1 0
    have hterm : ∀ k : ℕ, (k.factorial : ℚ)⁻¹ • (E ^ k) 1 0 = if k = 1 then (1 : ℝ) else 0 :=
      fun k ↦ by rw [(companion3_0_0_1_pow_col0 k).2.1]; rcases k with _ | _ | k <;> simp
    simp_rw [hterm] at hs; exact hs.unique (hasSum_ite_eq 1 (1 : ℝ))
  have hg2 : genTrig3₂ (0 : ℝ) 0 1 1 0 = Real.exp 1 - 2 := by
    rw [genTrig3₂_def, genTrig3Exp_def, harg]
    have hs := Matrix.exp_series_hasSum_exp_apply E 2 0
    have hexp1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹ : ℝ)) (Real.exp 1) := by
      simpa [Real.exp_eq_exp_ℝ, Rat.smul_def] using
        NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (1 : ℝ)
    have hsub := (hexp1.sub (hasSum_ite_eq 0 (1 : ℝ))).sub (hasSum_ite_eq 1 (1 : ℝ))
    have hterm : ∀ k : ℕ, (k.factorial : ℚ)⁻¹ • (E ^ k) 2 0 =
        ((k.factorial : ℚ)⁻¹ : ℝ) - (if k = 0 then 1 else 0) - (if k = 1 then 1 else 0) :=
      fun k ↦ by
        rw [(companion3_0_0_1_pow_col0 k).2.2]; rcases k with _ | _ | k <;> simp [Rat.smul_def]
    simp_rw [hterm] at hs; linarith [hs.unique hsub]
  have hgt : (2 : ℝ) < Real.exp 1 := by
    simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
  have hhas : HasDerivAt (fun t : ℝ ↦ genTrig3₂ (0 : ℝ) 0 1 t 0) (Real.exp 1 - 1) 1 := by
    have h := hasDerivAt_genTrig3₂_fst (0 : ℝ) 0 1 1 0
    rw [hg1, hg2] at h; convert h using 1; ring
  have hne : deriv (fun t : ℝ ↦ genTrig3₂ (0 : ℝ) 0 1 t 0) 1 ≠
      genTrig3₁ (0 : ℝ) 0 1 1 0 + (0 : ℝ) * genTrig3₂ (0 : ℝ) 0 1 1 0 := by
    rw [hhas.deriv, hg1, zero_mul, add_zero]; linarith
  exact ⟨hg0, hg1, hg2, by linarith, hhas, hhas.deriv, hne⟩

end Differentiation

section AdditionFormulas

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Multiplicativity of the generalized trigonometric matrix exponential `genTrig3Exp`. -/
theorem genTrig3Exp_add (a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b : 𝕜) :
    genTrig3Exp a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) =
      genTrig3Exp a₀ a₁ a₂ φ₁a φ₂a * genTrig3Exp a₀ a₁ a₂ φ₁b φ₂b := by
  let E := companion3 a₀ a₁ a₂
  let A := φ₁a • E + φ₂a • E ^ 2
  let B := φ₁b • E + φ₂b • E ^ 2
  have hE : Commute E (E ^ 2) := commute_companion3_sq a₀ a₁ a₂
  have hAB : Commute A B :=
    ((((Commute.refl E).smul_left _).smul_right _).add_left
      ((hE.symm.smul_left _).smul_right _)).add_right
      (((hE.smul_left _).smul_right _).add_left
        (((Commute.refl (E ^ 2)).smul_left _).smul_right _))
  rw [genTrig3Exp_def, genTrig3Exp_def, genTrig3Exp_def,
    show (φ₁a + φ₁b) • E + (φ₂a + φ₂b) • E ^ 2 = A + B by simp only [A, B, add_smul]; abel]
  exact Matrix.exp_add_of_commute A B hAB

/-- Vector addition formula for `(genTrig3₀, genTrig3₁, genTrig3₂)` via `genTrig3Matrix`. -/
theorem genTrig3_add_vec (a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b : 𝕜) :
    ![genTrig3₀ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b),
      genTrig3₁ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b),
      genTrig3₂ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b)] =
      genTrig3Matrix a₀ a₁ a₂ (genTrig3₀ a₀ a₁ a₂ φ₁a φ₂a)
        (genTrig3₁ a₀ a₁ a₂ φ₁a φ₂a) (genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a) *ᵥ
        ![genTrig3₀ a₀ a₁ a₂ φ₁b φ₂b,
          genTrig3₁ a₀ a₁ a₂ φ₁b φ₂b, genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b] := by
  have hexp := genTrig3Exp_add a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b
  rw [genTrig3_euler a₀ a₁ a₂ φ₁a φ₂a] at hexp
  ext i
  have hi := congrFun (congrFun hexp i) 0
  fin_cases i <;>
    simpa [genTrig3₀_def, genTrig3₁_def, genTrig3₂_def, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three] using hi

/-- Componentwise addition formulas for `(genTrig3₀, genTrig3₁, genTrig3₂)`. -/
theorem genTrig3_add (a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b : 𝕜) :
    (genTrig3₀ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) =
      genTrig3₀ a₀ a₁ a₂ φ₁a φ₂a * genTrig3₀ a₀ a₁ a₂ φ₁b φ₂b +
      (genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a * a₀) * genTrig3₁ a₀ a₁ a₂ φ₁b φ₂b +
      (genTrig3₁ a₀ a₁ a₂ φ₁a φ₂a * a₀ + genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a * a₀ * a₂) *
        genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b) ∧
    (genTrig3₁ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) =
      genTrig3₁ a₀ a₁ a₂ φ₁a φ₂a * genTrig3₀ a₀ a₁ a₂ φ₁b φ₂b +
      (genTrig3₀ a₀ a₁ a₂ φ₁a φ₂a - genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a * a₁) *
        genTrig3₁ a₀ a₁ a₂ φ₁b φ₂b +
      (-genTrig3₁ a₀ a₁ a₂ φ₁a φ₂a * a₁ + genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a * (a₀ - a₁ * a₂)) *
        genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b) ∧
    (genTrig3₂ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) =
      genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a * genTrig3₀ a₀ a₁ a₂ φ₁b φ₂b +
      (genTrig3₁ a₀ a₁ a₂ φ₁a φ₂a + genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a * a₂) *
        genTrig3₁ a₀ a₁ a₂ φ₁b φ₂b +
      (genTrig3₀ a₀ a₁ a₂ φ₁a φ₂a + genTrig3₁ a₀ a₁ a₂ φ₁a φ₂a * a₂ +
        genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a * (-a₁ + a₂ ^ 2)) *
        genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b) := by
  have hvec := genTrig3_add_vec a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b
  exact ⟨by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hvec 0,
    by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hvec 1,
    by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hvec 2⟩

/-- Generalized tangent ratio `tg = g₁ / g₂`. -/
noncomputable def tg3 (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) : 𝕜 :=
  genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ / genTrig3₂ a₀ a₁ a₂ φ₁ φ₂

/-- Definitional unfolding of `tg3`. -/
lemma tg3_def (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    tg3 a₀ a₁ a₂ φ₁ φ₂ = genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ / genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ := by rfl

/-- Generalized cotangent-type ratio `sg = g₀ / g₂`. -/
noncomputable def sg3 (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) : 𝕜 :=
  genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ / genTrig3₂ a₀ a₁ a₂ φ₁ φ₂

/-- Definitional unfolding of `sg3`. -/
lemma sg3_def (a₀ a₁ a₂ φ₁ φ₂ : 𝕜) :
    sg3 a₀ a₁ a₂ φ₁ φ₂ = genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ / genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ := by rfl

private lemma genTrig3_eq_ratio_mul (a₀ a₁ a₂ φ₁ φ₂ : 𝕜)
    (h : genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ≠ 0) :
    genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ = sg3 a₀ a₁ a₂ φ₁ φ₂ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ∧
      genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ = tg3 a₀ a₁ a₂ φ₁ φ₂ * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ :=
  ⟨(div_mul_cancel₀ _ h).symm, (div_mul_cancel₀ _ h).symm⟩

private lemma genTrig3_add_den_factor (a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b : 𝕜)
    (ha : genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a ≠ 0) (hb : genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b ≠ 0) :
    genTrig3₂ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) =
      (genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a * genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b) *
        (sg3 a₀ a₁ a₂ φ₁b φ₂b + sg3 a₀ a₁ a₂ φ₁a φ₂a +
          a₂ * (tg3 a₀ a₁ a₂ φ₁a φ₂a + tg3 a₀ a₁ a₂ φ₁b φ₂b) +
          tg3 a₀ a₁ a₂ φ₁a φ₂a * tg3 a₀ a₁ a₂ φ₁b φ₂b + (-a₁ + a₂ ^ 2)) := by
  obtain ⟨hg₀a, hg₁a⟩ := genTrig3_eq_ratio_mul a₀ a₁ a₂ φ₁a φ₂a ha
  obtain ⟨hg₀b, hg₁b⟩ := genTrig3_eq_ratio_mul a₀ a₁ a₂ φ₁b φ₂b hb
  rw [(genTrig3_add a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b).2.2, hg₀a, hg₁a, hg₀b, hg₁b]; ring

/-- Summation formula for `sg3 = g₀ / g₂` when `g₂(a) ≠ 0`, `g₂(b) ≠ 0`, and `g₂(a + b) ≠ 0`. -/
theorem sg3_add (a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b : 𝕜)
    (ha : genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a ≠ 0) (hb : genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b ≠ 0)
    (hab : genTrig3₂ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) ≠ 0) :
    sg3 a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) =
      (sg3 a₀ a₁ a₂ φ₁a φ₂a * sg3 a₀ a₁ a₂ φ₁b φ₂b +
        a₀ * (tg3 a₀ a₁ a₂ φ₁b φ₂b + tg3 a₀ a₁ a₂ φ₁a φ₂a) + a₀ * a₂) /
      (sg3 a₀ a₁ a₂ φ₁b φ₂b + (tg3 a₀ a₁ a₂ φ₁a φ₂a + a₂) * tg3 a₀ a₁ a₂ φ₁b φ₂b +
        sg3 a₀ a₁ a₂ φ₁a φ₂a + tg3 a₀ a₁ a₂ φ₁a φ₂a * a₂ + (-a₁ + a₂ ^ 2)) := by
  obtain ⟨hg₀a, hg₁a⟩ := genTrig3_eq_ratio_mul a₀ a₁ a₂ φ₁a φ₂a ha
  obtain ⟨hg₀b, hg₁b⟩ := genTrig3_eq_ratio_mul a₀ a₁ a₂ φ₁b φ₂b hb
  let den := sg3 a₀ a₁ a₂ φ₁b φ₂b + (tg3 a₀ a₁ a₂ φ₁a φ₂a + a₂) * tg3 a₀ a₁ a₂ φ₁b φ₂b +
    sg3 a₀ a₁ a₂ φ₁a φ₂a + tg3 a₀ a₁ a₂ φ₁a φ₂a * a₂ + (-a₁ + a₂ ^ 2)
  have hden : genTrig3₂ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) =
      (genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a * genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b) * den := by
    rw [genTrig3_add_den_factor a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b ha hb]; dsimp [den]; ring
  rw [sg3_def, div_eq_div_iff hab (right_ne_zero_of_mul (hden ▸ hab)),
    (genTrig3_add a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b).1, hden, hg₀a, hg₁a, hg₀b, hg₁b]
  dsimp [den]; ring

/-- Summation formula for `tg3 = g₁ / g₂` when `g₂(a) ≠ 0`, `g₂(b) ≠ 0`, and `g₂(a + b) ≠ 0`. -/
theorem tg3_add (a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b : 𝕜)
    (ha : genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a ≠ 0) (hb : genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b ≠ 0)
    (hab : genTrig3₂ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) ≠ 0) :
    tg3 a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) =
      (tg3 a₀ a₁ a₂ φ₁a φ₂a * sg3 a₀ a₁ a₂ φ₁b φ₂b +
        sg3 a₀ a₁ a₂ φ₁a φ₂a * tg3 a₀ a₁ a₂ φ₁b φ₂b -
        a₁ * (tg3 a₀ a₁ a₂ φ₁b φ₂b + tg3 a₀ a₁ a₂ φ₁a φ₂a) + (a₀ - a₁ * a₂)) /
      (sg3 a₀ a₁ a₂ φ₁b φ₂b + sg3 a₀ a₁ a₂ φ₁a φ₂a +
        a₂ * (tg3 a₀ a₁ a₂ φ₁a φ₂a + tg3 a₀ a₁ a₂ φ₁b φ₂b) +
        tg3 a₀ a₁ a₂ φ₁a φ₂a * tg3 a₀ a₁ a₂ φ₁b φ₂b + (-a₁ + a₂ ^ 2)) := by
  obtain ⟨hg₀a, hg₁a⟩ := genTrig3_eq_ratio_mul a₀ a₁ a₂ φ₁a φ₂a ha
  obtain ⟨hg₀b, hg₁b⟩ := genTrig3_eq_ratio_mul a₀ a₁ a₂ φ₁b φ₂b hb
  have hden := genTrig3_add_den_factor a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b ha hb
  have hden_ne : (sg3 a₀ a₁ a₂ φ₁b φ₂b + sg3 a₀ a₁ a₂ φ₁a φ₂a +
      a₂ * (tg3 a₀ a₁ a₂ φ₁a φ₂a + tg3 a₀ a₁ a₂ φ₁b φ₂b) +
      tg3 a₀ a₁ a₂ φ₁a φ₂a * tg3 a₀ a₁ a₂ φ₁b φ₂b + (-a₁ + a₂ ^ 2)) ≠ 0 :=
    right_ne_zero_of_mul (hden ▸ hab)
  rw [tg3_def, div_eq_div_iff hab hden_ne, (genTrig3_add a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b).2.1,
    hden, hg₀a, hg₁a, hg₀b, hg₁b]
  ring

end AdditionFormulas

end Papers.arxiv_1210_2228

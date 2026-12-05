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
public import Papers.arxiv_1210_2228.PolynomialSemigroup
public import Papers.arxiv_1210_2228.CubicAlgebraDefs
public import Mathlib.Analysis.SpecialFunctions.Arcosh

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Spectral Cross-Ratios, Vieta Relations, and the Implicit Locus Theorem

Formalization of the `(tg3, sg3)`-to-`riccatiAbelAdd` bridge and Section 4.2 (Eqs. 4.11–4.24)
of `main.tex` (`arXiv:1210.2228v1`), together with Errata 5 and 6
and explicit non-vacuity witnesses for both nilpotent and distinct-root cubic algebras, proved
under standard Lean axioms.

## Main declarations

* `genTrig3₂_add_eq_mul_riccatiAbelDenom`, `tg3_sg3_add_eq_riccatiAbelAdd`: bridge from
  `(tg3, sg3)` addition to Theorem 3.3's `riccatiAbelAdd` and `riccatiAbelDenom`.
* `exp_eigenvalue_eq_genTrig3`, `genTrig3_root_eval_ne_zero`, `exp_diff_eigenvalue_ratio`,
  `exp_diff_eigenvalue_ratio_tg3_sg3`, `vandermonde_exponent_elim`,
  `exp_vandermonde_eq_genTrig3_rpow`, `exp_vandermonde_eq_tg3_sg3_rpow`,
  `exp_vandermonde_eq_genTrig3_complex`: eigenvalue formulas, cross-ratios, and Vandermonde
  elimination over `ℝ` and `[RCLike 𝕜]`.
* `genTrig3_vieta_relations`, `genTrig3_vieta_factor_of_roots`, `exp_diff_eq_vieta_ratio`,
  `exp_diff_eq_vieta_ratio_of_roots`, `vieta_invariant_eq_exp_vandermonde`,
  `erratum_vieta_sign_counterexample`: Vieta factorization and Erratum 5 sign counterexample.
* `locus_curve_hasDerivAt`, `locus_genTrig3₀_hasDerivAt`, `locus_genTrig3₁_hasDerivAt`,
  `locus_ratio_hasDerivAt`, `locus_riccatiAbel_ode`: Section 4 locus ODE theorem along
  `g₂(φ₁(φ₂), φ₂) = 0`.
* `genTrig3_nilpotent`, `locus_nonvacuity_nilpotent`, `genTrig3_0_negOne_0`,
  `locus_nonvacuity_distinct_roots`, `erratum_4_24_counterexample`: real locus witnesses and
  Erratum 6 counterexample.

## Source correspondence

Formalizes `main.tex` lines 660–826: Eqs. (4.7)–(4.10) vs (3.17),
and Section 4.2 Eqs. (4.11)–(4.24).

## Formalization Notes

* Erratum 5 (`main.tex:763`): `g₁ / g₂ = u + v` is missing a minus sign and must be
  `g₁ / g₂ = -(u + v)`, witnessed by `erratum_vieta_sign_counterexample`.
* Erratum 6 (`main.tex:824`, Eq. 4.24): printed `du/dφ₂ = -a₀ + a₁ u² + u³ - a₂ u²` has a
  spurious square on `u` in `a₁ u²`; the true ODE is `du/dφ₂ = u³ - a₂ u² + a₁ u - a₀`
  (`locus_riccatiAbel_ode`), witnessed by `erratum_4_24_counterexample`.
-/

public section

open Polynomial PaperLib

namespace Papers.arxiv_1210_2228

section BridgeToRiccatiAbelAdd

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Factorization of `genTrig3₂` under addition in terms of `riccatiAbelDenom` applied to
`(tg3, sg3)`. -/
theorem genTrig3₂_add_eq_mul_riccatiAbelDenom (a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b : 𝕜)
    (ha : genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a ≠ 0) (hb : genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b ≠ 0) :
    genTrig3₂ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) =
      genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a * genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b *
        riccatiAbelDenom a₁ a₂ (tg3 a₀ a₁ a₂ φ₁a φ₂a) (sg3 a₀ a₁ a₂ φ₁a φ₂a)
          (tg3 a₀ a₁ a₂ φ₁b φ₂b) (sg3 a₀ a₁ a₂ φ₁b φ₂b) := by
  rw [(genTrig3_add a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b).2.2, riccatiAbelDenom_def]
  simp only [tg3_def, sg3_def]
  field_simp [ha, hb]; ring

/-- Identification of the `(tg3, sg3)` addition law with the quadratic-pair summation
operation `riccatiAbelAdd`. -/
theorem tg3_sg3_add_eq_riccatiAbelAdd (a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b : 𝕜)
    (ha : genTrig3₂ a₀ a₁ a₂ φ₁a φ₂a ≠ 0) (hb : genTrig3₂ a₀ a₁ a₂ φ₁b φ₂b ≠ 0)
    (hab : genTrig3₂ a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b) ≠ 0) :
    (tg3 a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b), sg3 a₀ a₁ a₂ (φ₁a + φ₁b) (φ₂a + φ₂b)) =
      riccatiAbelAdd a₀ a₁ a₂
        (tg3 a₀ a₁ a₂ φ₁a φ₂a, sg3 a₀ a₁ a₂ φ₁a φ₂a)
        (tg3 a₀ a₁ a₂ φ₁b φ₂b, sg3 a₀ a₁ a₂ φ₁b φ₂b) := by
  rw [riccatiAbelAdd_def, tg3_add a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b ha hb hab,
    sg3_add a₀ a₁ a₂ φ₁a φ₂a φ₁b φ₂b ha hb hab,
    riccatiAbelNumR_def, riccatiAbelNumW_def, riccatiAbelDenom_def]
  ext <;> dsimp only <;> congr 1 <;> ring

end BridgeToRiccatiAbelAdd

section EigenvaluesAndCrossRatios

/-- Eigenvalue formula evaluating the Euler expansion of `companion3 a₀ a₁ a₂` at any root `x`
of `riccatiAbelPoly a₀ a₁ a₂`. -/
theorem exp_eigenvalue_eq_genTrig3 {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ a₂ x : 𝕜} (hx : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x) (φ₁ φ₂ : 𝕜) :
    NormedSpace.exp (x * φ₁ + x ^ 2 * φ₂) =
      genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + x * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
        x ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ := by
  let p := riccatiAbelPoly a₀ a₁ a₂
  let q : 𝕜[X] := C φ₁ * X + C φ₂ * X ^ 2
  have hsum := sum_exp_aeval_companion_mul_root_pow (d := 2)
    (monic_riccatiAbelPoly a₀ a₁ a₂) (degree_riccatiAbelPoly a₀ a₁ a₂) hx q
  have hq_aeval : Polynomial.aeval (Matrix.companion (2 + 1) p) q =
      φ₁ • companion3 a₀ a₁ a₂ + φ₂ • companion3 a₀ a₁ a₂ ^ 2 := by
    rw [companion3_def]
    simp only [q, p, map_add, map_mul, map_pow, aeval_C, aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hq_eval : q.eval x = x * φ₁ + x ^ 2 * φ₂ := by
    simp only [q, eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring
  rw [hq_aeval, hq_eval, Fin.sum_univ_three] at hsum
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two] at hsum
  rw [← hsum, genTrig3₀_def, genTrig3₁_def, genTrig3₂_def, genTrig3Exp_def]
  ring

private lemma normedSpace_exp_ne_zero {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    NormedSpace.exp z ≠ 0 := by
  have h : NormedSpace.exp z * NormedSpace.exp (-z) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.all z (-z)), add_neg_cancel,
      NormedSpace.exp_zero]
  exact fun hz ↦ by simp [hz] at h

/-- Nonvanishing of the Euler quadratic `g₀ + x g₁ + x² g₂` at every root `x` of
`riccatiAbelPoly a₀ a₁ a₂`. -/
theorem genTrig3_root_eval_ne_zero {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ a₂ x : 𝕜} (hx : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x) (φ₁ φ₂ : 𝕜) :
    genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + x * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
      x ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ≠ 0 :=
  (exp_eigenvalue_eq_genTrig3 hx φ₁ φ₂) ▸ normedSpace_exp_ne_zero _

/-- Cross-ratio identity expressing `exp ((xᵢ - xₖ) φ₁ + (xᵢ² - xₖ²) φ₂)` as the quotient
of the Euler quadratic at two roots `xᵢ, xₖ` of `riccatiAbelPoly a₀ a₁ a₂`. -/
theorem exp_diff_eigenvalue_ratio {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ a₂ xᵢ xₖ : 𝕜} (hxᵢ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot xᵢ)
    (hxₖ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot xₖ) (φ₁ φ₂ : 𝕜) :
    NormedSpace.exp ((xᵢ - xₖ) * φ₁ + (xᵢ ^ 2 - xₖ ^ 2) * φ₂) =
      (genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + xᵢ * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
          xᵢ ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) /
        (genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + xₖ * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
          xₖ ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) := by
  have hexp : (xᵢ - xₖ) * φ₁ + (xᵢ ^ 2 - xₖ ^ 2) * φ₂ =
      (xᵢ * φ₁ + xᵢ ^ 2 * φ₂) + -(xₖ * φ₁ + xₖ ^ 2 * φ₂) := by ring
  rw [hexp, NormedSpace.exp_add_of_commute (Commute.all _ _), NormedSpace.exp_neg,
    ← div_eq_mul_inv, exp_eigenvalue_eq_genTrig3 hxᵢ φ₁ φ₂,
    exp_eigenvalue_eq_genTrig3 hxₖ φ₁ φ₂]

/-- Monic `(tg3, sg3)` form of the cross-ratio identity when `genTrig3₂ ≠ 0`. -/
theorem exp_diff_eigenvalue_ratio_tg3_sg3 {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ a₂ xᵢ xₖ : 𝕜} (hxᵢ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot xᵢ)
    (hxₖ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot xₖ) {φ₁ φ₂ : 𝕜}
    (hg₂ : genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ≠ 0) :
    NormedSpace.exp ((xᵢ - xₖ) * φ₁ + (xᵢ ^ 2 - xₖ ^ 2) * φ₂) =
      (xᵢ ^ 2 + tg3 a₀ a₁ a₂ φ₁ φ₂ * xᵢ + sg3 a₀ a₁ a₂ φ₁ φ₂) /
        (xₖ ^ 2 + tg3 a₀ a₁ a₂ φ₁ φ₂ * xₖ + sg3 a₀ a₁ a₂ φ₁ φ₂) := by
  rw [exp_diff_eigenvalue_ratio hxᵢ hxₖ φ₁ φ₂, tg3_def, sg3_def]
  field_simp [hg₂]; ring

/-- Algebraic exponent elimination identity reducing the weighted difference exponents to
`vandermondeCubic x₁ x₂ x₃ * φ₂`. -/
theorem vandermonde_exponent_elim {R : Type*} [CommRing R] (x₁ x₂ x₃ φ₁ φ₂ : R) :
    (x₃ - x₂) * ((x₁ - x₃) * φ₁ + (x₁ ^ 2 - x₃ ^ 2) * φ₂) +
      (x₁ - x₃) * ((x₂ - x₃) * φ₁ + (x₂ ^ 2 - x₃ ^ 2) * φ₂) =
      vandermondeCubic x₁ x₂ x₃ * φ₂ := by
  rw [vandermondeCubic_def]; ring

/-- Real power elimination identity expressing `Real.exp (vandermondeCubic x₁ x₂ x₃ * φ₂)` in
terms of the real Euler cross-ratios, together with positivity of both cross-ratios. -/
theorem exp_vandermonde_eq_genTrig3_rpow {a₀ a₁ a₂ x₁ x₂ x₃ : ℝ}
    (hx₁ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₁)
    (hx₂ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₂)
    (hx₃ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₃) (φ₁ φ₂ : ℝ) :
    let q : ℝ → ℝ := fun x ↦
      genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + x * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
        x ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂
    (0 < q x₁ / q x₃ ∧ 0 < q x₂ / q x₃) ∧
      ((q x₂ / q x₃) ^ (x₁ - x₃)) * ((q x₁ / q x₃) ^ (x₃ - x₂)) =
        Real.exp (vandermondeCubic x₁ x₂ x₃ * φ₂) := by
  intro q
  have h₁ := exp_diff_eigenvalue_ratio hx₁ hx₃ φ₁ φ₂
  have h₂ := exp_diff_eigenvalue_ratio hx₂ hx₃ φ₁ φ₂
  simp only [← Real.exp_eq_exp_ℝ] at h₁ h₂
  refine ⟨⟨h₁ ▸ Real.exp_pos _, h₂ ▸ Real.exp_pos _⟩, ?_⟩
  rw [← h₁, ← h₂, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  linear_combination vandermonde_exponent_elim x₁ x₂ x₃ φ₁ φ₂

/-- Monic `(tg3, sg3)` real power elimination identity when `genTrig3₂ ≠ 0`. -/
theorem exp_vandermonde_eq_tg3_sg3_rpow {a₀ a₁ a₂ x₁ x₂ x₃ φ₁ φ₂ : ℝ}
    (hx₁ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₁)
    (hx₂ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₂)
    (hx₃ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₃)
    (hg₂ : genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ≠ 0) :
    let t := tg3 a₀ a₁ a₂ φ₁ φ₂
    let s := sg3 a₀ a₁ a₂ φ₁ φ₂
    (0 < (x₁ ^ 2 + t * x₁ + s) / (x₃ ^ 2 + t * x₃ + s) ∧
        0 < (x₂ ^ 2 + t * x₂ + s) / (x₃ ^ 2 + t * x₃ + s)) ∧
      (((x₂ ^ 2 + t * x₂ + s) / (x₃ ^ 2 + t * x₃ + s)) ^ (x₁ - x₃)) *
        (((x₁ ^ 2 + t * x₁ + s) / (x₃ ^ 2 + t * x₃ + s)) ^ (x₃ - x₂)) =
        Real.exp (vandermondeCubic x₁ x₂ x₃ * φ₂) := by
  intro t s
  have h₁ := exp_diff_eigenvalue_ratio_tg3_sg3 hx₁ hx₃ hg₂
  have h₂ := exp_diff_eigenvalue_ratio_tg3_sg3 hx₂ hx₃ hg₂
  simp only [← Real.exp_eq_exp_ℝ] at h₁ h₂
  refine ⟨⟨h₁ ▸ Real.exp_pos _, h₂ ▸ Real.exp_pos _⟩, ?_⟩
  dsimp only [t, s]
  rw [← h₁, ← h₂, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  congr 1; linear_combination vandermonde_exponent_elim x₁ x₂ x₃ φ₁ φ₂

/-- Complex and general `[RCLike 𝕜]` exponential elimination identity linking the cross-ratios
at roots `x₁, x₂, x₃` to `NormedSpace.exp (vandermondeCubic x₁ x₂ x₃ * φ₂)`. -/
theorem exp_vandermonde_eq_genTrig3_complex {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ a₂ x₁ x₂ x₃ : 𝕜}
    (hx₁ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₁)
    (hx₂ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₂)
    (hx₃ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₃) (φ₁ φ₂ : 𝕜) :
    let q : 𝕜 → 𝕜 := fun x ↦
      genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + x * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
        x ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂
    let L₁ : 𝕜 := (x₁ - x₃) * φ₁ + (x₁ ^ 2 - x₃ ^ 2) * φ₂
    let L₂ : 𝕜 := (x₂ - x₃) * φ₁ + (x₂ ^ 2 - x₃ ^ 2) * φ₂
    NormedSpace.exp L₁ = q x₁ / q x₃ ∧
      NormedSpace.exp L₂ = q x₂ / q x₃ ∧
      NormedSpace.exp ((x₃ - x₂) * L₁) * NormedSpace.exp ((x₁ - x₃) * L₂) =
        NormedSpace.exp (vandermondeCubic x₁ x₂ x₃ * φ₂) := by
  refine ⟨exp_diff_eigenvalue_ratio hx₁ hx₃ φ₁ φ₂,
    exp_diff_eigenvalue_ratio hx₂ hx₃ φ₁ φ₂, ?_⟩
  rw [← NormedSpace.exp_add_of_commute (Commute.all _ _),
    vandermonde_exponent_elim x₁ x₂ x₃ φ₁ φ₂]

end EigenvaluesAndCrossRatios

section VietaRelations

/-- Repaired Vieta relations for the Euler quadratic `g₂ y² + g₁ y + g₀ = g₂ (y - u)(y - v)`:
`sg3 = u * v` and `tg3 = -(u + v)`. -/
theorem genTrig3_vieta_relations {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ a₂ φ₁ φ₂ u v : 𝕜}
    (hg₂ : genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ≠ 0)
    (hfac : ∀ y : 𝕜,
      genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + y * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
          y ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ =
        genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ * (y - u) * (y - v)) :
    sg3 a₀ a₁ a₂ φ₁ φ₂ = u * v ∧ tg3 a₀ a₁ a₂ φ₁ φ₂ = -(u + v) := by
  have h0 := hfac 0
  have h1 := hfac 1
  have hg₀ : genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ = genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ * (u * v) := by
    linear_combination h0
  have hg₁ : genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ = genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ * (-(u + v)) := by
    linear_combination h1 - h0
  rw [sg3_def, tg3_def, hg₀, hg₁]
  exact ⟨mul_div_cancel_left₀ _ hg₂, mul_div_cancel_left₀ _ hg₂⟩

/-- Factorization and Vieta relations deduced from two distinct roots `u ≠ v` of the Euler
quadratic `g₀ + y g₁ + y² g₂ = 0`. -/
theorem genTrig3_vieta_factor_of_roots {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ a₂ φ₁ φ₂ u v : 𝕜}
    (hg₂ : genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ≠ 0) (huv : u ≠ v)
    (hu : genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + u * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
      u ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ = 0)
    (hv : genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + v * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
      v ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ = 0) :
    (∀ y : 𝕜,
      genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + y * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
          y ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ =
        genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ * (y - u) * (y - v)) ∧
      sg3 a₀ a₁ a₂ φ₁ φ₂ = u * v ∧ tg3 a₀ a₁ a₂ φ₁ φ₂ = -(u + v) := by
  have hdiff : (u - v) * (genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
      (u + v) * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂) = 0 := by
    linear_combination hu - hv
  have hg₁ : genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ = -(u + v) * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ := by
    have h0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr huv)
    linear_combination h0
  have hg₀ : genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ = u * v * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ := by
    linear_combination hu - u * hg₁
  have hfac : ∀ y : 𝕜,
      genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + y * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
          y ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ =
        genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ * (y - u) * (y - v) := fun y ↦ by
    rw [hg₀, hg₁]; ring
  exact ⟨hfac, genTrig3_vieta_relations hg₂ hfac⟩

/-- Cross-ratio identity expressed in terms of the roots `u, v` of the Euler quadratic. -/
theorem exp_diff_eq_vieta_ratio {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ a₂ φ₁ φ₂ u v xₖ xₗ : 𝕜}
    (hxₖ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot xₖ)
    (hxₗ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot xₗ)
    (hfac : ∀ y : 𝕜,
      genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + y * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
          y ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ =
        genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ * (y - u) * (y - v)) :
    u ≠ xₗ ∧ v ≠ xₗ ∧
      NormedSpace.exp ((xₖ - xₗ) * φ₁ + (xₖ ^ 2 - xₗ ^ 2) * φ₂) =
        ((u - xₖ) * (v - xₖ)) / ((u - xₗ) * (v - xₗ)) := by
  have hden_ne : genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ * (xₗ - u) * (xₗ - v) ≠ 0 := by
    rw [← hfac xₗ]
    exact genTrig3_root_eval_ne_zero hxₗ φ₁ φ₂
  have hg₂ : genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ≠ 0 := fun h ↦ hden_ne (by simp [h])
  refine ⟨fun h ↦ hden_ne (by simp [h]), fun h ↦ hden_ne (by simp [h]), ?_⟩
  rw [exp_diff_eigenvalue_ratio hxₖ hxₗ φ₁ φ₂, hfac xₖ, hfac xₗ]
  field_simp [hg₂]; ring

/-- Cross-ratio identity in terms of two distinct roots `u ≠ v` of the Euler quadratic. -/
theorem exp_diff_eq_vieta_ratio_of_roots {𝕜 : Type*} [RCLike 𝕜]
    {a₀ a₁ a₂ φ₁ φ₂ u v xₖ xₗ : 𝕜}
    (hg₂ : genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ≠ 0) (huv : u ≠ v)
    (hu : genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + u * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
      u ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ = 0)
    (hv : genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + v * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
      v ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ = 0)
    (hxₖ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot xₖ)
    (hxₗ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot xₗ) :
    u ≠ xₗ ∧ v ≠ xₗ ∧
      NormedSpace.exp ((xₖ - xₗ) * φ₁ + (xₖ ^ 2 - xₗ ^ 2) * φ₂) =
        ((u - xₖ) * (v - xₖ)) / ((u - xₗ) * (v - xₗ)) :=
  exp_diff_eq_vieta_ratio hxₖ hxₗ
    (genTrig3_vieta_factor_of_roots hg₂ huv hu hv).1

/-- Real invariant product identity equating the product of the algebraic invariants at two
Euler-quadratic roots `u, v` to `Real.exp (vandermondeCubic x₁ x₂ x₃ * φ₂)`. -/
theorem vieta_invariant_eq_exp_vandermonde {a₀ a₁ a₂ x₁ x₂ x₃ φ₁ φ₂ u v : ℝ}
    (hx₁ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₁)
    (hx₂ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₂)
    (hx₃ : (riccatiAbelPoly a₀ a₁ a₂).IsRoot x₃)
    (hg₂ : genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ ≠ 0)
    (hfac : ∀ y : ℝ,
      genTrig3₀ a₀ a₁ a₂ φ₁ φ₂ + y * genTrig3₁ a₀ a₁ a₂ φ₁ φ₂ +
          y ^ 2 * genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ =
        genTrig3₂ a₀ a₁ a₂ φ₁ φ₂ * (y - u) * (y - v))
    (hu1 : 0 < (u - x₁) / (u - x₃)) (hu2 : 0 < (u - x₂) / (u - x₃))
    (hv1 : 0 < (v - x₁) / (v - x₃)) (hv2 : 0 < (v - x₂) / (v - x₃)) :
    (((u - x₁) / (u - x₃)) ^ (x₃ - x₂) * ((u - x₂) / (u - x₃)) ^ (x₁ - x₃)) *
      (((v - x₁) / (v - x₃)) ^ (x₃ - x₂) * ((v - x₂) / (v - x₃)) ^ (x₁ - x₃)) =
      Real.exp (vandermondeCubic x₁ x₂ x₃ * φ₂) := by
  obtain ⟨hsg, htg⟩ := genTrig3_vieta_relations hg₂ hfac
  have hinv := riccatiAbel_vieta_invariant hu1 hu2 hv1 hv2
  dsimp only at hinv
  rw [← htg, ← hsg] at hinv
  rw [hinv, mul_comm]
  exact (exp_vandermonde_eq_tg3_sg3_rpow hx₁ hx₂ hx₃ hg₂).2

/-- Closed-form evaluation of `genTrig3₀, genTrig3₁, genTrig3₂` for the nilpotent triple
`(a₀, a₁, a₂) = (0, 0, 0)`. -/
theorem genTrig3_nilpotent {𝕜 : Type*} [RCLike 𝕜] (φ₁ φ₂ : 𝕜) :
    genTrig3₀ (0 : 𝕜) 0 0 φ₁ φ₂ = 1 ∧
      genTrig3₁ (0 : 𝕜) 0 0 φ₁ φ₂ = φ₁ ∧
      genTrig3₂ (0 : 𝕜) 0 0 φ₁ φ₂ = φ₂ + φ₁ ^ 2 / 2 := by
  let E : Matrix (Fin 3) (Fin 3) 𝕜 := companion3 0 0 0
  let A : Matrix (Fin 3) (Fin 3) 𝕜 := φ₁ • E + φ₂ • E ^ 2
  have hA2 : A ^ 2 = φ₁ ^ 2 • E ^ 2 := by
    rw [sq]; ext i j
    (fin_cases i <;> fin_cases j <;> simp [A, E, Matrix.mul_apply, Fin.sum_univ_three]); ring
  have hA3 : A ^ 3 = 0 := by
    rw [pow_succ, hA2]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A, E, Matrix.mul_apply, Fin.sum_univ_three]
  have hAk : ∀ k : ℕ, 3 ≤ k → A ^ k = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [pow_add, hA3, zero_mul]
  have hcol_term : ∀ (i : Fin 3) (k : ℕ),
      (k.factorial : ℚ)⁻¹ • (A ^ k) i 0 =
        (if k = 0 then (1 : Matrix (Fin 3) (Fin 3) 𝕜) i 0 else 0) +
          (if k = 1 then A i 0 else 0) +
          (if k = 2 then (2 : 𝕜)⁻¹ * (A ^ 2) i 0 else 0) := fun i k ↦ by
    rcases k with _ | _ | _ | m
    · simp
    · simp
    · simp [Rat.smul_def, Nat.factorial]
    · rw [hAk (m + 3) (by omega), Matrix.zero_apply, smul_zero]; simp
  have hsum : ∀ i : Fin 3,
      (NormedSpace.exp A) i 0 =
        (1 : Matrix (Fin 3) (Fin 3) 𝕜) i 0 + A i 0 + (2 : 𝕜)⁻¹ * (A ^ 2) i 0 := fun i ↦ by
    have hs := Matrix.exp_series_hasSum_exp_apply A i 0
    have hs3 : HasSum (fun k : ℕ ↦
        (if k = 0 then (1 : Matrix (Fin 3) (Fin 3) 𝕜) i 0 else 0) +
          (if k = 1 then A i 0 else 0) +
          (if k = 2 then (2 : 𝕜)⁻¹ * (A ^ 2) i 0 else 0))
        ((1 : Matrix (Fin 3) (Fin 3) 𝕜) i 0 + A i 0 + (2 : 𝕜)⁻¹ * (A ^ 2) i 0) :=
      ((hasSum_ite_eq 0 _).add (hasSum_ite_eq 1 _)).add (hasSum_ite_eq 2 _)
    simp_rw [hcol_term i] at hs; exact hs.unique hs3
  refine ⟨?_, ?_, ?_⟩
  · rw [genTrig3₀_def, genTrig3Exp_def]; change (NormedSpace.exp A) 0 0 = 1
    rw [hsum 0, hA2]; simp [A, E]
  · rw [genTrig3₁_def, genTrig3Exp_def]; change (NormedSpace.exp A) 1 0 = φ₁
    rw [hsum 1, hA2]; simp [A, E]
  · rw [genTrig3₂_def, genTrig3Exp_def]; change (NormedSpace.exp A) 2 0 = φ₂ + φ₁ ^ 2 / 2
    rw [hsum 2, hA2]; simp [A, E, div_eq_inv_mul, mul_comm]

/-- Witness at `(a₀, a₁, a₂) = (0, 0, 0)` and `(φ₁, φ₂) = (-3 / 2, -5 / 8)` showing that for
the Euler quadratic roots `u = 1, v = 2`, the true Vieta relation is `g₁ / g₂ = -(u + v)`
rather than `u + v`. -/
theorem erratum_vieta_sign_counterexample :
    let g₀ := genTrig3₀ (0 : ℝ) 0 0 (-3 / 2) (-5 / 8)
    let g₁ := genTrig3₁ (0 : ℝ) 0 0 (-3 / 2) (-5 / 8)
    let g₂ := genTrig3₂ (0 : ℝ) 0 0 (-3 / 2) (-5 / 8)
    g₀ = 1 ∧ g₁ = -3 / 2 ∧ g₂ = 1 / 2 ∧ g₂ ≠ 0 ∧
      g₀ + 1 * g₁ + 1 ^ 2 * g₂ = 0 ∧
      g₀ + 2 * g₁ + 2 ^ 2 * g₂ = 0 ∧
      sg3 (0 : ℝ) 0 0 (-3 / 2) (-5 / 8) = 1 * 2 ∧
      tg3 (0 : ℝ) 0 0 (-3 / 2) (-5 / 8) = -(1 + 2 : ℝ) ∧
      tg3 (0 : ℝ) 0 0 (-3 / 2) (-5 / 8) ≠ (1 + 2 : ℝ) := by
  obtain ⟨hg₀, hg₁, hg₂⟩ := genTrig3_nilpotent (-3 / 2 : ℝ) (-5 / 8)
  have hg₂_eq : genTrig3₂ (0 : ℝ) 0 0 (-3 / 2) (-5 / 8) = 1 / 2 := by rw [hg₂]; norm_num
  have hg₂_ne : genTrig3₂ (0 : ℝ) 0 0 (-3 / 2) (-5 / 8) ≠ 0 := by rw [hg₂_eq]; norm_num
  have hu : genTrig3₀ (0 : ℝ) 0 0 (-3 / 2) (-5 / 8) +
      1 * genTrig3₁ (0 : ℝ) 0 0 (-3 / 2) (-5 / 8) +
      1 ^ 2 * genTrig3₂ (0 : ℝ) 0 0 (-3 / 2) (-5 / 8) = 0 := by rw [hg₀, hg₁, hg₂_eq]; norm_num
  have hv : genTrig3₀ (0 : ℝ) 0 0 (-3 / 2) (-5 / 8) +
      2 * genTrig3₁ (0 : ℝ) 0 0 (-3 / 2) (-5 / 8) +
      2 ^ 2 * genTrig3₂ (0 : ℝ) 0 0 (-3 / 2) (-5 / 8) = 0 := by rw [hg₀, hg₁, hg₂_eq]; norm_num
  obtain ⟨_, hsg, htg⟩ := genTrig3_vieta_factor_of_roots hg₂_ne (by norm_num) hu hv
  exact ⟨hg₀, hg₁, hg₂_eq, hg₂_ne, hu, hv, hsg, htg, by rw [htg]; norm_num⟩

end VietaRelations

section LocusTheorem

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Implicit differentiation of the locus `g₂(φ₁(s), s) = 0` at `φ₂`, yielding the slope
`φ₁' = -(g₀ + a₂ g₁) / g₁`. -/
theorem locus_curve_hasDerivAt {a₀ a₁ a₂ φ₂ φ₁' : 𝕜} {φ₁ : 𝕜 → 𝕜}
    (hφ₁ : HasDerivAt φ₁ φ₁' φ₂)
    (hlocus : ∀ᶠ s in nhds φ₂, genTrig3₂ a₀ a₁ a₂ (φ₁ s) s = 0)
    (hg₁ : genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂ ≠ 0) :
    φ₁' =
      -(genTrig3₀ a₀ a₁ a₂ (φ₁ φ₂) φ₂ + a₂ * genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂) /
        genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂ := by
  have hg₂ : genTrig3₂ a₀ a₁ a₂ (φ₁ φ₂) φ₂ = 0 := hlocus.self_of_nhds
  have hcurve := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (φ₁ s, s)) φ₂
    (hasFDerivAt_genTrig3₂ a₀ a₁ a₂ (φ₁ φ₂) φ₂) (hφ₁.prodMk (hasDerivAt_id φ₂))
  have hzero : HasDerivAt (fun s ↦ genTrig3₂ a₀ a₁ a₂ (φ₁ s) s) 0 φ₂ :=
    (hasDerivAt_const φ₂ (0 : 𝕜)).congr_of_eventuallyEq hlocus
  have heq : φ₁' * genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂ +
      (genTrig3₀ a₀ a₁ a₂ (φ₁ φ₂) φ₂ + a₂ * genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂) = 0 := by
    have hu := hcurve.unique hzero
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, hg₂, mul_zero, add_zero, mul_one] at hu
    linear_combination hu
  exact eq_div_of_mul_eq hg₁ (eq_neg_of_add_eq_zero_left heq)

/-- Total derivative of `s ↦ genTrig3₀ a₀ a₁ a₂ (φ₁ s) s` at `φ₂` when `g₂(φ₁ φ₂, φ₂) = 0`. -/
theorem locus_genTrig3₀_hasDerivAt {a₀ a₁ a₂ φ₂ φ₁' : 𝕜} {φ₁ : 𝕜 → 𝕜}
    (hφ₁ : HasDerivAt φ₁ φ₁' φ₂)
    (hg₂ : genTrig3₂ a₀ a₁ a₂ (φ₁ φ₂) φ₂ = 0) :
    HasDerivAt (fun s ↦ genTrig3₀ a₀ a₁ a₂ (φ₁ s) s)
      (a₀ * genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂) φ₂ := by
  have hcurve := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (φ₁ s, s)) φ₂
    (hasFDerivAt_genTrig3₀ a₀ a₁ a₂ (φ₁ φ₂) φ₂) (hφ₁.prodMk (hasDerivAt_id φ₂))
  exact hcurve.congr_deriv (by
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, hg₂]
    ring)

/-- Total derivative of `s ↦ genTrig3₁ a₀ a₁ a₂ (φ₁ s) s` along the implicit locus
`g₂(φ₁(s), s) = 0`. -/
theorem locus_genTrig3₁_hasDerivAt {a₀ a₁ a₂ φ₂ φ₁' : 𝕜} {φ₁ : 𝕜 → 𝕜}
    (hφ₁ : HasDerivAt φ₁ φ₁' φ₂)
    (hlocus : ∀ᶠ s in nhds φ₂, genTrig3₂ a₀ a₁ a₂ (φ₁ s) s = 0)
    (hg₁ : genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂ ≠ 0) :
    let g₀ := genTrig3₀ a₀ a₁ a₂ (φ₁ φ₂) φ₂
    let g₁ := genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂
    HasDerivAt (fun s ↦ genTrig3₁ a₀ a₁ a₂ (φ₁ s) s)
      (-a₁ * g₁ - (g₀ / g₁) * (g₀ + a₂ * g₁)) φ₂ := by
  have hg₂ : genTrig3₂ a₀ a₁ a₂ (φ₁ φ₂) φ₂ = 0 := hlocus.self_of_nhds
  have hslope := locus_curve_hasDerivAt hφ₁ hlocus hg₁
  have hcurve := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (φ₁ s, s)) φ₂
    (hasFDerivAt_genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂) (hφ₁.prodMk (hasDerivAt_id φ₂))
  refine hcurve.congr_deriv ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, hg₂, mul_zero, sub_zero, add_zero, mul_one, hslope]
  ring

/-- Derivative of the quotient `s ↦ g₀(φ₁(s), s) / g₁(φ₁(s), s)` along the implicit locus
`g₂(φ₁(s), s) = 0`. -/
theorem locus_ratio_hasDerivAt {a₀ a₁ a₂ φ₂ φ₁' : 𝕜} {φ₁ : 𝕜 → 𝕜}
    (hφ₁ : HasDerivAt φ₁ φ₁' φ₂)
    (hlocus : ∀ᶠ s in nhds φ₂, genTrig3₂ a₀ a₁ a₂ (φ₁ s) s = 0)
    (hg₁ : genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂ ≠ 0) :
    let g₀ := genTrig3₀ a₀ a₁ a₂ (φ₁ φ₂) φ₂
    let g₁ := genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂
    HasDerivAt (fun s ↦ genTrig3₀ a₀ a₁ a₂ (φ₁ s) s / genTrig3₁ a₀ a₁ a₂ (φ₁ s) s)
      ((a₀ * g₁ ^ 3 + a₁ * g₁ ^ 2 * g₀ + g₀ ^ 3 + a₂ * g₁ * g₀ ^ 2) / g₁ ^ 3) φ₂ := by
  have hd₀ := locus_genTrig3₀_hasDerivAt hφ₁ hlocus.self_of_nhds
  have hd₁ := locus_genTrig3₁_hasDerivAt hφ₁ hlocus hg₁
  convert hd₀.div hd₁ hg₁ using 1
  field_simp [hg₁]; ring

/-- Main locus theorem: along `g₂(φ₁(s), s) = 0` with `g₁ ≠ 0`, the ratio
`u(s) = -g₀(φ₁(s), s) / g₁(φ₁(s), s)` satisfies the cubic Riccati-Abel ODE
`u' = u³ - a₂ u² + a₁ u - a₀`. -/
theorem locus_riccatiAbel_ode {a₀ a₁ a₂ φ₂ φ₁' : 𝕜} {φ₁ : 𝕜 → 𝕜}
    (hφ₁ : HasDerivAt φ₁ φ₁' φ₂)
    (hlocus : ∀ᶠ s in nhds φ₂, genTrig3₂ a₀ a₁ a₂ (φ₁ s) s = 0)
    (hg₁ : genTrig3₁ a₀ a₁ a₂ (φ₁ φ₂) φ₂ ≠ 0) :
    let u : 𝕜 → 𝕜 := fun s ↦ -genTrig3₀ a₀ a₁ a₂ (φ₁ s) s / genTrig3₁ a₀ a₁ a₂ (φ₁ s) s
    HasDerivAt u (u φ₂ ^ 3 - a₂ * u φ₂ ^ 2 + a₁ * u φ₂ - a₀) φ₂ := by
  have hneg := (locus_ratio_hasDerivAt hφ₁ hlocus hg₁).neg
  have hfun : (fun s ↦ -genTrig3₀ a₀ a₁ a₂ (φ₁ s) s / genTrig3₁ a₀ a₁ a₂ (φ₁ s) s) =
      fun s ↦ -(genTrig3₀ a₀ a₁ a₂ (φ₁ s) s / genTrig3₁ a₀ a₁ a₂ (φ₁ s) s) :=
    funext fun s ↦ neg_div _ _
  rw [hfun]; convert hneg using 1; dsimp only; field_simp [hg₁]; ring

end LocusTheorem

section NonVacuityAndErratum6

/-- Nilpotent non-vacuity witness: for `(a₀, a₁, a₂) = (0, 0, 0)` over `ℝ`, the curve
`φ₁ t = Real.sqrt (-2 * t)` solves `genTrig3₂ = 0` on `(-∞, 0)` and produces the solution
`u s = -(Real.sqrt (-2 * s))⁻¹` of `u' = u ^ 3`. -/
theorem locus_nonvacuity_nilpotent {s : ℝ} (hs : s < 0) :
    let φ₁ : ℝ → ℝ := fun t ↦ Real.sqrt (-2 * t)
    let u : ℝ → ℝ := fun t ↦
      -genTrig3₀ (0 : ℝ) 0 0 (φ₁ t) t / genTrig3₁ (0 : ℝ) 0 0 (φ₁ t) t
    (∀ t ∈ Set.Iio (0 : ℝ), genTrig3₂ (0 : ℝ) 0 0 (φ₁ t) t = 0) ∧
      genTrig3₁ (0 : ℝ) 0 0 (φ₁ s) s ≠ 0 ∧
      u s = -(Real.sqrt (-2 * s))⁻¹ ∧
      HasDerivAt u (u s ^ 3) s := by
  intro φ₁ u
  have hloc : ∀ t ∈ Set.Iio (0 : ℝ), genTrig3₂ (0 : ℝ) 0 0 (φ₁ t) t = 0 := fun t ht ↦ by
    rw [(genTrig3_nilpotent (φ₁ t) t).2.2]; dsimp only [φ₁]
    rw [Real.sq_sqrt (by linarith [Set.mem_Iio.mp ht])]; ring
  have hs_pos : 0 < -2 * s := by linarith
  have hg₁_eq : genTrig3₁ (0 : ℝ) 0 0 (φ₁ s) s = Real.sqrt (-2 * s) :=
    (genTrig3_nilpotent (φ₁ s) s).2.1
  have hg₁_ne : genTrig3₁ (0 : ℝ) 0 0 (φ₁ s) s ≠ 0 :=
    hg₁_eq ▸ (Real.sqrt_pos.mpr hs_pos).ne'
  have hu_eq : u s = -(Real.sqrt (-2 * s))⁻¹ := by
    dsimp only [u]; rw [(genTrig3_nilpotent (φ₁ s) s).1, hg₁_eq, neg_div, one_div]
  have hφ₁ : HasDerivAt φ₁ ((-2 : ℝ) / (2 * Real.sqrt (-2 * s))) s :=
    (by simpa using (hasDerivAt_id s).const_mul (-2 : ℝ) :
      HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) s).sqrt hs_pos.ne'
  have hode := locus_riccatiAbel_ode hφ₁
    (Filter.eventually_of_mem (Iio_mem_nhds hs) hloc) hg₁_ne
  simp only [zero_mul, sub_zero, add_zero] at hode
  exact ⟨hloc, hg₁_ne, hu_eq, hode⟩

/-- Closed-form evaluation of `genTrig3₀, genTrig3₁, genTrig3₂` for `(a₀, a₁, a₂) = (0, -1, 0)`
over `ℝ` via the eigenvalues `0, 1, -1` of `X ^ 3 - X`. -/
theorem genTrig3_0_negOne_0 (φ₁ φ₂ : ℝ) :
    genTrig3₀ (0 : ℝ) (-1) 0 φ₁ φ₂ = 1 ∧
      genTrig3₁ (0 : ℝ) (-1) 0 φ₁ φ₂ = Real.exp φ₂ * Real.sinh φ₁ ∧
      genTrig3₂ (0 : ℝ) (-1) 0 φ₁ φ₂ = Real.exp φ₂ * Real.cosh φ₁ - 1 := by
  have hroot : ∀ x : ℝ, x ∈ ({0, 1, -1} : Set ℝ) →
      (riccatiAbelPoly (0 : ℝ) (-1) 0).IsRoot x := by
    rintro x (rfl | rfl | rfl) <;> (rw [Polynomial.IsRoot, eval_riccatiAbelPoly]; ring)
  have h0 := exp_eigenvalue_eq_genTrig3 (hroot 0 (by simp)) φ₁ φ₂
  have h1 := exp_eigenvalue_eq_genTrig3 (hroot 1 (by simp)) φ₁ φ₂
  have hn1 := exp_eigenvalue_eq_genTrig3 (hroot (-1) (by simp)) φ₁ φ₂
  simp only [← Real.exp_eq_exp_ℝ] at h0 h1 hn1
  have hg₀ : genTrig3₀ (0 : ℝ) (-1) 0 φ₁ φ₂ = 1 := by simpa using h0.symm
  rw [hg₀] at h1 hn1
  simp only [one_mul, one_pow, neg_one_mul, neg_one_sq] at h1 hn1
  have hp : Real.exp (φ₁ + φ₂) = Real.exp φ₂ * Real.exp φ₁ := by rw [add_comm, Real.exp_add]
  have hm : Real.exp (-φ₁ + φ₂) = Real.exp φ₂ * Real.exp (-φ₁) := by rw [add_comm, Real.exp_add]
  have hg₁ : genTrig3₁ (0 : ℝ) (-1) 0 φ₁ φ₂ = Real.exp φ₂ * Real.sinh φ₁ := by
    rw [Real.sinh_eq]
    have hdiff : Real.exp (φ₁ + φ₂) - Real.exp (-φ₁ + φ₂) =
        2 * genTrig3₁ (0 : ℝ) (-1) 0 φ₁ φ₂ := by linear_combination h1 - hn1
    rw [hp, hm] at hdiff; linarith
  have hg₂ : genTrig3₂ (0 : ℝ) (-1) 0 φ₁ φ₂ = Real.exp φ₂ * Real.cosh φ₁ - 1 := by
    rw [Real.cosh_eq]
    have hsum : Real.exp (φ₁ + φ₂) + Real.exp (-φ₁ + φ₂) =
        2 + 2 * genTrig3₂ (0 : ℝ) (-1) 0 φ₁ φ₂ := by linear_combination h1 + hn1
    rw [hp, hm] at hsum; linarith
  exact ⟨hg₀, hg₁, hg₂⟩

/-- Distinct-root non-vacuity witness: for `(a₀, a₁, a₂) = (0, -1, 0)` over `ℝ`, the curve
`φ₁ t = Real.arcosh (Real.exp (-t))` solves `genTrig3₂ = 0` on `(-∞, 0)` and produces a
solution `u` of `u' = u ^ 3 - u`. -/
theorem locus_nonvacuity_distinct_roots {s : ℝ} (hs : s < 0) :
    let φ₁ : ℝ → ℝ := fun t ↦ Real.arcosh (Real.exp (-t))
    let u : ℝ → ℝ := fun t ↦
      -genTrig3₀ (0 : ℝ) (-1) 0 (φ₁ t) t / genTrig3₁ (0 : ℝ) (-1) 0 (φ₁ t) t
    (∀ t ∈ Set.Iio (0 : ℝ), genTrig3₂ (0 : ℝ) (-1) 0 (φ₁ t) t = 0) ∧
      genTrig3₁ (0 : ℝ) (-1) 0 (φ₁ s) s ≠ 0 ∧
      u s = -(Real.exp s * Real.sqrt ((Real.exp (-s)) ^ 2 - 1))⁻¹ ∧
      HasDerivAt u (u s ^ 3 - u s) s := by
  intro φ₁ u
  have hloc : ∀ t ∈ Set.Iio (0 : ℝ), genTrig3₂ (0 : ℝ) (-1) 0 (φ₁ t) t = 0 := fun t ht ↦ by
    have h1 : 1 ≤ Real.exp (-t) := Real.one_le_exp (neg_nonneg.mpr (le_of_lt ht))
    rw [(genTrig3_0_negOne_0 (φ₁ t) t).2.2]
    dsimp only [φ₁]
    rw [Real.cosh_arcosh h1, ← Real.exp_add, add_neg_cancel, Real.exp_zero, sub_self]
  have hs_gt1 : 1 < Real.exp (-s) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hs)
  have hrad_pos : 0 < (Real.exp (-s)) ^ 2 - 1 := by nlinarith
  have hg₁_eq : genTrig3₁ (0 : ℝ) (-1) 0 (φ₁ s) s =
      Real.exp s * Real.sqrt ((Real.exp (-s)) ^ 2 - 1) := by
    rw [(genTrig3_0_negOne_0 (φ₁ s) s).2.1]
    dsimp only [φ₁]; rw [Real.sinh_arcosh hs_gt1.le]
  have hg₁_ne : genTrig3₁ (0 : ℝ) (-1) 0 (φ₁ s) s ≠ 0 := by
    rw [hg₁_eq]; exact mul_ne_zero (Real.exp_pos s).ne' (Real.sqrt_pos.mpr hrad_pos).ne'
  have hu_eq : u s = -(Real.exp s * Real.sqrt ((Real.exp (-s)) ^ 2 - 1))⁻¹ := by
    dsimp only [u]; rw [(genTrig3_0_negOne_0 (φ₁ s) s).1, hg₁_eq, neg_div, one_div]
  have hφ₁ : HasDerivAt φ₁
      ((Real.sqrt ((Real.exp (-s)) ^ 2 - 1))⁻¹ * (-Real.exp (-s))) s := by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id s).neg.exp
    simpa [Function.comp_def] using (Real.hasDerivAt_arcosh hs_gt1).comp s hexp
  have hev : ∀ᶠ t in nhds s, genTrig3₂ (0 : ℝ) (-1) 0 (φ₁ t) t = 0 :=
    Filter.eventually_of_mem (Iio_mem_nhds hs) hloc
  have hode := locus_riccatiAbel_ode hφ₁ hev hg₁_ne
  exact ⟨hloc, hg₁_ne, hu_eq, by convert hode using 1; ring⟩

/-- Counterexample along the genuine `(a₀, a₁, a₂) = (0, -1, 0)` locus solution at
`s = -Real.log 2`: `u s = -2 / Real.sqrt 3` satisfies `u' = u ^ 3 - u` and violates the
printed formula `-a₀ + a₁ u² + u³ - a₂ u²`. -/
theorem erratum_4_24_counterexample :
    let φ₁ : ℝ → ℝ := fun t ↦ Real.arcosh (Real.exp (-t))
    let u : ℝ → ℝ := fun t ↦
      -genTrig3₀ (0 : ℝ) (-1) 0 (φ₁ t) t / genTrig3₁ (0 : ℝ) (-1) 0 (φ₁ t) t
    let s : ℝ := -Real.log 2
    (∀ t ∈ Set.Iio (0 : ℝ), genTrig3₂ (0 : ℝ) (-1) 0 (φ₁ t) t = 0) ∧
      genTrig3₁ (0 : ℝ) (-1) 0 (φ₁ s) s ≠ 0 ∧
      u s = -2 / Real.sqrt 3 ∧
      HasDerivAt u (u s ^ 3 - u s) s ∧
      deriv u s = u s ^ 3 - u s ∧
      deriv u s ≠ -(0 : ℝ) + (-1 : ℝ) * u s ^ 2 + u s ^ 3 - (0 : ℝ) * u s ^ 2 := by
  intro φ₁ u s
  have hs : s < 0 := neg_lt_zero.mpr (Real.log_pos (by norm_num))
  obtain ⟨hloc, hg₁_ne, hu_eq, hode⟩ := locus_nonvacuity_distinct_roots hs
  have hexp_neg_s : Real.exp (-s) = 2 := by simpa [s] using Real.exp_log (by norm_num)
  have hexp_s : Real.exp s = 1 / 2 := by
    dsimp only [s]; rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hu_val : u s = -2 / Real.sqrt 3 := by
    dsimp only [u] at hu_eq ⊢; rw [hu_eq, hexp_s, hexp_neg_s]; norm_num; ring
  have hderiv : deriv u s = u s ^ 3 - u s := hode.deriv
  have hne : deriv u s ≠ -(0 : ℝ) + (-1 : ℝ) * u s ^ 2 + u s ^ 3 - (0 : ℝ) * u s ^ 2 := by
    rw [hderiv, hu_val]
    have hneg_u : -2 / Real.sqrt 3 < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
    have hsq_pos : 0 < (-2 / Real.sqrt 3) ^ 2 := sq_pos_of_ne_zero hneg_u.ne
    intro heq; linarith
  exact ⟨hloc, hg₁_ne, hu_val, hode, hderiv, hne⟩

end NonVacuityAndErratum6

end Papers.arxiv_1210_2228

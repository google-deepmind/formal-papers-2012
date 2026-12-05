module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamei Yuan and Hong You,
   "Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras", arXiv:1204.6373 (v1),
   https://arxiv.org/abs/1204.6373v1. Original paper copyright (c) 2012 Lamei Yuan and Hong You,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.HomAlgebra.HomNovikovPoisson
public import Mathlib.Analysis.Complex.Exponential

/-!
# Hom-Novikov-Poisson Algebras, Tensor Products, Derivations, and Shifted Group Algebras

Formalization of Definition 2.8 and Section 5 of Lamei Yuan and Hong You, *Hom-Novikov Algebras and
Hom-Novikov-Poisson Algebras* (`arXiv:1204.6373v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_1204_6373.isMultiplicativeHomNovikovPoisson_iff_axioms`,
  `Papers.arxiv_1204_6373.isHomNovikovPoisson_id_iff_novikovPoisson`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikovPoisson_id_iff_novikovPoisson`,
  `Papers.arxiv_1204_6373.yauTwist_isMultiplicativeHomNovikovPoisson_of_novikovPoisson`: unpacked
  Hom-Novikov-Poisson axioms, untwisted recovery at `LinearMap.id`, and Yau twisting from
  Novikov-Poisson algebras.
- `Papers.arxiv_1204_6373.tensor_isNovikovPoissonBilin`,
  `Papers.arxiv_1204_6373.tensorMap_isNovikovPoissonEnd`,
  `Papers.arxiv_1204_6373.tensor_twistBilin_comm`,
  `Papers.arxiv_1204_6373.tensor_yauTwist_isMultiplicativeHomNovikovPoisson`,
  `Papers.arxiv_1204_6373.tensor_isHomNovikovPoisson`,
  `Papers.arxiv_1204_6373.tensor_isMultiplicativeHomNovikovPoisson`: tensor products of
  Novikov-Poisson algebras,
  commutation of tensor products with Yau twisting, and tensor products of Hom-Novikov-Poisson
  algebras.
- `Papers.arxiv_1204_6373.isHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation`,
  `isMultiplicativeHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation`,
  `Papers.arxiv_1204_6373.rightOpMul_complex_polynomial_two_smul_counterexample`:
  derivation construction of
  Hom-Novikov-Poisson algebras from commutative Hom-associative algebras and complex polynomial
  multiplicativity counterexample.
- `Papers.arxiv_1204_6373.xuDerivation_isBilinDerivation`,
  `Papers.arxiv_1204_6373.xuDerivation_isBilinDerivation_of_leftId`,
  `Papers.arxiv_1204_6373.unitalNovikovPoisson_cdot_star_one`,
  `Papers.arxiv_1204_6373.unitalNovikovPoisson_xuDerivation_eq_comm`,
  `Papers.arxiv_1204_6373.unitalNovikovPoisson_commute_xuDerivation`,
  `Papers.arxiv_1204_6373.unitalNovikovPoisson_isBilinDerivation_twistBilin_xuDerivation`,
  `Papers.arxiv_1204_6373.unitalNovikovPoisson_doubleTwist_isMultiplicativeHomNovikovPoisson`:
  Xu's unital
  Novikov-Poisson derivation and the unital endomorphism double-twist construction.
- `Papers.arxiv_1204_6373.complexShiftedBasis`, `Papers.arxiv_1204_6373.complexShiftedCdot`,
  `Papers.arxiv_1204_6373.complexShiftedDeriv1`,
  `Papers.arxiv_1204_6373.complexShiftedAst`, `Papers.arxiv_1204_6373.complexShiftedDeriv2`,
  `Papers.arxiv_1204_6373.complexShiftedTwist`,
  `Papers.arxiv_1204_6373.complexShiftedBullet`, `Papers.arxiv_1204_6373.complexShiftedStar`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikovPoisson_complexShifted`,
  `Papers.arxiv_1204_6373.complexShiftedStar_basis`,
  `Papers.arxiv_1204_6373.commBilin_complexShiftedStar_ne_zero`,
  `Papers.arxiv_1204_6373.intComplexShifted_witness`: complex shifted group-algebra
  Hom-Novikov-Poisson family on
  `Δ →₀ ℂ` with `Complex.exp` twisting and concrete noncommutative infinite-dimensional witness.

## Source correspondence

From `main.tex`:
- Definition 2.8 (`\label{Hom-NP}`, `main.tex:346-363`):
  `HomAlgebra.IsHomNovikovPoisson`, `HomAlgebra.IsMultiplicativeHomNovikovPoisson`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikovPoisson_iff_axioms`,
  `Papers.arxiv_1204_6373.isHomNovikovPoisson_id_iff_novikovPoisson`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikovPoisson_id_iff_novikovPoisson`.
- Proposition 5.1 (`\label{prop3}`, `main.tex:876-905`):
  `Papers.arxiv_1204_6373.yauTwist_isMultiplicativeHomNovikovPoisson_of_novikovPoisson`.
- Tensor product construction and Theorem 5.2 (`\label{tensor1}`,
  `main.tex:182-184`, `main.tex:915-1004`): `Papers.arxiv_1204_6373.tensor_isNovikovPoissonBilin`,
  `Papers.arxiv_1204_6373.tensorMap_isNovikovPoissonEnd`,
  `Papers.arxiv_1204_6373.tensor_twistBilin_comm`,
  `Papers.arxiv_1204_6373.tensor_yauTwist_isMultiplicativeHomNovikovPoisson`,
  `Papers.arxiv_1204_6373.tensor_isHomNovikovPoisson`,
  `Papers.arxiv_1204_6373.tensor_isMultiplicativeHomNovikovPoisson`.
- Theorem 5.3 (`\label{theorem2}`, `main.tex:1010-1050`):
  `Papers.arxiv_1204_6373.isHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation`,
  `isMultiplicativeHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation`,
  `Papers.arxiv_1204_6373.rightOpMul_complex_polynomial_two_smul_counterexample`.
- Proposition 5.4 (`\label{p5}`, `main.tex:1053-1065`):
  `NovikovPoisson.xuDerivation`, `Papers.arxiv_1204_6373.xuDerivation_isBilinDerivation`,
  `Papers.arxiv_1204_6373.xuDerivation_isBilinDerivation_of_leftId`.
- Example 5.5 (`\label{ex3}`, `main.tex:1070-1098`):
  `Papers.arxiv_1204_6373.unitalNovikovPoisson_cdot_star_one`,
  `Papers.arxiv_1204_6373.unitalNovikovPoisson_xuDerivation_eq_comm`,
  `Papers.arxiv_1204_6373.unitalNovikovPoisson_commute_xuDerivation`,
  `Papers.arxiv_1204_6373.unitalNovikovPoisson_isBilinDerivation_twistBilin_xuDerivation`,
  `Papers.arxiv_1204_6373.unitalNovikovPoisson_doubleTwist_isMultiplicativeHomNovikovPoisson`.
- Example 5.6 (`\label{ex2}`, `main.tex:1099-1162`): `Papers.arxiv_1204_6373.complexExpChar`,
  `Papers.arxiv_1204_6373.complexShiftedBasis`, `Papers.arxiv_1204_6373.complexShiftedCdot`,
  `Papers.arxiv_1204_6373.complexShiftedDeriv1`,
  `Papers.arxiv_1204_6373.complexShiftedAst`, `Papers.arxiv_1204_6373.complexShiftedDeriv2`,
  `Papers.arxiv_1204_6373.complexShiftedTwist`,
  `Papers.arxiv_1204_6373.complexShiftedBullet`, `Papers.arxiv_1204_6373.complexShiftedStar`,
  `Papers.arxiv_1204_6373.isCommAssocBilin_complexShiftedCdot`,
  `Papers.arxiv_1204_6373.isBilinDerivation_complexShiftedDeriv1`,
  `Papers.arxiv_1204_6373.isNovikovPoissonBilin_complexShifted`,
  `Papers.arxiv_1204_6373.complexShiftedCdot_id_neg`,
  `Papers.arxiv_1204_6373.complexShiftedDeriv2_eq_deriv1`,
  `Papers.arxiv_1204_6373.complexShiftedDeriv2_eq_comm`,
  `Papers.arxiv_1204_6373.isBilinDerivation_complexShiftedDeriv2`,
  `Papers.arxiv_1204_6373.isNovikovPoissonEnd_complexShiftedTwist`,
  `Papers.arxiv_1204_6373.complexShiftedTwist_id_neg`,
  `Papers.arxiv_1204_6373.commute_complexShiftedDeriv2_twist`,
  `Papers.arxiv_1204_6373.isCommHomAssoc_complexShiftedBullet`,
  `Papers.arxiv_1204_6373.isBilinDerivation_complexShiftedBullet_deriv2`,
  `Papers.arxiv_1204_6373.complexShiftedStar_basis`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikovPoisson_complexShifted`,
  `Papers.arxiv_1204_6373.commBilin_complexShiftedStar_ne_zero`,
  `Papers.arxiv_1204_6373.intComplexShifted_witness`.

## Formalization Notes

1. **Multiplicativity in Theorem 5.3 (`\label{theorem2}`, `main.tex:1010-1020`)**: Definition
2.8 defines a Hom-Novikov-Poisson algebra `(A, ·, ⋆, α)` with `α` required to be
   an algebra homomorphism preserving both `·` and `⋆`, whereas Definition 2.4 defines a
   Hom-associative algebra `(A, ·, α)` with `α` assumed only linear. Under the hypotheses stated in
   Theorem 5.3 (`(A, ·, α)` commutative Hom-associative and `∂` a derivation commuting with `α`),
   `x ⋆ y = x · ∂(y)` satisfies all structural Hom-Novikov-Poisson identities checked in lines
   1021-1050 (`Papers.arxiv_1204_6373.isHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation`),
   yet `α` need not
   preserve `·` or `⋆`: on `A = ℂ[t]` (`Polynomial ℂ`) with usual multiplication, `α = 2 • id`, and
   `∂ = d/dt`, all hypotheses of Theorem 5.3 hold while `α(1 · t) = 2t ≠ 4t = α(1) · α(t)` and
   `α(1 ⋆ t) = 2 ≠ 4 = α(1) ⋆ α(t)`
   (`Papers.arxiv_1204_6373.rightOpMul_complex_polynomial_two_smul_counterexample`). Adding
   `HomAlgebra.IsMultiplicative cdot α` yields the full multiplicative Hom-Novikov-Poisson
   conclusion (`isMultiplicativeHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6373

/-! ### 1. Definition 2.8 and Yau Twisting of Novikov-Poisson Algebras -/

section BasicsAndTwisting
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Explicit unpacked characterization of a multiplicative Hom-Novikov-Poisson `R`-algebra
`(A, cdot, star, α)` in terms of `NovikovPoisson.IsNovikovPoissonEnd cdot star α`,
`HomAlgebra.IsMultiplicativeHomNovikov star α`, `HomAlgebra.IsCommHomAssoc cdot α`, mixed
associativity `(x · y) * α(z) = α(x) · (y * z)`, and mixed Leibniz symmetry
`(x * y) · α(z) - α(x) * (y · z) = (y * x) · α(z) - α(y) * (x · z)`. -/
theorem isMultiplicativeHomNovikovPoisson_iff_axioms (cdot star : A →ₗ[R] A →ₗ[R] A)
    (α : Module.End R A) :
    HomAlgebra.IsMultiplicativeHomNovikovPoisson cdot star α ↔
      NovikovPoisson.IsNovikovPoissonEnd cdot star α ∧
        HomAlgebra.IsMultiplicativeHomNovikov star α ∧
        HomAlgebra.IsCommHomAssoc cdot α ∧
        (∀ x y z : A, star (cdot x y) (α z) = cdot (α x) (star y z)) ∧
        (∀ x y z : A, cdot (star x y) (α z) - star (α x) (cdot y z) =
          cdot (star y x) (α z) - star (α y) (cdot x z)) := by
  rw [HomAlgebra.isMultiplicativeHomNovikovPoisson_iff, HomAlgebra.isHomNovikovPoisson_iff,
    HomAlgebra.isMultiplicativeHomNovikov_iff, NovikovPoisson.isNovikovPoissonEnd_iff,
    HomAlgebra.isMultiplicative_iff]
  tauto

/-- Setting `α = LinearMap.id` in a structural Hom-Novikov-Poisson `R`-algebra recovers
Novikov-Poisson `R`-algebras. -/
theorem isHomNovikovPoisson_id_iff_novikovPoisson (cdot star : A →ₗ[R] A →ₗ[R] A) :
    HomAlgebra.IsHomNovikovPoisson cdot star LinearMap.id ↔
      NovikovPoisson.IsNovikovPoissonBilin cdot star :=
  HomAlgebra.isHomNovikovPoisson_id_iff cdot star

/-- Setting `α = LinearMap.id` in a multiplicative Hom-Novikov-Poisson `R`-algebra recovers
Novikov-Poisson `R`-algebras. -/
theorem isMultiplicativeHomNovikovPoisson_id_iff_novikovPoisson
    (cdot star : A →ₗ[R] A →ₗ[R] A) :
    HomAlgebra.IsMultiplicativeHomNovikovPoisson cdot star LinearMap.id ↔
      NovikovPoisson.IsNovikovPoissonBilin cdot star :=
  HomAlgebra.isMultiplicativeHomNovikovPoisson_id_iff cdot star

/-- **Yau twisting of Novikov-Poisson algebras**: if `(A, cdot, star)` is a Novikov-Poisson
`R`-algebra (with `cdot` commutative associative and `star` left Novikov) and `α : Module.End R A`
is a Novikov-Poisson algebra homomorphism, then `(A, twistBilin cdot α, twistBilin star α, α)` is a
multiplicative Hom-Novikov-Poisson `R`-algebra. -/
theorem yauTwist_isMultiplicativeHomNovikovPoisson_of_novikovPoisson
    {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star)
    (hα : NovikovPoisson.IsNovikovPoissonEnd cdot star α) :
    HomAlgebra.IsMultiplicativeHomNovikovPoisson (HomAlgebra.twistBilin cdot α)
      (HomAlgebra.twistBilin star α) α :=
  HomAlgebra.isMultiplicativeHomNovikovPoisson_twistBilin_of_novikovPoisson hNP hα

end BasicsAndTwisting

/-! ### 2. Tensor Products of Novikov-Poisson and Hom-Novikov-Poisson Algebras -/

section TensorProducts
open TensorProduct
variable {R A₁ A₂ : Type*} [CommRing R] [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂]
  [Module R A₂]

/-- The tensor product `(tensorCdot cdot₁ cdot₂, tensorStar cdot₁ star₁ cdot₂ star₂)` of two
Novikov-Poisson `R`-algebras on `A₁` and `A₂` is a Novikov-Poisson `R`-algebra on `A₁ ⊗[R] A₂`. -/
theorem tensor_isNovikovPoissonBilin {cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    (h₁ : NovikovPoisson.IsNovikovPoissonBilin cdot₁ star₁)
    (h₂ : NovikovPoisson.IsNovikovPoissonBilin cdot₂ star₂) :
    NovikovPoisson.IsNovikovPoissonBilin (NovikovPoisson.tensorCdot cdot₁ cdot₂)
      (NovikovPoisson.tensorStar cdot₁ star₁ cdot₂ star₂) :=
  h₁.tensor h₂

/-- If `α` and `β` are Novikov-Poisson algebra homomorphisms on `A₁` and `A₂`, then
`TensorProduct.map α β` is a Novikov-Poisson algebra homomorphism on `A₁ ⊗[R] A₂`. -/
theorem tensorMap_isNovikovPoissonEnd {cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {α : Module.End R A₁} {β : Module.End R A₂}
    (hα : NovikovPoisson.IsNovikovPoissonEnd cdot₁ star₁ α)
    (hβ : NovikovPoisson.IsNovikovPoissonEnd cdot₂ star₂ β) :
    NovikovPoisson.IsNovikovPoissonEnd (NovikovPoisson.tensorCdot cdot₁ cdot₂)
      (NovikovPoisson.tensorStar cdot₁ star₁ cdot₂ star₂) (TensorProduct.map α β) :=
  hα.tensorMap hβ

/-- Tensor product operations on `A₁ ⊗[R] A₂` commute with Yau twisting:
`ν¹_α ⊗ ν²_β = (ν¹ ⊗ ν²)_{α ⊗ β}` and `μ¹_α ⊗ μ²_β = (μ¹ ⊗ μ²)_{α ⊗ β}`. -/
theorem tensor_twistBilin_comm (cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (α : Module.End R A₁) (β : Module.End R A₂) :
    NovikovPoisson.tensorCdot (HomAlgebra.twistBilin cdot₁ α) (HomAlgebra.twistBilin cdot₂ β) =
        HomAlgebra.twistBilin (NovikovPoisson.tensorCdot cdot₁ cdot₂) (TensorProduct.map α β) ∧
      NovikovPoisson.tensorStar (HomAlgebra.twistBilin cdot₁ α) (HomAlgebra.twistBilin star₁ α)
          (HomAlgebra.twistBilin cdot₂ β) (HomAlgebra.twistBilin star₂ β) =
        HomAlgebra.twistBilin (NovikovPoisson.tensorStar cdot₁ star₁ cdot₂ star₂)
          (TensorProduct.map α β) :=
  ⟨HomAlgebra.tensorCdot_twistBilin cdot₁ cdot₂ α β,
    HomAlgebra.tensorStar_twistBilin cdot₁ star₁ cdot₂ star₂ α β⟩

/-- For any Novikov-Poisson `R`-algebras `(A₁, cdot₁, star₁)` and `(A₂, cdot₂, star₂)` with
Novikov-Poisson algebra homomorphisms `α` and `β`, the tensor product of their Yau twists forms a
multiplicative Hom-Novikov-Poisson `R`-algebra on `A₁ ⊗[R] A₂` with twisting map
`TensorProduct.map α β`. -/
theorem tensor_yauTwist_isMultiplicativeHomNovikovPoisson
    {cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    {α : Module.End R A₁} {β : Module.End R A₂}
    (h₁ : NovikovPoisson.IsNovikovPoissonBilin cdot₁ star₁)
    (h₂ : NovikovPoisson.IsNovikovPoissonBilin cdot₂ star₂)
    (hα : NovikovPoisson.IsNovikovPoissonEnd cdot₁ star₁ α)
    (hβ : NovikovPoisson.IsNovikovPoissonEnd cdot₂ star₂ β) :
    HomAlgebra.IsMultiplicativeHomNovikovPoisson
      (NovikovPoisson.tensorCdot (HomAlgebra.twistBilin cdot₁ α) (HomAlgebra.twistBilin cdot₂ β))
      (NovikovPoisson.tensorStar (HomAlgebra.twistBilin cdot₁ α) (HomAlgebra.twistBilin star₁ α)
        (HomAlgebra.twistBilin cdot₂ β) (HomAlgebra.twistBilin star₂ β))
      (TensorProduct.map α β) :=
  HomAlgebra.isMultiplicativeHomNovikovPoisson_tensor_twistBilin h₁ h₂ hα hβ

/-- The tensor product of any two Hom-Novikov-Poisson `R`-algebras is a Hom-Novikov-Poisson
`R`-algebra under `TensorProduct.map α β`. -/
theorem tensor_isHomNovikovPoisson {cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {α : Module.End R A₁}
    {cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {β : Module.End R A₂}
    (h₁ : HomAlgebra.IsHomNovikovPoisson cdot₁ star₁ α)
    (h₂ : HomAlgebra.IsHomNovikovPoisson cdot₂ star₂ β) :
    HomAlgebra.IsHomNovikovPoisson (NovikovPoisson.tensorCdot cdot₁ cdot₂)
      (NovikovPoisson.tensorStar cdot₁ star₁ cdot₂ star₂) (TensorProduct.map α β) :=
  h₁.tensor h₂

/-- The tensor product of any two multiplicative Hom-Novikov-Poisson `R`-algebras is a
multiplicative Hom-Novikov-Poisson `R`-algebra under `TensorProduct.map α β`. -/
theorem tensor_isMultiplicativeHomNovikovPoisson {cdot₁ star₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {α : Module.End R A₁} {cdot₂ star₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {β : Module.End R A₂}
    (h₁ : HomAlgebra.IsMultiplicativeHomNovikovPoisson cdot₁ star₁ α)
    (h₂ : HomAlgebra.IsMultiplicativeHomNovikovPoisson cdot₂ star₂ β) :
    HomAlgebra.IsMultiplicativeHomNovikovPoisson (NovikovPoisson.tensorCdot cdot₁ cdot₂)
      (NovikovPoisson.tensorStar cdot₁ star₁ cdot₂ star₂) (TensorProduct.map α β) :=
  h₁.tensor h₂

end TensorProducts

/-! ### 3. Derivation Construction of Hom-Novikov-Poisson Algebras and Polynomial Counterexample -/

section DerivationConstruction
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- If `(A, cdot, α)` is a commutative Hom-associative `R`-algebra and `d : Module.End R A` is a
derivation of `cdot` commuting with `α`, then `x ⋆ y = cdot x (d y)`
(`NovikovPoisson.rightOpMul cdot d`) makes `(A, cdot, ⋆, α)` satisfy all structural
Hom-Novikov-Poisson identities (`HomAlgebra.IsHomNovikovPoisson`). -/
theorem isHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation {cdot : A →ₗ[R] A →ₗ[R] A}
    {α d : Module.End R A} (hCA : HomAlgebra.IsCommHomAssoc cdot α)
    (hd : HomAlgebra.IsBilinDerivation cdot d) (hcomm : Commute d α) :
    HomAlgebra.IsHomNovikovPoisson cdot (NovikovPoisson.rightOpMul cdot d) α :=
  HomAlgebra.isHomNovikovPoisson_rightOpMul_of_derivation hCA hcomm hd

/-- Multiplicative derivation construction: if `(A, cdot, α)` is a commutative Hom-associative
`R`-algebra, `α` is multiplicative for `cdot`, and `d : Module.End R A` is a derivation of `cdot`
commuting with `α`, then `(A, cdot, NovikovPoisson.rightOpMul cdot d, α)` is a multiplicative
Hom-Novikov-Poisson `R`-algebra. -/
theorem isMultiplicativeHomNovikovPoisson_rightOpMul_of_commHomAssoc_derivation
    {cdot : A →ₗ[R] A →ₗ[R] A} {α d : Module.End R A} (hCA : HomAlgebra.IsCommHomAssoc cdot α)
    (hmult : HomAlgebra.IsMultiplicative cdot α) (hd : HomAlgebra.IsBilinDerivation cdot d)
    (hcomm : Commute d α) :
    HomAlgebra.IsMultiplicativeHomNovikovPoisson cdot (NovikovPoisson.rightOpMul cdot d) α :=
  HomAlgebra.isMultiplicativeHomNovikovPoisson_rightOpMul_of_derivation hCA hmult hcomm hd

end DerivationConstruction

section PolynomialCounterexample

/-- On the complex polynomial algebra `A = Polynomial ℂ` with `cdot = LinearMap.mul ℂ (Polynomial
ℂ)`, `α = (2 : ℂ) • LinearMap.id`, and `d = Polynomial.derivative`, `(A, cdot, α)` is commutative
Hom-associative, `d` is a derivation of `cdot` commuting with `α`, and `(A, cdot, rightOpMul cdot d,
α)` satisfies `HomAlgebra.IsHomNovikovPoisson`, yet `α` preserves neither `cdot` nor `rightOpMul
cdot d`, so `¬ HomAlgebra.IsMultiplicativeHomNovikovPoisson cdot (rightOpMul cdot d) α`. -/
theorem rightOpMul_complex_polynomial_two_smul_counterexample :
    let cdot : Polynomial ℂ →ₗ[ℂ] Polynomial ℂ →ₗ[ℂ] Polynomial ℂ :=
      LinearMap.mul ℂ (Polynomial ℂ)
    let α : Module.End ℂ (Polynomial ℂ) := (2 : ℂ) • LinearMap.id
    let d : Module.End ℂ (Polynomial ℂ) := Polynomial.derivative
    HomAlgebra.IsCommHomAssoc cdot α ∧
      HomAlgebra.IsBilinDerivation cdot d ∧
      Commute d α ∧
      HomAlgebra.IsHomNovikovPoisson cdot (NovikovPoisson.rightOpMul cdot d) α ∧
      ¬ HomAlgebra.IsMultiplicative cdot α ∧
      ¬ HomAlgebra.IsMultiplicative (NovikovPoisson.rightOpMul cdot d) α ∧
      ¬ HomAlgebra.IsMultiplicativeHomNovikovPoisson cdot (NovikovPoisson.rightOpMul cdot d) α := by
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hnot_cdot := HomAlgebra.not_isMultiplicative_mul_polynomial_two_smul_id h2
  have hnot_star := HomAlgebra.not_isMultiplicative_rightOpMul_derivative_two_smul_id h2
  exact ⟨HomAlgebra.isCommHomAssoc_polynomial_two_smul_id ℂ,
    HomAlgebra.isBilinDerivation_polynomial_derivative ℂ,
    HomAlgebra.commute_polynomial_derivative_two_smul_id ℂ,
    HomAlgebra.isHomNovikovPoisson_polynomial_two_smul_id ℂ,
    hnot_cdot, hnot_star, fun hM ↦ hnot_cdot hM.isMultiplicative_cdot⟩

end PolynomialCounterexample

/-! ### 4. Xu's Unital Novikov-Poisson Derivation and Unital Double-Twist Construction -/

section UnitalDoubleTwist
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- **Xu's unital Novikov-Poisson derivation**: in any Novikov-Poisson `R`-algebra `(A, cdot, star)`
with left `cdot`-identity `e` (`∀ x, cdot e x = x`), the linear map
`NovikovPoisson.xuDerivation cdot star e` (`x ↦ star e x - cdot (star e e) x`) is a derivation of
`(A, cdot)`. -/
theorem xuDerivation_isBilinDerivation_of_leftId {cdot star : A →ₗ[R] A →ₗ[R] A} {e : A}
    (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star) (he : ∀ x : A, cdot e x = x) :
    HomAlgebra.IsBilinDerivation cdot (NovikovPoisson.xuDerivation cdot star e) :=
  HomAlgebra.isBilinDerivation_iff.mpr (NovikovPoisson.xuDerivation_map_mul hNP he)

/-- Two-sided identity formulation of Xu's unital Novikov-Poisson derivation theorem: if `e`
satisfies `cdot e x = x ∧ cdot x e = x` for all `x : A`, then
`NovikovPoisson.xuDerivation cdot star e` is a derivation of `(A, cdot)`. -/
theorem xuDerivation_isBilinDerivation {cdot star : A →ₗ[R] A →ₗ[R] A} {e : A}
    (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star)
    (he : ∀ x : A, cdot e x = x ∧ cdot x e = x) :
    HomAlgebra.IsBilinDerivation cdot (NovikovPoisson.xuDerivation cdot star e) :=
  xuDerivation_isBilinDerivation_of_leftId hNP fun x ↦ (he x).1

/-- In any Novikov-Poisson `R`-algebra `(A, cdot, star)` with left `cdot`-identity `e`,
`cdot x (star e e) = star x e` holds for all `x : A`. -/
theorem unitalNovikovPoisson_cdot_star_one {cdot star : A →ₗ[R] A →ₗ[R] A} {e : A}
    (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star) (he : ∀ x : A, cdot e x = x) (x : A) :
    cdot x (star e e) = star x e :=
  NovikovPoisson.cdot_star_one_one_eq_star_one hNP he x

/-- In any Novikov-Poisson `R`-algebra `(A, cdot, star)` with left `cdot`-identity `e`, Xu's
derivation simplifies to `xuDerivation cdot star e x = star e x - star x e`. -/
theorem unitalNovikovPoisson_xuDerivation_eq_comm {cdot star : A →ₗ[R] A →ₗ[R] A} {e : A}
    (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star) (he : ∀ x : A, cdot e x = x) (x : A) :
    NovikovPoisson.xuDerivation cdot star e x = star e x - star x e :=
  NovikovPoisson.xuDerivation_eq_sub hNP he x

/-- Every Novikov-Poisson endomorphism `α` of `(A, cdot, star)` with left `cdot`-identity `e`
commutes with `NovikovPoisson.xuDerivation cdot star e` (even without assuming `α e = e`). -/
theorem unitalNovikovPoisson_commute_xuDerivation {cdot star : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {e : A} (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star)
    (he : ∀ x : A, cdot e x = x) (hα : NovikovPoisson.IsNovikovPoissonEnd cdot star α) :
    Commute (NovikovPoisson.xuDerivation cdot star e) α :=
  HomAlgebra.commute_xuDerivation_of_isNovikovPoissonEnd hNP he hα

/-- For any Novikov-Poisson `R`-algebra `(A, cdot, star)` with left `cdot`-identity `e` and
Novikov-Poisson endomorphism `α`, `NovikovPoisson.xuDerivation cdot star e` is a derivation of the
twisted commutative Hom-associative product `x • y = α (cdot x y)`. -/
theorem unitalNovikovPoisson_isBilinDerivation_twistBilin_xuDerivation
    {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {e : A}
    (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star) (he : ∀ x : A, cdot e x = x)
    (hα : NovikovPoisson.IsNovikovPoissonEnd cdot star α) :
    HomAlgebra.IsBilinDerivation (HomAlgebra.twistBilin cdot α)
      (NovikovPoisson.xuDerivation cdot star e) :=
  HomAlgebra.isBilinDerivation_twistBilin_xuDerivation hNP he hα

/-- **Unital Novikov-Poisson double-twist construction**: for any Novikov-Poisson `R`-algebra
`(A, cdot, star)` with left `cdot`-identity `e` and any Novikov-Poisson endomorphism `α`, setting
`bullet := twistBilin cdot α` and `∂ := xuDerivation cdot star e` makes
`(A, bullet, rightOpMul bullet ∂, α)` a multiplicative Hom-Novikov-Poisson `R`-algebra. -/
theorem unitalNovikovPoisson_doubleTwist_isMultiplicativeHomNovikovPoisson
    {cdot star : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {e : A}
    (hNP : NovikovPoisson.IsNovikovPoissonBilin cdot star) (he : ∀ x : A, cdot e x = x)
    (hα : NovikovPoisson.IsNovikovPoissonEnd cdot star α) :
    HomAlgebra.IsMultiplicativeHomNovikovPoisson (HomAlgebra.twistBilin cdot α)
      (NovikovPoisson.rightOpMul (HomAlgebra.twistBilin cdot α)
        (NovikovPoisson.xuDerivation cdot star e)) α :=
  HomAlgebra.isMultiplicativeHomNovikovPoisson_twistBilin_xuDerivation hNP he hα

end UnitalDoubleTwist

/-! ### 5. Complex Shifted Group-Algebra Hom-Novikov-Poisson Family on `Δ →₀ ℂ` -/

section ComplexShiftedGroupAlgebra

/-- Exponential character `a ↦ Complex.exp (a : ℂ)` on an additive subgroup `Δ : AddSubgroup ℂ`. -/
noncomputable def complexExpChar (Δ : AddSubgroup ℂ) (a : Δ) : ℂ :=
  Complex.exp (a : ℂ)

/-- Definitional evaluation of `Papers.arxiv_1204_6373.complexExpChar`. -/
theorem complexExpChar_def (Δ : AddSubgroup ℂ) (a : Δ) :
    complexExpChar Δ a = Complex.exp (a : ℂ) := rfl

@[simp, grind =] theorem complexExpChar_apply (Δ : AddSubgroup ℂ) (a : Δ) :
    complexExpChar Δ a = Complex.exp (a : ℂ) := rfl

/-- `complexExpChar Δ` converts addition in `Δ` to multiplication in `ℂ`. -/
theorem complexExpChar_add (Δ : AddSubgroup ℂ) (a b : Δ) :
    complexExpChar Δ (a + b) = complexExpChar Δ a * complexExpChar Δ b := by
  simp only [complexExpChar_apply, AddSubgroup.coe_add, Complex.exp_add]

/-- `complexExpChar Δ` sends `0 : Δ` to `1 : ℂ`. -/
theorem complexExpChar_zero (Δ : AddSubgroup ℂ) : complexExpChar Δ 0 = 1 := by
  simp only [complexExpChar_apply, AddSubgroup.coe_zero, Complex.exp_zero]

/-- Standard basis element `x_a := Finsupp.single a 1` of the complex vector space `Δ →₀ ℂ`. -/
noncomputable def complexShiftedBasis (Δ : AddSubgroup ℂ) (a : Δ) : Δ →₀ ℂ :=
  Finsupp.single a 1

/-- Definitional unfolding of `Papers.arxiv_1204_6373.complexShiftedBasis`. -/
theorem complexShiftedBasis_def (Δ : AddSubgroup ℂ) (a : Δ) :
    complexShiftedBasis Δ a = Finsupp.single a 1 := rfl

/-- Shifted commutative associative multiplication `x_a · x_b = x_{a + b + q}` on `Δ →₀ ℂ`. -/
noncomputable def complexShiftedCdot {Δ : AddSubgroup ℂ} (q : Δ) :
    (Δ →₀ ℂ) →ₗ[ℂ] (Δ →₀ ℂ) →ₗ[ℂ] (Δ →₀ ℂ) :=
  HomAlgebra.shiftedGroupCdot ℂ q

/-- Definitional unfolding of `Papers.arxiv_1204_6373.complexShiftedCdot`. -/
theorem complexShiftedCdot_def {Δ : AddSubgroup ℂ} (q : Δ) :
    complexShiftedCdot q = HomAlgebra.shiftedGroupCdot ℂ q := rfl

@[simp, grind =] theorem complexShiftedCdot_single {Δ : AddSubgroup ℂ} (q a b : Δ) (r s : ℂ) :
    complexShiftedCdot q (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a + b + q) (r * s) :=
  HomAlgebra.shiftedGroupCdot_single ℂ q a b r s

/-- Basis multiplication rule `x_a · x_b = x_{a + b + q}` on `Δ →₀ ℂ`. -/
theorem complexShiftedCdot_basis {Δ : AddSubgroup ℂ} (q a b : Δ) :
    complexShiftedCdot q (complexShiftedBasis Δ a) (complexShiftedBasis Δ b) =
      complexShiftedBasis Δ (a + b + q) := by
  rw [complexShiftedBasis_def, complexShiftedBasis_def, complexShiftedBasis_def,
    complexShiftedCdot_single, mul_one]

/-- First derivation `∂₁(x_a) = f(a + q) x_a` on `Δ →₀ ℂ` associated to `f : Δ →+ ℂ`. -/
noncomputable def complexShiftedDeriv1 {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    Module.End ℂ (Δ →₀ ℂ) :=
  HomAlgebra.shiftedGroupDeriv ℂ q f

/-- Definitional unfolding of `Papers.arxiv_1204_6373.complexShiftedDeriv1`. -/
theorem complexShiftedDeriv1_def {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    complexShiftedDeriv1 q f = HomAlgebra.shiftedGroupDeriv ℂ q f := rfl

@[simp, grind =] theorem complexShiftedDeriv1_single {Δ : AddSubgroup ℂ} (q a : Δ) (f : Δ →+ ℂ)
    (r : ℂ) :
    complexShiftedDeriv1 q f (Finsupp.single a r) = Finsupp.single a (f (a + q) * r) :=
  HomAlgebra.shiftedGroupDeriv_single ℂ q a f r

/-- Basis formula `∂₁(x_a) = f(a + q) • x_a` on `Δ →₀ ℂ`. -/
theorem complexShiftedDeriv1_basis {Δ : AddSubgroup ℂ} (q a : Δ) (f : Δ →+ ℂ) :
    complexShiftedDeriv1 q f (complexShiftedBasis Δ a) = f (a + q) • complexShiftedBasis Δ a := by
  rw [complexShiftedBasis_def, complexShiftedDeriv1_single, Finsupp.smul_single, smul_eq_mul]

/-- Untwisted Novikov product `x_a * x_b = x_a · ∂₁(x_b) = f(b + q) x_{a + b + q}` on `Δ →₀ ℂ`. -/
noncomputable def complexShiftedAst {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    (Δ →₀ ℂ) →ₗ[ℂ] (Δ →₀ ℂ) →ₗ[ℂ] (Δ →₀ ℂ) :=
  HomAlgebra.shiftedGroupStar ℂ q f

/-- Definitional unfolding of `Papers.arxiv_1204_6373.complexShiftedAst`. -/
theorem complexShiftedAst_def {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    complexShiftedAst q f = HomAlgebra.shiftedGroupStar ℂ q f := rfl

@[simp, grind =] theorem complexShiftedAst_single {Δ : AddSubgroup ℂ} (q a b : Δ) (f : Δ →+ ℂ)
    (r s : ℂ) :
    complexShiftedAst q f (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a + b + q) (r * (f (b + q) * s)) :=
  HomAlgebra.shiftedGroupStar_single ℂ q a b f r s

/-- Basis formula `x_a * x_b = f(b + q) • x_{a + b + q}` on `Δ →₀ ℂ`. -/
theorem complexShiftedAst_basis {Δ : AddSubgroup ℂ} (q a b : Δ) (f : Δ →+ ℂ) :
    complexShiftedAst q f (complexShiftedBasis Δ a) (complexShiftedBasis Δ b) =
      f (b + q) • complexShiftedBasis Δ (a + b + q) := by
  rw [complexShiftedBasis_def, complexShiftedBasis_def, complexShiftedBasis_def,
    complexShiftedAst_single, one_mul, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Second derivation `∂₂` defined via Xu's unital commutator formula at the identity `x_{-q}`:
`∂₂(x) = xuDerivation (complexShiftedCdot q) (complexShiftedAst q f) x_{-q} x`. -/
noncomputable def complexShiftedDeriv2 {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    Module.End ℂ (Δ →₀ ℂ) :=
  NovikovPoisson.xuDerivation (complexShiftedCdot q) (complexShiftedAst q f)
    (complexShiftedBasis Δ (-q))

/-- Definitional unfolding of `Papers.arxiv_1204_6373.complexShiftedDeriv2`. -/
theorem complexShiftedDeriv2_def {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    complexShiftedDeriv2 q f =
      NovikovPoisson.xuDerivation (complexShiftedCdot q) (complexShiftedAst q f)
        (complexShiftedBasis Δ (-q)) := rfl

/-- Exponential twisting map `α(x_a) = e^{a + q} x_a` on `Δ →₀ ℂ`. -/
noncomputable def complexShiftedTwist {Δ : AddSubgroup ℂ} (q : Δ) : Module.End ℂ (Δ →₀ ℂ) :=
  HomAlgebra.shiftedGroupTwist ℂ q (complexExpChar Δ)

/-- Definitional unfolding of `Papers.arxiv_1204_6373.complexShiftedTwist`. -/
theorem complexShiftedTwist_def {Δ : AddSubgroup ℂ} (q : Δ) :
    complexShiftedTwist q = HomAlgebra.shiftedGroupTwist ℂ q (complexExpChar Δ) := rfl

@[simp, grind =] theorem complexShiftedTwist_single {Δ : AddSubgroup ℂ} (q a : Δ) (r : ℂ) :
    complexShiftedTwist q (Finsupp.single a r) =
      Finsupp.single a (Complex.exp ((a : ℂ) + (q : ℂ)) * r) := by
  rw [complexShiftedTwist_def, HomAlgebra.shiftedGroupTwist_single, complexExpChar_apply,
    AddSubgroup.coe_add]

/-- Basis formula `α(x_a) = e^{a + q} • x_a` on `Δ →₀ ℂ`. -/
theorem complexShiftedTwist_basis {Δ : AddSubgroup ℂ} (q a : Δ) :
    complexShiftedTwist q (complexShiftedBasis Δ a) =
      Complex.exp ((a : ℂ) + (q : ℂ)) • complexShiftedBasis Δ a := by
  rw [complexShiftedBasis_def, complexShiftedTwist_single, Finsupp.smul_single, smul_eq_mul]

/-- Twisted commutative Hom-associative product `x_a • x_b = α(x_a · x_b)` on `Δ →₀ ℂ`. -/
noncomputable def complexShiftedBullet {Δ : AddSubgroup ℂ} (q : Δ) :
    (Δ →₀ ℂ) →ₗ[ℂ] (Δ →₀ ℂ) →ₗ[ℂ] (Δ →₀ ℂ) :=
  HomAlgebra.shiftedGroupHomCdot ℂ q (complexExpChar Δ)

/-- Definitional unfolding of `Papers.arxiv_1204_6373.complexShiftedBullet`. -/
theorem complexShiftedBullet_def {Δ : AddSubgroup ℂ} (q : Δ) :
    complexShiftedBullet q = HomAlgebra.shiftedGroupHomCdot ℂ q (complexExpChar Δ) := rfl

/-- `complexShiftedBullet q` equals the Yau twist `twistBilin (complexShiftedCdot q)
(complexShiftedTwist q)`. -/
theorem complexShiftedBullet_eq_twistBilin {Δ : AddSubgroup ℂ} (q : Δ) :
    complexShiftedBullet q =
      HomAlgebra.twistBilin (complexShiftedCdot q) (complexShiftedTwist q) := by
  rw [complexShiftedBullet_def, HomAlgebra.shiftedGroupHomCdot_def, complexShiftedCdot_def,
    complexShiftedTwist_def]

@[simp, grind =] theorem complexShiftedBullet_single {Δ : AddSubgroup ℂ} (q a b : Δ) (r s : ℂ) :
    complexShiftedBullet q (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a + b + q) (Complex.exp ((a : ℂ) + (b : ℂ) + 2 * (q : ℂ)) * (r * s)) := by
  have hcast : ((a + b + 2 • q : Δ) : ℂ) = (a : ℂ) + (b : ℂ) + 2 * (q : ℂ) := by
    push_cast
    ring
  rw [complexShiftedBullet_def, HomAlgebra.shiftedGroupHomCdot_single, complexExpChar_apply, hcast]

/-- Double-twisted Hom-Novikov product `x ⋆ y = x • ∂₂(y)` on `Δ →₀ ℂ`. -/
noncomputable def complexShiftedStar {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    (Δ →₀ ℂ) →ₗ[ℂ] (Δ →₀ ℂ) →ₗ[ℂ] (Δ →₀ ℂ) :=
  NovikovPoisson.rightOpMul (complexShiftedBullet q) (complexShiftedDeriv2 q f)

/-- Definitional unfolding of `Papers.arxiv_1204_6373.complexShiftedStar`. -/
theorem complexShiftedStar_def {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    complexShiftedStar q f =
      NovikovPoisson.rightOpMul (complexShiftedBullet q) (complexShiftedDeriv2 q f) := rfl

/-- `(Δ →₀ ℂ, complexShiftedCdot q)` is a commutative associative `ℂ`-algebra. -/
theorem isCommAssocBilin_complexShiftedCdot {Δ : AddSubgroup ℂ} (q : Δ) :
    NovikovPoisson.IsCommAssocBilin (complexShiftedCdot q) := by
  rw [complexShiftedCdot_def]
  exact HomAlgebra.isCommAssocBilin_shiftedGroupCdot ℂ q

/-- `complexShiftedDeriv1 q f` is a derivation of `(Δ →₀ ℂ, complexShiftedCdot q)`. -/
theorem isBilinDerivation_complexShiftedDeriv1 {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    HomAlgebra.IsBilinDerivation (complexShiftedCdot q) (complexShiftedDeriv1 q f) := by
  rw [complexShiftedCdot_def, complexShiftedDeriv1_def]
  exact HomAlgebra.isBilinDerivation_shiftedGroupDeriv ℂ q f

/-- `(Δ →₀ ℂ, complexShiftedCdot q, complexShiftedAst q f)` is a Novikov-Poisson `ℂ`-algebra. -/
theorem isNovikovPoissonBilin_complexShifted {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    NovikovPoisson.IsNovikovPoissonBilin (complexShiftedCdot q) (complexShiftedAst q f) := by
  rw [complexShiftedCdot_def, complexShiftedAst_def]
  exact HomAlgebra.isNovikovPoissonBilin_shiftedGroup ℂ q f

/-- `x_{-q}` (`complexShiftedBasis Δ (-q)`) is a two-sided identity element of
`(Δ →₀ ℂ, complexShiftedCdot q)`. -/
theorem complexShiftedCdot_id_neg {Δ : AddSubgroup ℂ} (q : Δ) (x : Δ →₀ ℂ) :
    complexShiftedCdot q (complexShiftedBasis Δ (-q)) x = x ∧
      complexShiftedCdot q x (complexShiftedBasis Δ (-q)) = x := by
  rw [complexShiftedCdot_def, complexShiftedBasis_def]
  exact ⟨HomAlgebra.shiftedGroupCdot_single_neg_one_left ℂ q x,
    HomAlgebra.shiftedGroupCdot_single_neg_one_right ℂ q x⟩

/-- Xu's derivation `complexShiftedDeriv2 q f` at the identity `x_{-q}` coincides with
`complexShiftedDeriv1 q f`. -/
theorem complexShiftedDeriv2_eq_deriv1 {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    complexShiftedDeriv2 q f = complexShiftedDeriv1 q f := by
  rw [complexShiftedDeriv2_def, complexShiftedCdot_def, complexShiftedAst_def,
    complexShiftedBasis_def, HomAlgebra.xuDerivation_shiftedGroup, complexShiftedDeriv1_def]

/-- Commutator formula `∂₂(x) = x_{-q} * x - x * x_{-q}` on `Δ →₀ ℂ`. -/
theorem complexShiftedDeriv2_eq_comm {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) (x : Δ →₀ ℂ) :
    complexShiftedDeriv2 q f x =
      complexShiftedAst q f (complexShiftedBasis Δ (-q)) x -
        complexShiftedAst q f x (complexShiftedBasis Δ (-q)) := by
  rw [complexShiftedDeriv2_def]
  exact NovikovPoisson.xuDerivation_eq_sub (isNovikovPoissonBilin_complexShifted q f)
    (fun y ↦ (complexShiftedCdot_id_neg q y).1) x

/-- `complexShiftedDeriv2 q f` is a derivation of `(Δ →₀ ℂ, complexShiftedCdot q)`. -/
theorem isBilinDerivation_complexShiftedDeriv2 {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    HomAlgebra.IsBilinDerivation (complexShiftedCdot q) (complexShiftedDeriv2 q f) := by
  rw [complexShiftedDeriv2_eq_deriv1]
  exact isBilinDerivation_complexShiftedDeriv1 q f

/-- `complexShiftedTwist q` is a Novikov-Poisson algebra homomorphism of
`(Δ →₀ ℂ, complexShiftedCdot q, complexShiftedAst q f)`. -/
theorem isNovikovPoissonEnd_complexShiftedTwist {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    NovikovPoisson.IsNovikovPoissonEnd (complexShiftedCdot q) (complexShiftedAst q f)
      (complexShiftedTwist q) := by
  rw [complexShiftedCdot_def, complexShiftedAst_def, complexShiftedTwist_def]
  exact HomAlgebra.isNovikovPoissonEnd_shiftedGroupTwist f (complexExpChar_add Δ)

/-- `complexShiftedTwist q` fixes the identity element `x_{-q}`. -/
theorem complexShiftedTwist_id_neg {Δ : AddSubgroup ℂ} (q : Δ) :
    complexShiftedTwist q (complexShiftedBasis Δ (-q)) = complexShiftedBasis Δ (-q) := by
  rw [complexShiftedTwist_def, complexShiftedBasis_def]
  exact HomAlgebra.shiftedGroupTwist_single_neg_one q (complexExpChar_zero Δ)

/-- `complexShiftedDeriv2 q f` commutes with `complexShiftedTwist q`. -/
theorem commute_complexShiftedDeriv2_twist {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    Commute (complexShiftedDeriv2 q f) (complexShiftedTwist q) := by
  rw [complexShiftedDeriv2_def]
  exact unitalNovikovPoisson_commute_xuDerivation (isNovikovPoissonBilin_complexShifted q f)
    (fun x ↦ (complexShiftedCdot_id_neg q x).1) (isNovikovPoissonEnd_complexShiftedTwist q f)

/-- `complexShiftedStar q f` coincides with `HomAlgebra.shiftedGroupHomStar ℂ q f
(complexExpChar Δ)`. -/
theorem complexShiftedStar_eq_shiftedGroupHomStar {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    complexShiftedStar q f = HomAlgebra.shiftedGroupHomStar ℂ q f (complexExpChar Δ) := by
  rw [complexShiftedStar_def, complexShiftedDeriv2_eq_deriv1, complexShiftedBullet_def,
    complexShiftedDeriv1_def, HomAlgebra.shiftedGroupHomStar_def]

@[simp, grind =] theorem complexShiftedStar_single {Δ : AddSubgroup ℂ} (q a b : Δ) (f : Δ →+ ℂ)
    (r s : ℂ) :
    complexShiftedStar q f (Finsupp.single a r) (Finsupp.single b s) =
      Finsupp.single (a + b + q)
        (Complex.exp ((a : ℂ) + (b : ℂ) + 2 * (q : ℂ)) * (r * (f (b + q) * s))) := by
  have hcast : ((a + b + 2 • q : Δ) : ℂ) = (a : ℂ) + (b : ℂ) + 2 * (q : ℂ) := by
    push_cast
    ring
  rw [complexShiftedStar_eq_shiftedGroupHomStar, HomAlgebra.shiftedGroupHomStar_single,
    complexExpChar_apply, hcast]

/-- Explicit basis multiplication formula `x_a ⋆ x_b = e^{a + b + 2q} f(b + q) • x_{a + b + q}` on
`Δ →₀ ℂ`. -/
theorem complexShiftedStar_basis {Δ : AddSubgroup ℂ} (q a b : Δ) (f : Δ →+ ℂ) :
    complexShiftedStar q f (complexShiftedBasis Δ a) (complexShiftedBasis Δ b) =
      (Complex.exp ((a : ℂ) + (b : ℂ) + 2 * (q : ℂ)) * f (b + q)) •
        complexShiftedBasis Δ (a + b + q) := by
  rw [complexShiftedBasis_def, complexShiftedBasis_def, complexShiftedBasis_def,
    complexShiftedStar_single, one_mul, mul_one, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- `(Δ →₀ ℂ, complexShiftedBullet q, complexShiftedStar q f, complexShiftedTwist q)` is a
multiplicative Hom-Novikov-Poisson `ℂ`-algebra for every additive subgroup `Δ : AddSubgroup ℂ`,
shift `q : Δ`, and additive homomorphism `f : Δ →+ ℂ`. -/
theorem isMultiplicativeHomNovikovPoisson_complexShifted {Δ : AddSubgroup ℂ} (q : Δ)
    (f : Δ →+ ℂ) :
    HomAlgebra.IsMultiplicativeHomNovikovPoisson (complexShiftedBullet q)
      (complexShiftedStar q f) (complexShiftedTwist q) := by
  rw [complexShiftedBullet_def, complexShiftedStar_eq_shiftedGroupHomStar, complexShiftedTwist_def]
  exact HomAlgebra.isMultiplicativeHomNovikovPoisson_shiftedGroup q f (complexExpChar_add Δ)

/-- `(Δ →₀ ℂ, complexShiftedBullet q, complexShiftedTwist q)` is a commutative Hom-associative
`ℂ`-algebra. -/
theorem isCommHomAssoc_complexShiftedBullet {Δ : AddSubgroup ℂ} (q : Δ) :
    HomAlgebra.IsCommHomAssoc (complexShiftedBullet q) (complexShiftedTwist q) :=
  (isMultiplicativeHomNovikovPoisson_complexShifted q
    (0 : Δ →+ ℂ)).isHomNovikovPoisson.isCommHomAssoc

/-- `complexShiftedDeriv2 q f` is a derivation of `(Δ →₀ ℂ, complexShiftedBullet q)`. -/
theorem isBilinDerivation_complexShiftedBullet_deriv2 {Δ : AddSubgroup ℂ} (q : Δ) (f : Δ →+ ℂ) :
    HomAlgebra.IsBilinDerivation (complexShiftedBullet q) (complexShiftedDeriv2 q f) := by
  rw [complexShiftedBullet_eq_twistBilin, complexShiftedDeriv2_def]
  exact unitalNovikovPoisson_isBilinDerivation_twistBilin_xuDerivation
    (isNovikovPoissonBilin_complexShifted q f) (fun x ↦ (complexShiftedCdot_id_neg q x).1)
    (isNovikovPoissonEnd_complexShiftedTwist q f)

/-- Whenever `f : Δ →+ ℂ` is nontrivial (`f ≠ 0`, so `Δ` is automatically nonzero), the
double-twisted Hom-Novikov product `complexShiftedStar q f` on `Δ →₀ ℂ` is noncommutative
(`HomAlgebra.commBilin (complexShiftedStar q f) ≠ 0`). -/
theorem commBilin_complexShiftedStar_ne_zero {Δ : AddSubgroup ℂ} (q : Δ) {f : Δ →+ ℂ}
    (hf : f ≠ 0) :
    HomAlgebra.commBilin (complexShiftedStar q f) ≠ 0 := by
  have hc : ∃ c : Δ, f c ≠ 0 := by
    by_contra! hall
    exact hf (AddMonoidHom.ext hall)
  obtain ⟨c, hfc⟩ := hc
  intro h0
  have heval := congr(($(h0) (Finsupp.single (c - q) 1) (Finsupp.single (-q) 1)) (c - q))
  have hsum1 : c - q + -q + q = c - q := by abel
  have hsum2 : -q + (c - q) + q = c - q := by abel
  have hsub : c - q + q = c := sub_add_cancel c q
  simp only [HomAlgebra.commBilin_apply, complexShiftedStar_single, neg_add_cancel, f.map_zero,
    mul_zero, Finsupp.single_zero, zero_sub, hsum1, hsum2, hsub, one_mul, mul_one,
    LinearMap.zero_apply, Finsupp.coe_neg, Pi.neg_apply, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.single_eq_same, neg_eq_zero] at heval
  exact mul_ne_zero (Complex.exp_ne_zero _) hfc heval

/-- Concrete nonzero additive subgroup `ℤ ⊆ ℂ`, defined as `(Int.castAddHom ℂ).range`. -/
def intComplexAddSubgroup : AddSubgroup ℂ :=
  (Int.castAddHom ℂ).range

/-- Definitional unfolding of `Papers.arxiv_1204_6373.intComplexAddSubgroup`. -/
theorem intComplexAddSubgroup_def : intComplexAddSubgroup = (Int.castAddHom ℂ).range := rfl

/-- Joint infinite-dimensional complex intended-domain witness: on `intComplexAddSubgroup →₀ ℂ`
with `q = 0` and additive inclusion `f = intComplexAddSubgroup.subtype`, `intComplexAddSubgroup` is
nontrivial, `f ≠ 0`, `complexShiftedTwist 0 ≠ LinearMap.id`, `complexShiftedStar 0 f` is
noncommutative, and `(complexShiftedBullet 0, complexShiftedStar 0 f, complexShiftedTwist 0)` is a
multiplicative Hom-Novikov-Poisson `ℂ`-algebra. -/
theorem intComplexShifted_witness :
    let Δ := intComplexAddSubgroup
    let q : Δ := 0
    let f : Δ →+ ℂ := Δ.subtype
    Nontrivial Δ ∧
      f ≠ 0 ∧
      complexShiftedTwist q ≠ LinearMap.id ∧
      HomAlgebra.commBilin (complexShiftedStar q f) ≠ 0 ∧
      HomAlgebra.IsMultiplicativeHomNovikovPoisson (complexShiftedBullet q)
        (complexShiftedStar q f) (complexShiftedTwist q) := by
  let e₁ : intComplexAddSubgroup := ⟨1, 1, Int.cast_one⟩
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    exact one_ne_zero (congrArg Subtype.val h)
  have hf_ne : intComplexAddSubgroup.subtype ≠ 0 := by
    intro h0
    have h1 : intComplexAddSubgroup.subtype e₁ = 0 := congr($h0 e₁)
    exact one_ne_zero h1
  have htwist_ne : complexShiftedTwist (0 : intComplexAddSubgroup) ≠ LinearMap.id := by
    intro hid
    have h1 := congr(($(hid) (Finsupp.single e₁ 1)) e₁)
    simp only [complexShiftedTwist_single, AddSubgroup.coe_zero, add_zero, mul_one,
      LinearMap.id_apply, Finsupp.single_eq_same] at h1
    have hexp : Complex.exp ((1 : ℝ) : ℂ) = 1 := by simpa [e₁] using h1
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one] at hexp
    exact (ne_of_gt (Real.one_lt_exp_iff.mpr one_pos)) (Complex.ofReal_injective hexp)
  exact ⟨⟨⟨e₁, 0, he₁_ne⟩⟩, hf_ne, htwist_ne, commBilin_complexShiftedStar_ne_zero 0 hf_ne,
    isMultiplicativeHomNovikovPoisson_complexShifted 0 intComplexAddSubgroup.subtype⟩

end ComplexShiftedGroupAlgebra

end Papers.arxiv_1204_6373

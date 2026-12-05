module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamei Yuan and Hong You,
   "Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras", arXiv:1204.6373 (v1),
   https://arxiv.org/abs/1204.6373v1. Original paper copyright (c) 2012 Lamei Yuan and Hong You,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.HomAlgebra.HomNovikov
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Hom-Novikov Algebras, Twisting, Untwisting, and Superalgebra Operator Models

Formalization of Sections 2 and 3 of Lamei Yuan and Hong You, *Hom-Novikov Algebras and
Hom-Novikov-Poisson Algebras* (`arXiv:1204.6373v1`, `main.tex`,
excluding Definition 2.8 on Hom-Novikov-Poisson algebras, which is treated with Section 5).

## Main declarations

- `Papers.arxiv_1204_6373.mulAssociator_symm_iff`,
  `Papers.arxiv_1204_6373.subAdjacentLieAlgebraOfLeftSymmetric`,
  `Papers.arxiv_1204_6373.subAdjacentLieAlgebraOfNovikov`,
  `Papers.arxiv_1204_6373.lieAlgebraOfHomLieIdCharZero`,
  `Papers.arxiv_1204_6373.isHomLie_commBilin_of_isHomAssoc`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_iff_axioms`,
  `Papers.arxiv_1204_6373.yauTwist_isMultiplicativeHomNovikov_of_novikov`: associator
  left-symmetry, sub-adjacent
  Lie algebras, characteristic-zero Hom-Lie recovery, and Yau's twisting construction.
- `Papers.arxiv_1204_6373.commBilin_cyclic_identities_of_isHomNovikov`,
  `Papers.arxiv_1204_6373.commBilin_cyclic_identities_of_isMultiplicativeHomNovikov`,
  `Papers.arxiv_1204_6373.subAdjacentHomLie_of_isHomNovikov`,
  `Papers.arxiv_1204_6373.subAdjacentHomLie_of_isMultiplicativeHomNovikov`: cyclic commutator
  identities and
  sub-adjacent Hom-Lie algebras of Hom-Novikov algebras.
- `Papers.arxiv_1204_6373.IsRegularHomNovikov`,
  `Papers.arxiv_1204_6373.IsRegularHomNovikov.isLeftNovikovBilin_twistBilin_symm`,
  `Papers.arxiv_1204_6373.isLeftNovikovBilin_twistBilin_of_involutive`,
  `Papers.arxiv_1204_6373.untwistedLieAlgebraOfRegular`,
  `Papers.arxiv_1204_6373.untwistedLieAlgebraOfInvolutive`: regular and involutive Hom-Novikov
  untwisting to
  Novikov and Lie algebras.
- `Papers.arxiv_1204_6373.isHomNovikov_rightOpMul_of_commHomAssoc`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_rightOpMul_of_commHomAssoc`,
  `Papers.arxiv_1204_6373.rightOpMul_complex_two_smul_counterexample`,
  `Papers.arxiv_1204_6373.isLeftNovikovBilin_rightOpMul_of_commAssoc`: right-operator Hom-Novikov
  and Novikov
  constructions from `∂(x ∂(y)) = ∂(x) ∂(y)` and complex multiplicativity counterexample.
- `Papers.arxiv_1204_6373.laurentSuperGen`, `Papers.arxiv_1204_6373.laurentSuperProj`,
  `Papers.arxiv_1204_6373.laurentStar1`,
  `Papers.arxiv_1204_6373.isLeftNovikovBilin_laurentStar1`,
  `Papers.arxiv_1204_6373.not_isUnit_laurent_T_one_add_C`,
  `Papers.arxiv_1204_6373.not_exists_laurentSuper_multiplicative_shift`,
  `Papers.arxiv_1204_6373.polyStar2`,
  `Papers.arxiv_1204_6373.ratFuncShift`, `Papers.arxiv_1204_6373.ratSuperShift`,
  `Papers.arxiv_1204_6373.ratStar2`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_ratStar2`,
  `Papers.arxiv_1204_6373.ratStar2_ratSuperGen`: complex Laurent,
  polynomial, and rational-function superalgebra operator models and `ℂ[t, t⁻¹]` non-unit analysis.

## Source correspondence

From `main.tex`:
- Definition 2.1 and associator / sub-adjacent Lie discussion
  (`main.tex:206-238`): `NovikovPoisson.IsLeftNovikovBilin`,
  `Papers.arxiv_1204_6373.mulAssociator_symm_iff`,
  `Papers.arxiv_1204_6373.isLeftNovikovBilin_iff_mul_right_comm_and_mulAssociator_symm`,
  `Papers.arxiv_1204_6373.isHomLie_commBilin_id_of_isLeftSymmetric`,
  `Papers.arxiv_1204_6373.subAdjacentLieRingOfLeftSymmetric`,
  `Papers.arxiv_1204_6373.subAdjacentLieAlgebraOfLeftSymmetric`,
  `Papers.arxiv_1204_6373.isHomLie_commBilin_id_of_leftNovikov`,
  `Papers.arxiv_1204_6373.subAdjacentLieRingOfNovikov`,
  `Papers.arxiv_1204_6373.subAdjacentLieAlgebraOfNovikov`.
- Definition 2.2 (`\label{NP-1}`, `main.tex:243-262`):
  `NovikovPoisson.IsNovikovPoissonBilin`, `NovikovPoisson.IsNovikovPoissonEnd`.
- Definition 2.3 and untwisted Lie recovery (`main.tex:271-286`): `HomAlgebra.IsHomLie`,
  `HomAlgebra.isHomLie_lieBilin_id`, `Papers.arxiv_1204_6373.lieRingOfHomLieIdCharZero`,
  `Papers.arxiv_1204_6373.lieAlgebraOfHomLieIdCharZero`,
  `Papers.arxiv_1204_6373.lieBilin_lieAlgebraOfHomLieIdCharZero`.
- Definition 2.4 and Proposition 2.5 (`main.tex:293-313`): `HomAlgebra.IsHomAssoc`,
  `HomAlgebra.IsCommHomAssoc`, `Papers.arxiv_1204_6373.isHomLie_commBilin_of_isHomAssoc`.
- Definition 2.6 and Proposition 2.7 (`\label{prop11}`,
  `main.tex:318-342`): `HomAlgebra.IsMultiplicativeHomNovikov`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_iff_axioms`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_id_iff_novikov`,
  `Papers.arxiv_1204_6373.yauTwist_isMultiplicativeHomNovikov_of_novikov`.
- Proposition 3.1 (`\label{J1}`, `main.tex:380-388`):
  `Papers.arxiv_1204_6373.commBilin_cyclic_identities_of_isHomNovikov`,
  `Papers.arxiv_1204_6373.commBilin_cyclic_identities_of_isMultiplicativeHomNovikov`.
- Corollary 3.2 (`\label{c1}`, `main.tex:415-422`):
  `Papers.arxiv_1204_6373.subAdjacentHomLie_of_isHomNovikov`,
  `Papers.arxiv_1204_6373.subAdjacentHomLie_of_isMultiplicativeHomNovikov`.
- Definition 3.3 (`main.tex:433-440`) and Proposition 3.4 (`\label{prop22}`,
  `main.tex:446-449`): `IsRegularHomNovikov`,
  `HomAlgebra.IsInvolutiveHomNovikov`,
  `Papers.arxiv_1204_6373.IsRegularHomNovikov.isLeftNovikovBilin_twistBilin_symm`,
  `Papers.arxiv_1204_6373.isRegularHomNovikov_of_involutive`,
  `Papers.arxiv_1204_6373.isLeftNovikovBilin_twistBilin_of_involutive`.
- Proposition 3.5 (`main.tex:477-484`):
  `Papers.arxiv_1204_6373.IsRegularHomNovikov.isHomLie_twistBilin_commBilin_symm`,
  `Papers.arxiv_1204_6373.untwistedLieRingOfRegular`,
  `Papers.arxiv_1204_6373.untwistedLieAlgebraOfRegular`,
  `Papers.arxiv_1204_6373.lieBilin_untwistedLieAlgebraOfRegular`,
  `Papers.arxiv_1204_6373.isHomLie_twistBilin_commBilin_of_involutive`,
  `Papers.arxiv_1204_6373.untwistedLieRingOfInvolutive`,
  `Papers.arxiv_1204_6373.untwistedLieAlgebraOfInvolutive`,
  `Papers.arxiv_1204_6373.lieBilin_untwistedLieAlgebraOfInvolutive`.
- Differential background (`\label{Gd1}`, `main.tex:510-522`), Theorem 3.6 (`\label{Gd-alpha1}`,
  `main.tex:527-583`), and
  Corollary 3.7 (`\label{c2}`, `main.tex:587-591`):
  `HomAlgebra.isHomNovikov_rightOpMul_of_derivation`,
  `HomAlgebra.isMultiplicativeHomNovikov_rightOpMul_of_derivation`,
  `Papers.arxiv_1204_6373.isHomNovikov_rightOpMul_of_commHomAssoc`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_rightOpMul_of_commHomAssoc`,
  `Papers.arxiv_1204_6373.rightOpMul_complex_two_smul_counterexample`,
  `Papers.arxiv_1204_6373.isLeftNovikovBilin_rightOpMul_of_commAssoc`.
- Example 3.8 (`\label{d}`, `main.tex:593-656`): `Papers.arxiv_1204_6373.laurentSuperGen`,
  `Papers.arxiv_1204_6373.laurentSuperProj`, `Papers.arxiv_1204_6373.laurentStar1`,
  `Papers.arxiv_1204_6373.isLeftNovikovBilin_laurentStar1`,
  `Papers.arxiv_1204_6373.laurentStar1_laurentSuperGen`,
  `Papers.arxiv_1204_6373.exists_laurentStar1_ne_comm`,
  `Papers.arxiv_1204_6373.not_isUnit_laurent_T_one_add_C`,
  `Papers.arxiv_1204_6373.not_exists_laurentSuper_multiplicative_shift`,
  `Papers.arxiv_1204_6373.polySuperGen`, `Papers.arxiv_1204_6373.polyBullet`,
  `Papers.arxiv_1204_6373.polyStar2`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_polyStar2`,
  `Papers.arxiv_1204_6373.polyStar2_polySuperGen`,
  `Papers.arxiv_1204_6373.ratFuncShift`, `Papers.arxiv_1204_6373.ratSuperGen`,
  `Papers.arxiv_1204_6373.ratSuperProj`, `Papers.arxiv_1204_6373.ratSuperShift`,
  `Papers.arxiv_1204_6373.ratBullet`, `Papers.arxiv_1204_6373.ratStar2`,
  `Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_ratStar2`,
  `Papers.arxiv_1204_6373.ratStar2_ratSuperGen`.

## Formalization Notes

1. **Multiplicativity in Theorem 3.6**: Definition 2.6 defines a Hom-Novikov
   algebra `(A, μ, α)` with `α` required to be an algebra homomorphism, whereas Definition 2.4
   defines a Hom-associative algebra `(A, μ, α)` with `α` assumed only linear. Under the exact
   hypotheses stated in Theorem 3.6 (`(A, μ, α)` commutative Hom-associative,
   `∂(x ∂(y)) = ∂(x) ∂(y)`, and `∂ ∘ α = α ∘ ∂`), the operation `x ⋆ y = x ∂(y)` satisfies both
   Hom-Novikov identities `(xy)α(z) = (xz)α(y)` and
   `(xy)α(z) - α(x)(yz) = (yx)α(z) - α(y)(xz)`
   (`Papers.arxiv_1204_6373.isHomNovikov_rightOpMul_of_commHomAssoc`),
   which are the two identities checked in lines 536-575. However, `α` need not be multiplicative
   for `⋆` unless `α` is also multiplicative for `μ`: on `A = ℂ` with usual multiplication,
   `α = 2 • id`, and `∂ = id`, all hypotheses of Theorem 3.6 hold while `α(1 ⋆ 1) = 2 ≠ 4 =
   α(1) ⋆ α(1)` (`Papers.arxiv_1204_6373.rightOpMul_complex_two_smul_counterexample`). Adding
   `HomAlgebra.IsMultiplicative μ α` yields the full multiplicative Hom-Novikov conclusion
   (`Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_rightOpMul_of_commHomAssoc`).
2. **Negative exponents for `c ≠ 0` in Example 3.8 (`main.tex:620-656`)**: The first part of
   Example 3.8 (`main.tex:593-618`) holds verbatim on the complex Laurent superalgebra
   `DualNumber (LaurentPolynomial ℂ)` (`ℂ[t, t⁻¹] ⊕ θ ℂ[t, t⁻¹]`) for all `n₁, n₂, m₁, m₂ ∈ ℤ`.
   In the second part (`main.tex:620-623`), setting `α(t^n + θ t^m) = (t + c)^n` for `n < 0` and
   `c ≠ 0` leaves `ℂ[t, t⁻¹]` because `t + c` is not invertible in `ℂ[t, t⁻¹]` whenever `c ≠ 0`
   (`Papers.arxiv_1204_6373.not_isUnit_laurent_T_one_add_C`,
   `Papers.arxiv_1204_6373.not_exists_laurentSuper_multiplicative_shift`). Both natural complex
   carriers on which
   the shift endomorphism and `⋆₂` are globally well-defined for every `c ∈ ℂ` are formalized:
   `DualNumber (Polynomial ℂ)` for `n₁, n₂, m₁, m₂ ∈ ℕ`
   (`Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_polyStar2`) and `DualNumber (RatFunc ℂ)`
   (`ℂ(t) ⊕ θ ℂ(t)`)
   for all `n₁, n₂, m₁, m₂ ∈ ℤ` (`Papers.arxiv_1204_6373.isMultiplicativeHomNovikov_ratStar2`,
   `Papers.arxiv_1204_6373.ratStar2_ratSuperGen`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6373

/-! ### 1. Section 2 Preliminaries: Novikov, Hom-Lie, Hom-Associative, and Hom-Novikov Algebras -/

section Preliminaries
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Symmetry of the associator `a(x, y, z) = (xy)z - x(yz)` in its first two arguments is
equivalent to the left-symmetric identity `(xy)z - x(yz) = (yx)z - y(xz)`. -/
theorem mulAssociator_symm_iff (μ : A →ₗ[R] A →ₗ[R] A) :
    (∀ x y z : A, μ (μ x y) z - μ x (μ y z) = μ (μ y x) z - μ y (μ x z)) ↔
      ∀ x y z : A, LinearMap.mulAssociator μ x y z = LinearMap.mulAssociator μ y x z := by
  simp only [LinearMap.mulAssociator_apply]

/-- An `R`-bilinear product `μ` is left Novikov if and only if it is right-commutative
(`(xy)z = (xz)y`) and its associator `LinearMap.mulAssociator μ` is symmetric in the first two
variables. -/
theorem isLeftNovikovBilin_iff_mul_right_comm_and_mulAssociator_symm (μ : A →ₗ[R] A →ₗ[R] A) :
    NovikovPoisson.IsLeftNovikovBilin μ ↔
      (∀ x y z : A, μ (μ x y) z = μ (μ x z) y) ∧
        (∀ x y z : A, LinearMap.mulAssociator μ x y z = LinearMap.mulAssociator μ y x z) := by
  rw [NovikovPoisson.isLeftNovikovBilin_iff, mulAssociator_symm_iff]

/-- For any left-symmetric `R`-bilinear multiplication `μ`, the commutator bracket
`HomAlgebra.commBilin μ` (`[x, y] = xy - yx`) forms an untwisted Hom-Lie algebra at
`LinearMap.id`. -/
theorem isHomLie_commBilin_id_of_isLeftSymmetric {μ : A →ₗ[R] A →ₗ[R] A}
    (h : LinearMap.IsLeftSymmetric μ) :
    HomAlgebra.IsHomLie (HomAlgebra.commBilin μ) LinearMap.id := by
  have hassoc := (LinearMap.isLeftSymmetric_iff μ).mp h
  refine HomAlgebra.isHomLie_iff.mpr ⟨HomAlgebra.isSkewBilin_commBilin μ, ?_⟩
  refine HomAlgebra.homJacobi_iff.mpr fun x y z ↦ ?_
  have h1 := sub_eq_zero.mpr (hassoc x y z)
  have h2 := sub_eq_zero.mpr (hassoc y z x)
  have h3 := sub_eq_zero.mpr (hassoc z x y)
  calc
    HomAlgebra.commBilin μ (HomAlgebra.commBilin μ x y) (LinearMap.id z) +
        HomAlgebra.commBilin μ (HomAlgebra.commBilin μ z x) (LinearMap.id y) +
        HomAlgebra.commBilin μ (HomAlgebra.commBilin μ y z) (LinearMap.id x)
        = ((μ (μ x y) z - μ x (μ y z)) - (μ (μ y x) z - μ y (μ x z))) +
          ((μ (μ y z) x - μ y (μ z x)) - (μ (μ z y) x - μ z (μ y x))) +
          ((μ (μ z x) y - μ z (μ x y)) - (μ (μ x z) y - μ x (μ z y))) := by
          simp only [HomAlgebra.commBilin_apply, LinearMap.id_apply, map_sub, LinearMap.sub_apply]
          abel
    _ = 0 := by rw [h1, h2, h3, add_zero, add_zero]

/-- Sub-adjacent `LieRing A` structure attached to a left-symmetric `R`-bilinear multiplication
`μ` via `[x, y] = μ x y - μ y x`. -/
@[instance_reducible]
def subAdjacentLieRingOfLeftSymmetric {μ : A →ₗ[R] A →ₗ[R] A}
    (h : LinearMap.IsLeftSymmetric μ) : LieRing A :=
  HomAlgebra.lieRingOfIsHomLieId (isHomLie_commBilin_id_of_isLeftSymmetric h)
    (HomAlgebra.commBilin_self_eq_zero μ)

/-- Sub-adjacent `LieAlgebra R A` structure attached to a left-symmetric `R`-bilinear
multiplication `μ`. -/
@[instance_reducible]
def subAdjacentLieAlgebraOfLeftSymmetric {μ : A →ₗ[R] A →ₗ[R] A}
    (h : LinearMap.IsLeftSymmetric μ) :
    @LieAlgebra R A _ (subAdjacentLieRingOfLeftSymmetric h) :=
  HomAlgebra.lieAlgebraOfIsHomLieId (isHomLie_commBilin_id_of_isLeftSymmetric h)
    (HomAlgebra.commBilin_self_eq_zero μ)

/-- For any left Novikov `R`-bilinear multiplication `μ`, the commutator bracket
`HomAlgebra.commBilin μ` forms an untwisted Hom-Lie algebra at `LinearMap.id`. -/
theorem isHomLie_commBilin_id_of_leftNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    (h : NovikovPoisson.IsLeftNovikovBilin μ) :
    HomAlgebra.IsHomLie (HomAlgebra.commBilin μ) LinearMap.id :=
  isHomLie_commBilin_id_of_isLeftSymmetric h.isLeftSymmetric

/-- Sub-adjacent `LieRing A` structure `Lie(A)` of a left Novikov `R`-bilinear multiplication `μ`
with commutator bracket `[x, y] = μ x y - μ y x`. -/
@[instance_reducible]
def subAdjacentLieRingOfNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    (h : NovikovPoisson.IsLeftNovikovBilin μ) : LieRing A :=
  subAdjacentLieRingOfLeftSymmetric h.isLeftSymmetric

/-- Sub-adjacent `LieAlgebra R A` structure `Lie(A)` of a left Novikov `R`-bilinear multiplication
`μ`. -/
@[instance_reducible]
def subAdjacentLieAlgebraOfNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    (h : NovikovPoisson.IsLeftNovikovBilin μ) :
    @LieAlgebra R A _ (subAdjacentLieRingOfNovikov h) :=
  subAdjacentLieAlgebraOfLeftSymmetric h.isLeftSymmetric

/-- On any Hom-associative `R`-algebra `(V, μ, α)`, the commutator bracket
`[x, y] = μ x y - μ y x` defines a Hom-Lie `R`-algebra `(V, commBilin μ, α)`. -/
theorem isHomLie_commBilin_of_isHomAssoc {V : Type*} [AddCommGroup V] [Module R V]
    {μ : V →ₗ[R] V →ₗ[R] V} {α : Module.End R V} (h : HomAlgebra.IsHomAssoc μ α) :
    HomAlgebra.IsHomLie (HomAlgebra.commBilin μ) α :=
  h.isHomLie_commBilin

/-- Explicit unpacked characterization of a multiplicative Hom-Novikov `R`-algebra `(A, μ, α)` in
terms of multiplicativity of `α`, twisted right-commutativity `(xy)α(z) = (xz)α(y)`, and twisted
left-symmetry `(xy)α(z) - α(x)(yz) = (yx)α(z) - α(y)(xz)`. -/
theorem isMultiplicativeHomNovikov_iff_axioms {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} :
    HomAlgebra.IsMultiplicativeHomNovikov μ α ↔
      (∀ x y : A, α (μ x y) = μ (α x) (α y)) ∧
        (∀ x y z : A, μ (μ x y) (α z) = μ (μ x z) (α y)) ∧
        (∀ x y z : A, μ (μ x y) (α z) - μ (α x) (μ y z) =
          μ (μ y x) (α z) - μ (α y) (μ x z)) := by
  rw [HomAlgebra.isMultiplicativeHomNovikov_iff, HomAlgebra.isHomNovikov_iff,
    HomAlgebra.isMultiplicative_iff, and_comm]

/-- Setting `α = LinearMap.id` in a multiplicative Hom-Novikov `R`-algebra recovers ordinary left
Novikov `R`-algebras. -/
theorem isMultiplicativeHomNovikov_id_iff_novikov (μ : A →ₗ[R] A →ₗ[R] A) :
    HomAlgebra.IsMultiplicativeHomNovikov μ LinearMap.id ↔ NovikovPoisson.IsLeftNovikovBilin μ :=
  HomAlgebra.isMultiplicativeHomNovikov_id_iff μ

/-- **Yau twisting of Novikov algebras**: if `(A, μ)` is a left Novikov `R`-algebra and
`α : Module.End R A` is a multiplicative endomorphism of `μ`, then `(A, twistBilin μ α, α)` is a
multiplicative Hom-Novikov `R`-algebra. -/
theorem yauTwist_isMultiplicativeHomNovikov_of_novikov {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (hμ : NovikovPoisson.IsLeftNovikovBilin μ)
    (hα : HomAlgebra.IsMultiplicative μ α) :
    HomAlgebra.IsMultiplicativeHomNovikov (HomAlgebra.twistBilin μ α) α :=
  HomAlgebra.IsMultiplicative.isMultiplicativeHomNovikov_twistBilin_of_leftNovikov hμ hα

end Preliminaries

section HomLieCharZero
variable {F L : Type*} [Field F] [CharZero F] [AddCommGroup L] [Module F L]

/-- Over a field `F` of characteristic zero, every Hom-Lie algebra `(L, bracket, LinearMap.id)`
with identity twisting map endows `L` with a `LieRing` structure (since `2 ≠ 0` forces
`bracket x x = 0` from skew-symmetry). -/
@[instance_reducible]
def lieRingOfHomLieIdCharZero {bracket : L →ₗ[F] L →ₗ[F] L}
    (h : HomAlgebra.IsHomLie bracket LinearMap.id) : LieRing L :=
  HomAlgebra.lieRingOfIsHomLieIdOfInvertibleTwo (invertibleOfNonzero two_ne_zero) h

/-- Over a field `F` of characteristic zero, every Hom-Lie algebra `(L, bracket, LinearMap.id)`
with identity twisting map endows `L` with a `LieAlgebra F L` structure. -/
@[instance_reducible]
def lieAlgebraOfHomLieIdCharZero {bracket : L →ₗ[F] L →ₗ[F] L}
    (h : HomAlgebra.IsHomLie bracket LinearMap.id) :
    @LieAlgebra F L _ (lieRingOfHomLieIdCharZero h) :=
  HomAlgebra.lieAlgebraOfIsHomLieIdOfInvertibleTwo (invertibleOfNonzero two_ne_zero) h

/-- Bundling the `LieAlgebra F L` recovered at `LinearMap.id` over `[Field F] [CharZero F]` via
`HomAlgebra.lieBilin` reproduces the original bilinear bracket. -/
theorem lieBilin_lieAlgebraOfHomLieIdCharZero {bracket : L →ₗ[F] L →ₗ[F] L}
    (h : HomAlgebra.IsHomLie bracket LinearMap.id) :
    @HomAlgebra.lieBilin F L _ (lieRingOfHomLieIdCharZero h) (lieAlgebraOfHomLieIdCharZero h) =
      bracket :=
  rfl

end HomLieCharZero

/-! ### 2. Section 3: Hom-Novikov Algebras, Sub-Adjacent Hom-Lie Algebras, and Untwisting -/

section HomNovikovTheory
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- In any Hom-Novikov `R`-algebra `(A, μ, α)`, the commutator `[x, y] = μ x y - μ y x` satisfies
both cyclic annihilation identities `[x, y]α(z) + [y, z]α(x) + [z, x]α(y) = 0` and
`α(x)[y, z] + α(y)[z, x] + α(z)[x, y] = 0`. -/
theorem commBilin_cyclic_identities_of_isHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : HomAlgebra.IsHomNovikov μ α) :
    (∀ x y z : A,
      μ (HomAlgebra.commBilin μ x y) (α z) + μ (HomAlgebra.commBilin μ y z) (α x) +
        μ (HomAlgebra.commBilin μ z x) (α y) = 0) ∧
      (∀ x y z : A,
        μ (α x) (HomAlgebra.commBilin μ y z) + μ (α y) (HomAlgebra.commBilin μ z x) +
          μ (α z) (HomAlgebra.commBilin μ x y) = 0) :=
  ⟨h.commBilin_mul_twist_cyclic, h.twist_mul_commBilin_cyclic⟩

/-- In any multiplicative Hom-Novikov `R`-algebra `(A, μ, α)`, the commutator
`[x, y] = μ x y - μ y x` satisfies both cyclic annihilation identities
`[x, y]α(z) + [y, z]α(x) + [z, x]α(y) = 0` and `α(x)[y, z] + α(y)[z, x] + α(z)[x, y] = 0`. -/
theorem commBilin_cyclic_identities_of_isMultiplicativeHomNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : HomAlgebra.IsMultiplicativeHomNovikov μ α) :
    (∀ x y z : A,
      μ (HomAlgebra.commBilin μ x y) (α z) + μ (HomAlgebra.commBilin μ y z) (α x) +
        μ (HomAlgebra.commBilin μ z x) (α y) = 0) ∧
      (∀ x y z : A,
        μ (α x) (HomAlgebra.commBilin μ y z) + μ (α y) (HomAlgebra.commBilin μ z x) +
          μ (α z) (HomAlgebra.commBilin μ x y) = 0) :=
  commBilin_cyclic_identities_of_isHomNovikov h.isHomNovikov

/-- For any Hom-Novikov `R`-algebra `(A, μ, α)`, the commutator bracket `HomAlgebra.commBilin μ`
defines the sub-adjacent Hom-Lie `R`-algebra `(A, commBilin μ, α)` with the same twisting map
`α`. -/
theorem subAdjacentHomLie_of_isHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : HomAlgebra.IsHomNovikov μ α) :
    HomAlgebra.IsHomLie (HomAlgebra.commBilin μ) α :=
  h.isHomLie_commBilin

/-- For any multiplicative Hom-Novikov `R`-algebra `(A, μ, α)`, the commutator bracket
`HomAlgebra.commBilin μ` defines a multiplicative Hom-Lie `R`-algebra `(A, commBilin μ, α)` with
the same twisting map `α`. -/
theorem subAdjacentHomLie_of_isMultiplicativeHomNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} (h : HomAlgebra.IsMultiplicativeHomNovikov μ α) :
    HomAlgebra.IsHomLie (HomAlgebra.commBilin μ) α ∧
      HomAlgebra.IsMultiplicative (HomAlgebra.commBilin μ) α :=
  ⟨h.isHomNovikov.isHomLie_commBilin, h.commBilin⟩

/-- A *regular Hom-Novikov `R`-algebra* `(A, μ, α)` consists of an `R`-bilinear multiplication `μ`
and an `R`-linear equivalence `α : A ≃ₗ[R] A` such that `(A, μ, α.toLinearMap)` is a multiplicative
Hom-Novikov `R`-algebra (i.e. `α` is an algebra automorphism satisfying the Hom-Novikov
identities). -/
def IsRegularHomNovikov (μ : A →ₗ[R] A →ₗ[R] A) (α : A ≃ₗ[R] A) : Prop :=
  HomAlgebra.IsMultiplicativeHomNovikov μ α.toLinearMap
/-- Definitional unfolding of `Papers.arxiv_1204_6373.IsRegularHomNovikov`. -/
theorem isRegularHomNovikov_def (μ : A →ₗ[R] A →ₗ[R] A) (α : A ≃ₗ[R] A) :
    IsRegularHomNovikov μ α = HomAlgebra.IsMultiplicativeHomNovikov μ α.toLinearMap := rfl
@[simp, grind =] theorem isRegularHomNovikov_iff {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A} :
    IsRegularHomNovikov μ α ↔ HomAlgebra.IsMultiplicativeHomNovikov μ α.toLinearMap := Iff.rfl

/-- Underlying multiplicative Hom-Novikov structure of a regular Hom-Novikov algebra. -/
theorem IsRegularHomNovikov.isMultiplicativeHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsRegularHomNovikov μ α) : HomAlgebra.IsMultiplicativeHomNovikov μ α.toLinearMap := h

/-- Underlying `HomAlgebra.IsHomNovikov` structure of a regular Hom-Novikov algebra. -/
theorem IsRegularHomNovikov.isHomNovikov {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsRegularHomNovikov μ α) : HomAlgebra.IsHomNovikov μ α.toLinearMap :=
  h.isMultiplicativeHomNovikov.isHomNovikov

/-- Underlying multiplicativity of the automorphism `α` in a regular Hom-Novikov algebra. -/
theorem IsRegularHomNovikov.isMultiplicative {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsRegularHomNovikov μ α) : HomAlgebra.IsMultiplicative μ α.toLinearMap :=
  h.isMultiplicativeHomNovikov.isMultiplicative

/-- Untwisting a regular Hom-Novikov `R`-algebra `(A, μ, α)` along `α.symm` produces a left Novikov
`R`-algebra `(A, twistBilin μ α.symm.toLinearMap)`. -/
theorem IsRegularHomNovikov.isLeftNovikovBilin_twistBilin_symm {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} (h : IsRegularHomNovikov μ α) :
    NovikovPoisson.IsLeftNovikovBilin (HomAlgebra.twistBilin μ α.symm.toLinearMap) :=
  h.isMultiplicativeHomNovikov.isLeftNovikovBilin_twistBilin_symm

/-- Every involutive Hom-Novikov `R`-algebra `(A, μ, α)` (`α ∘ α = id`) is a regular Hom-Novikov
`R`-algebra via its canonical self-inverse linear equivalence `h.toLinearEquiv`. -/
theorem isRegularHomNovikov_of_involutive {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : HomAlgebra.IsInvolutiveHomNovikov μ α) : IsRegularHomNovikov μ h.toLinearEquiv := by
  rw [isRegularHomNovikov_iff, h.toLinearEquiv_toLinearMap]
  exact h.isMultiplicativeHomNovikov

/-- If `(A, μ, α)` is an involutive Hom-Novikov `R`-algebra, then `(A, twistBilin μ α)`
(`x ⋆ y = α(xy)`) is a left Novikov `R`-algebra. -/
theorem isLeftNovikovBilin_twistBilin_of_involutive {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : HomAlgebra.IsInvolutiveHomNovikov μ α) :
    NovikovPoisson.IsLeftNovikovBilin (HomAlgebra.twistBilin μ α) :=
  h.isLeftNovikovBilin_twistBilin

/-- For a regular Hom-Novikov `R`-algebra `(A, μ, α)`, the inverse-twisted commutator bracket
`[x, y]_{α⁻¹} = α⁻¹(μ x y - μ y x)` satisfies `HomAlgebra.IsHomLie` at `LinearMap.id`. -/
theorem IsRegularHomNovikov.isHomLie_twistBilin_commBilin_symm {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} (h : IsRegularHomNovikov μ α) :
    HomAlgebra.IsHomLie (HomAlgebra.twistBilin (HomAlgebra.commBilin μ) α.symm.toLinearMap)
      LinearMap.id :=
  h.isMultiplicativeHomNovikov.isHomLie_twistBilin_commBilin_symm

/-- `LieRing A` structure defined by `[x, y]_{α⁻¹} = α⁻¹(μ x y - μ y x)` on a regular Hom-Novikov
`R`-algebra `(A, μ, α)`. -/
@[instance_reducible]
def untwistedLieRingOfRegular {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsRegularHomNovikov μ α) : LieRing A :=
  HomAlgebra.lieRingOfRegularHomNovikov h.isMultiplicativeHomNovikov

/-- `LieAlgebra R A` structure defined by `[x, y]_{α⁻¹} = α⁻¹(μ x y - μ y x)` on a regular
Hom-Novikov `R`-algebra `(A, μ, α)`. -/
@[instance_reducible]
def untwistedLieAlgebraOfRegular {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsRegularHomNovikov μ α) : @LieAlgebra R A _ (untwistedLieRingOfRegular h) :=
  HomAlgebra.lieAlgebraOfRegularHomNovikov h.isMultiplicativeHomNovikov

/-- Bundling `untwistedLieAlgebraOfRegular h` via `HomAlgebra.lieBilin` recovers the inverse-twisted
commutator `HomAlgebra.twistBilin (HomAlgebra.commBilin μ) α.symm.toLinearMap`. -/
theorem lieBilin_untwistedLieAlgebraOfRegular {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    (h : IsRegularHomNovikov μ α) :
    @HomAlgebra.lieBilin R A _ (untwistedLieRingOfRegular h) (untwistedLieAlgebraOfRegular h) =
      HomAlgebra.twistBilin (HomAlgebra.commBilin μ) α.symm.toLinearMap := rfl

/-- For an involutive Hom-Novikov `R`-algebra `(A, μ, α)`, the `α`-twisted commutator bracket
`[x, y]_α = α(μ x y - μ y x)` satisfies `HomAlgebra.IsHomLie` at `LinearMap.id`. -/
theorem isHomLie_twistBilin_commBilin_of_involutive {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : HomAlgebra.IsInvolutiveHomNovikov μ α) :
    HomAlgebra.IsHomLie (HomAlgebra.twistBilin (HomAlgebra.commBilin μ) α) LinearMap.id :=
  h.isHomLie_twistBilin_commBilin

/-- `LieRing A` structure defined by `[x, y]_α = α(μ x y - μ y x)` on an involutive Hom-Novikov
`R`-algebra `(A, μ, α)`. -/
@[instance_reducible]
def untwistedLieRingOfInvolutive {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : HomAlgebra.IsInvolutiveHomNovikov μ α) : LieRing A :=
  HomAlgebra.lieRingOfInvolutiveHomNovikov h

/-- `LieAlgebra R A` structure defined by `[x, y]_α = α(μ x y - μ y x)` on an involutive
Hom-Novikov `R`-algebra `(A, μ, α)`. -/
@[instance_reducible]
def untwistedLieAlgebraOfInvolutive {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : HomAlgebra.IsInvolutiveHomNovikov μ α) :
    @LieAlgebra R A _ (untwistedLieRingOfInvolutive h) :=
  HomAlgebra.lieAlgebraOfInvolutiveHomNovikov h

/-- Bundling `untwistedLieAlgebraOfInvolutive h` via `HomAlgebra.lieBilin` recovers the `α`-twisted
commutator `HomAlgebra.twistBilin (HomAlgebra.commBilin μ) α`. -/
theorem lieBilin_untwistedLieAlgebraOfInvolutive {μ : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (h : HomAlgebra.IsInvolutiveHomNovikov μ α) :
    @HomAlgebra.lieBilin R A _ (untwistedLieRingOfInvolutive h)
      (untwistedLieAlgebraOfInvolutive h) =
      HomAlgebra.twistBilin (HomAlgebra.commBilin μ) α := rfl

end HomNovikovTheory

/-! ### 3. Right-Operator Constructions and Complex Multiplicativity Counterexample -/

section OperatorConstruction
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- If `(A, μ, α)` is a commutative Hom-associative `R`-algebra and `d : Module.End R A` satisfies
`d (μ x (d y)) = μ (d x) (d y)` and commutes with `α`, then the right-operator product
`NovikovPoisson.rightOpMul μ d` (`x ⋆ y = μ x (d y)`) satisfies the Hom-Novikov identities with
twisting map `α`. -/
theorem isHomNovikov_rightOpMul_of_commHomAssoc {μ : A →ₗ[R] A →ₗ[R] A} {α d : Module.End R A}
    (hCA : HomAlgebra.IsCommHomAssoc μ α)
    (hd : ∀ x y : A, d (μ x (d y)) = μ (d x) (d y))
    (hcomm : Commute d α) :
    HomAlgebra.IsHomNovikov (NovikovPoisson.rightOpMul μ d) α :=
  HomAlgebra.isHomNovikov_rightOpMul_of_averaging hCA hcomm hd

/-- Multiplicative right-operator Hom-Novikov construction: if `(A, μ, α)` is a commutative
Hom-associative `R`-algebra, `α` is multiplicative for `μ`, and `d : Module.End R A` satisfies
`d (μ x (d y)) = μ (d x) (d y)` and commutes with `α`, then `(NovikovPoisson.rightOpMul μ d, α)` is
a multiplicative Hom-Novikov `R`-algebra. -/
theorem isMultiplicativeHomNovikov_rightOpMul_of_commHomAssoc {μ : A →ₗ[R] A →ₗ[R] A}
    {α d : Module.End R A} (hCA : HomAlgebra.IsCommHomAssoc μ α)
    (hmult : HomAlgebra.IsMultiplicative μ α)
    (hd : ∀ x y : A, d (μ x (d y)) = μ (d x) (d y))
    (hcomm : Commute d α) :
    HomAlgebra.IsMultiplicativeHomNovikov (NovikovPoisson.rightOpMul μ d) α :=
  HomAlgebra.isMultiplicativeHomNovikov_rightOpMul_of_averaging hCA hmult hcomm hd

/-- If `(A, μ)` is a commutative associative `R`-algebra and `d : Module.End R A` satisfies
`d (μ x (d y)) = μ (d x) (d y)`, then `(A, NovikovPoisson.rightOpMul μ d)` (`x ⋆ y = μ x (d y)`) is
a left Novikov `R`-algebra. -/
theorem isLeftNovikovBilin_rightOpMul_of_commAssoc {μ : A →ₗ[R] A →ₗ[R] A} {d : Module.End R A}
    (hCA : NovikovPoisson.IsCommAssocBilin μ)
    (hd : ∀ x y : A, d (μ x (d y)) = μ (d x) (d y)) :
    NovikovPoisson.IsLeftNovikovBilin (NovikovPoisson.rightOpMul μ d) :=
  NovikovPoisson.isLeftNovikovBilin_rightOpMul_of_averaging hCA hd

end OperatorConstruction

section ComplexCounterexample

/-- On the characteristic-zero complex vector space `A = ℂ` with `μ = LinearMap.mul ℂ ℂ`,
`α = (2 : ℂ) • LinearMap.id`, and `d = LinearMap.id`, `(ℂ, μ, α)` is commutative Hom-associative,
`d (μ x (d y)) = μ (d x) (d y)` holds, `Commute d α` holds, and `(rightOpMul μ d, α)` satisfies
`HomAlgebra.IsHomNovikov`, yet `¬ HomAlgebra.IsMultiplicativeHomNovikov (rightOpMul μ d) α` because
`α` is not multiplicative for `rightOpMul μ d`. -/
theorem rightOpMul_complex_two_smul_counterexample :
    let μ : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ := LinearMap.mul ℂ ℂ
    let α : Module.End ℂ ℂ := (2 : ℂ) • LinearMap.id
    let d : Module.End ℂ ℂ := LinearMap.id
    HomAlgebra.IsCommHomAssoc μ α ∧
      (∀ x y : ℂ, d (μ x (d y)) = μ (d x) (d y)) ∧
      Commute d α ∧
      HomAlgebra.IsHomNovikov (NovikovPoisson.rightOpMul μ d) α ∧
      ¬ HomAlgebra.IsMultiplicativeHomNovikov (NovikovPoisson.rightOpMul μ d) α := by
  obtain ⟨hCA, hcomm, hd, hHN⟩ := HomAlgebra.isHomNovikov_rightOpMul_mul_id_two_smul_id ℂ
  refine ⟨hCA, hd, hcomm, hHN, fun hM ↦ ?_⟩
  exact HomAlgebra.not_isMultiplicative_rightOpMul_mul_id_two_smul_id_of_charZero ℂ
    hM.isMultiplicative

end ComplexCounterexample

/-! ### 4. Complex Laurent Superalgebra `ℂ[t, t⁻¹] ⊕ θ ℂ[t, t⁻¹]` and `ℂ[t, t⁻¹]` Non-Units -/

section LaurentSuperalgebra

/-- Basis-sum element `t^n + θ t^m` in the complex Laurent superalgebra
`DualNumber (LaurentPolynomial ℂ) = ℂ[t, t⁻¹] ⊕ θ ℂ[t, t⁻¹]`, represented as
`TrivSqZeroExt.inl (LaurentPolynomial.T n) + TrivSqZeroExt.inr (LaurentPolynomial.T m)`. -/
noncomputable def laurentSuperGen (n m : ℤ) : DualNumber (LaurentPolynomial ℂ) :=
  TrivSqZeroExt.inl (LaurentPolynomial.T n) + TrivSqZeroExt.inr (LaurentPolynomial.T m)
/-- Definitional unfolding of `Papers.arxiv_1204_6373.laurentSuperGen`. -/
theorem laurentSuperGen_def (n m : ℤ) :
    laurentSuperGen n m =
      TrivSqZeroExt.inl (LaurentPolynomial.T n) + TrivSqZeroExt.inr (LaurentPolynomial.T m) := rfl
@[simp, grind =] theorem fst_laurentSuperGen (n m : ℤ) :
    (laurentSuperGen n m).fst = LaurentPolynomial.T n := by simp [laurentSuperGen_def]
@[simp, grind =] theorem snd_laurentSuperGen (n m : ℤ) :
    (laurentSuperGen n m).snd = LaurentPolynomial.T m := by simp [laurentSuperGen_def]

/-- Expression of `laurentSuperGen n m` in terms of the Grassmann generator
`DualNumber.eps` (`θ^2 = 0`, commuting with `t`): `t^n + θ * t^m`. -/
theorem laurentSuperGen_eq_add_eps_mul (n m : ℤ) :
    laurentSuperGen n m =
      TrivSqZeroExt.inl (LaurentPolynomial.T n) +
        (DualNumber.eps : DualNumber (LaurentPolynomial ℂ)) *
          TrivSqZeroExt.inl (LaurentPolynomial.T m) := by ext <;> simp

/-- Even-part `ℂ`-linear projection `f + θ g ↦ f` on `DualNumber (LaurentPolynomial ℂ)`. -/
noncomputable def laurentSuperProj : Module.End ℂ (DualNumber (LaurentPolynomial ℂ)) where
  toFun x := TrivSqZeroExt.inl x.fst
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
/-- Definitional unfolding of `Papers.arxiv_1204_6373.laurentSuperProj`. -/
theorem laurentSuperProj_def :
    laurentSuperProj =
      { toFun := fun (x : DualNumber (LaurentPolynomial ℂ)) ↦ TrivSqZeroExt.inl x.fst
        map_add' := fun x y ↦ by ext <;> simp
        map_smul' := fun r x ↦ by ext <;> simp } := rfl
@[simp, grind =] theorem laurentSuperProj_apply (x : DualNumber (LaurentPolynomial ℂ)) :
    laurentSuperProj x = TrivSqZeroExt.inl x.fst := rfl
@[grind =] theorem fst_laurentSuperProj (x : DualNumber (LaurentPolynomial ℂ)) :
    (laurentSuperProj x).fst = x.fst := rfl
@[grind =] theorem snd_laurentSuperProj (x : DualNumber (LaurentPolynomial ℂ)) :
    (laurentSuperProj x).snd = 0 := rfl

/-- Evaluation of `laurentSuperProj` on `laurentSuperGen n m`:
`∂(t^n + θ t^m) = t^n` for all `m, n ∈ ℤ`. -/
@[grind =] theorem laurentSuperProj_laurentSuperGen (n m : ℤ) :
    laurentSuperProj (laurentSuperGen n m) = TrivSqZeroExt.inl (LaurentPolynomial.T n) := by
  ext <;> simp

/-- `laurentSuperProj` satisfies the averaging identity
`∂(x * ∂(y)) = ∂(x) * ∂(y)` on `DualNumber (LaurentPolynomial ℂ)`. -/
theorem laurentSuperProj_mul_laurentSuperProj (x y : DualNumber (LaurentPolynomial ℂ)) :
    laurentSuperProj (x * laurentSuperProj y) = laurentSuperProj x * laurentSuperProj y := by
  ext <;> simp

/-- `laurentSuperProj` is not a derivation of usual multiplication on
`DualNumber (LaurentPolynomial ℂ)`. -/
theorem not_isBilinDerivation_laurentSuperProj :
    ¬ HomAlgebra.IsBilinDerivation
      (LinearMap.mul ℂ (DualNumber (LaurentPolynomial ℂ))) laurentSuperProj := by
  intro hd
  have h11 := congr($(HomAlgebra.isBilinDerivation_iff.mp hd 1 1).fst)
  simp only [LinearMap.mul_apply', laurentSuperProj_apply, mul_one, one_mul,
    TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_add] at h11
  have h10 : (1 : LaurentPolynomial ℂ) = 0 := by
    calc
      (1 : LaurentPolynomial ℂ) = (1 + 1) - 1 := by ring
      _ = 1 - 1 := by rw [← h11]
      _ = 0 := sub_self 1
  exact one_ne_zero h10

/-- Untwisted right-operator multiplication `x ⋆₁ y = x * laurentSuperProj y` on the complex
Laurent superalgebra `DualNumber (LaurentPolynomial ℂ)`. -/
noncomputable def laurentStar1 :
    DualNumber (LaurentPolynomial ℂ) →ₗ[ℂ] DualNumber (LaurentPolynomial ℂ) →ₗ[ℂ]
      DualNumber (LaurentPolynomial ℂ) :=
  NovikovPoisson.rightOpMul (LinearMap.mul ℂ (DualNumber (LaurentPolynomial ℂ))) laurentSuperProj
/-- Definitional unfolding of `Papers.arxiv_1204_6373.laurentStar1`. -/
theorem laurentStar1_def :
    laurentStar1 =
      NovikovPoisson.rightOpMul (LinearMap.mul ℂ (DualNumber (LaurentPolynomial ℂ)))
        laurentSuperProj := rfl
@[simp, grind =] theorem laurentStar1_apply (x y : DualNumber (LaurentPolynomial ℂ)) :
    laurentStar1 x y = x * laurentSuperProj y := rfl

/-- `(DualNumber (LaurentPolynomial ℂ), laurentStar1)` is a complex left Novikov algebra. -/
theorem isLeftNovikovBilin_laurentStar1 : NovikovPoisson.IsLeftNovikovBilin laurentStar1 := by
  rw [laurentStar1_def]
  exact isLeftNovikovBilin_rightOpMul_of_commAssoc Algebra.isCommAssocBilin_mul
    laurentSuperProj_mul_laurentSuperProj

/-- Explicit multiplication law on generators of `DualNumber (LaurentPolynomial ℂ)`:
`(t^{n₁} + θ t^{m₁}) ⋆₁ (t^{n₂} + θ t^{m₂}) = t^{n₁ + n₂} + θ t^{m₁ + n₂}` for all
`n₁, m₁, n₂, m₂ ∈ ℤ`. -/
theorem laurentStar1_laurentSuperGen (n₁ m₁ n₂ m₂ : ℤ) :
    laurentStar1 (laurentSuperGen n₁ m₁) (laurentSuperGen n₂ m₂) =
      laurentSuperGen (n₁ + n₂) (m₁ + n₂) := by
  ext
  · simp only [laurentStar1_apply, laurentSuperProj_laurentSuperGen, TrivSqZeroExt.fst_mul,
      fst_laurentSuperGen, TrivSqZeroExt.fst_inl, ← LaurentPolynomial.T_add]
  · simp only [laurentStar1_apply, laurentSuperProj_laurentSuperGen, DualNumber.snd_mul,
      fst_laurentSuperGen, snd_laurentSuperGen, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
      mul_zero, zero_add, ← LaurentPolynomial.T_add]

/-- The Novikov product `laurentStar1` on `DualNumber (LaurentPolynomial ℂ)` is genuinely
non-commutative (`(1 + θ) ⋆₁ (t + θ) ≠ (t + θ) ⋆₁ (1 + θ)`). -/
theorem exists_laurentStar1_ne_comm :
    ∃ x y : DualNumber (LaurentPolynomial ℂ), laurentStar1 x y ≠ laurentStar1 y x := by
  refine ⟨laurentSuperGen 0 0, laurentSuperGen 1 0, fun h ↦ ?_⟩
  rw [laurentStar1_laurentSuperGen, laurentStar1_laurentSuperGen, zero_add, add_zero] at h
  have hsnd := congr(($h).snd.coeff 1)
  simp only [snd_laurentSuperGen, LaurentPolynomial.T_apply, ↓reduceIte] at hsnd
  exact one_ne_zero hsnd

/-- For every nonzero complex constant `c ≠ 0`, `t + c` (`LaurentPolynomial.T 1 + C c`) is not a
unit in `LaurentPolynomial ℂ`, since evaluation at `-c ∈ ℂˣ` is a ring homomorphism sending
`t + c` to `0`. -/
theorem not_isUnit_laurent_T_one_add_C {c : ℂ} (hc : c ≠ 0) :
    ¬ IsUnit (LaurentPolynomial.T 1 + LaurentPolynomial.C c) := by
  intro hu
  let u : ℂˣ := Units.mk0 (-c) (neg_ne_zero.mpr hc)
  have hmap : IsUnit (LaurentPolynomial.eval₂ (RingHom.id ℂ) u
      (LaurentPolynomial.T 1 + LaurentPolynomial.C c)) :=
    (LaurentPolynomial.eval₂ (RingHom.id ℂ) u).isUnit_map hu
  have heval : LaurentPolynomial.eval₂ (RingHom.id ℂ) u
      (LaurentPolynomial.T 1 + LaurentPolynomial.C c) = 0 := by simp [u]
  rw [heval] at hmap
  exact not_isUnit_zero hmap

/-- Exact unit criterion for linear shifts in `LaurentPolynomial ℂ`:
`LaurentPolynomial.T 1 + LaurentPolynomial.C c` is a unit if and only if `c = 0`. -/
theorem isUnit_laurent_T_one_add_C_iff (c : ℂ) :
    IsUnit (LaurentPolynomial.T 1 + LaurentPolynomial.C c) ↔ c = 0 := by
  refine ⟨fun hu ↦ by_contra fun hc ↦ not_isUnit_laurent_T_one_add_C hc hu, fun hc ↦ ?_⟩
  rw [hc, map_zero, add_zero]
  exact LaurentPolynomial.isUnit_T 1

/-- Whenever `c ≠ 0`, there is no multiplicative `ℂ`-linear endomorphism `α` on
`DualNumber (LaurentPolynomial ℂ)` satisfying `α(1 + θ) = 1` and `α(t + θ) = t + c` (the `(0, 0)`
and `(1, 0)` instances of `α(t^n + θ t^m) = (t + c)^n`), because `(t + θ)` divides `1 + θ` in
`DualNumber (LaurentPolynomial ℂ)`. -/
theorem not_exists_laurentSuper_multiplicative_shift {c : ℂ} (hc : c ≠ 0) :
    ¬ ∃ α : Module.End ℂ (DualNumber (LaurentPolynomial ℂ)),
      HomAlgebra.IsMultiplicative (LinearMap.mul ℂ (DualNumber (LaurentPolynomial ℂ))) α ∧
        α (laurentSuperGen 0 0) = 1 ∧
        α (laurentSuperGen 1 0) =
          TrivSqZeroExt.inl (LaurentPolynomial.T 1 + LaurentPolynomial.C c) := by
  rintro ⟨α, hmult, h0, h1⟩
  let y : DualNumber (LaurentPolynomial ℂ) :=
    TrivSqZeroExt.inl (LaurentPolynomial.T (-1)) +
      TrivSqZeroExt.inr (LaurentPolynomial.T (-1) - LaurentPolynomial.T (-2))
  have hmul : laurentSuperGen 1 0 * y = laurentSuperGen 0 0 := by
    ext
    · simp only [TrivSqZeroExt.fst_mul, fst_laurentSuperGen, y, TrivSqZeroExt.fst_add,
        TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero, ← LaurentPolynomial.T_add,
        add_neg_cancel]
    · simp only [DualNumber.snd_mul, fst_laurentSuperGen, snd_laurentSuperGen, y,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add,
        TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, add_zero, zero_add, mul_sub,
        ← LaurentPolynomial.T_add, add_neg_cancel, zero_add]
      have h12 : (1 : ℤ) + -2 = -1 := by norm_num
      rw [h12]
      exact sub_add_cancel _ _
  have hα : α (laurentSuperGen 1 0 * y) = α (laurentSuperGen 1 0) * α y :=
    HomAlgebra.isMultiplicative_iff.mp hmult (laurentSuperGen 1 0) y
  rw [hmul, h0, h1] at hα
  have hfst : (1 : LaurentPolynomial ℂ) =
      (LaurentPolynomial.T 1 + LaurentPolynomial.C c) * (α y).fst :=
    congr(($hα).fst)
  exact not_isUnit_laurent_T_one_add_C hc (isUnit_iff_exists_inv.mpr ⟨(α y).fst, hfst.symm⟩)

end LaurentSuperalgebra

/-! ### 5. Polynomial Superalgebra Model `ℂ[t] ⊕ θ ℂ[t]` for Arbitrary `c ∈ ℂ` -/

section PolynomialSuperalgebra

/-- Monomial generator `t^n + θ t^m` (`n, m ∈ ℕ`) in the complex polynomial superalgebra
`DualNumber (Polynomial ℂ)`. -/
noncomputable def polySuperGen (n m : ℕ) : DualNumber (Polynomial ℂ) :=
  TrivSqZeroExt.inl (Polynomial.X ^ n) + TrivSqZeroExt.inr (Polynomial.X ^ m)
/-- Definitional unfolding of `Papers.arxiv_1204_6373.polySuperGen`. -/
theorem polySuperGen_def (n m : ℕ) :
    polySuperGen n m =
      TrivSqZeroExt.inl (Polynomial.X ^ n) + TrivSqZeroExt.inr (Polynomial.X ^ m) := rfl
@[simp, grind =] theorem fst_polySuperGen (n m : ℕ) : (polySuperGen n m).fst = Polynomial.X ^ n :=
  by simp [polySuperGen_def]
@[simp, grind =] theorem snd_polySuperGen (n m : ℕ) : (polySuperGen n m).snd = Polynomial.X ^ m :=
  by simp [polySuperGen_def]

/-- Action of the polynomial shift endomorphism `HomAlgebra.dualPolyShift c` on `polySuperGen n m`:
`α_c(t^n + θ t^m) = (t + c)^n` for all `n, m ∈ ℕ` and `c ∈ ℂ`. -/
@[grind =] theorem dualPolyShift_polySuperGen (c : ℂ) (n m : ℕ) :
    HomAlgebra.dualPolyShift c (polySuperGen n m) =
      TrivSqZeroExt.inl ((Polynomial.X + Polynomial.C c) ^ n) := by ext <;> simp

/-- Yau-twisted commutative Hom-associative product `x ·_c y = dualPolyShift c (x * y)` on
`DualNumber (Polynomial ℂ)`. -/
noncomputable def polyBullet (c : ℂ) :
    DualNumber (Polynomial ℂ) →ₗ[ℂ] DualNumber (Polynomial ℂ) →ₗ[ℂ] DualNumber (Polynomial ℂ) :=
  HomAlgebra.twistBilin (LinearMap.mul ℂ (DualNumber (Polynomial ℂ))) (HomAlgebra.dualPolyShift c)
/-- Definitional unfolding of `Papers.arxiv_1204_6373.polyBullet`. -/
theorem polyBullet_def (c : ℂ) :
    polyBullet c =
      HomAlgebra.twistBilin (LinearMap.mul ℂ (DualNumber (Polynomial ℂ)))
        (HomAlgebra.dualPolyShift c) := rfl
@[simp, grind =] theorem polyBullet_apply (c : ℂ) (x y : DualNumber (Polynomial ℂ)) :
    polyBullet c x y = HomAlgebra.dualPolyShift c (x * y) := rfl

/-- `(DualNumber (Polynomial ℂ), polyBullet c, dualPolyShift c)` is a commutative Hom-associative
`ℂ`-algebra for every `c ∈ ℂ`. -/
theorem isCommHomAssoc_polyBullet (c : ℂ) :
    HomAlgebra.IsCommHomAssoc (polyBullet c) (HomAlgebra.dualPolyShift c) := by
  rw [polyBullet_def]
  exact HomAlgebra.isCommHomAssoc_twistBilin_mul_dualPolyShift c

/-- Explicit generator formula `(t^{n₁} + θ t^{m₁}) ·_c (t^{n₂} + θ t^{m₂}) = (t + c)^{n₁ + n₂}` on
`DualNumber (Polynomial ℂ)` for all `n₁, m₁, n₂, m₂ ∈ ℕ` and `c ∈ ℂ`. -/
theorem polyBullet_polySuperGen (c : ℂ) (n₁ m₁ n₂ m₂ : ℕ) :
    polyBullet c (polySuperGen n₁ m₁) (polySuperGen n₂ m₂) =
      TrivSqZeroExt.inl ((Polynomial.X + Polynomial.C c) ^ (n₁ + n₂)) := by
  ext
  · simp [← pow_add]
  · simp

/-- Shifted right-operator Hom-Novikov product `x ⋆₂ y = polyBullet c x (dualPolyProj y)` on
`DualNumber (Polynomial ℂ)`. -/
noncomputable def polyStar2 (c : ℂ) :
    DualNumber (Polynomial ℂ) →ₗ[ℂ] DualNumber (Polynomial ℂ) →ₗ[ℂ] DualNumber (Polynomial ℂ) :=
  NovikovPoisson.rightOpMul (polyBullet c) (HomAlgebra.dualPolyProj (R := ℂ))
/-- Definitional unfolding of `Papers.arxiv_1204_6373.polyStar2`. -/
theorem polyStar2_def (c : ℂ) :
    polyStar2 c = NovikovPoisson.rightOpMul (polyBullet c) (HomAlgebra.dualPolyProj (R := ℂ)) := rfl
@[simp, grind =] theorem polyStar2_apply (c : ℂ) (x y : DualNumber (Polynomial ℂ)) :
    polyStar2 c x y = polyBullet c x (HomAlgebra.dualPolyProj y) := rfl

/-- For every `c ∈ ℂ`, `(DualNumber (Polynomial ℂ), polyStar2 c, dualPolyShift c)` is a
multiplicative Hom-Novikov `ℂ`-algebra. -/
theorem isMultiplicativeHomNovikov_polyStar2 (c : ℂ) :
    HomAlgebra.IsMultiplicativeHomNovikov (polyStar2 c) (HomAlgebra.dualPolyShift c) := by
  rw [polyStar2_def, polyBullet_def]
  exact HomAlgebra.isMultiplicativeHomNovikov_rightOpMul_twistBilin_dualPolyShift c

/-- Explicit generator formula `(t^{n₁} + θ t^{m₁}) ⋆₂ (t^{n₂} + θ t^{m₂}) = (t + c)^{n₁ + n₂}` on
`DualNumber (Polynomial ℂ)` for all `n₁, m₁, n₂, m₂ ∈ ℕ` and `c ∈ ℂ`. -/
theorem polyStar2_polySuperGen (c : ℂ) (n₁ m₁ n₂ m₂ : ℕ) :
    polyStar2 c (polySuperGen n₁ m₁) (polySuperGen n₂ m₂) =
      TrivSqZeroExt.inl ((Polynomial.X + Polynomial.C c) ^ (n₁ + n₂)) := by
  rw [polyStar2_def, polyBullet_def, polySuperGen_def, polySuperGen_def]
  exact HomAlgebra.rightOpMul_twistBilin_dualPolyShift_monomial_add c n₁ m₁ n₂ m₂

end PolynomialSuperalgebra

/-! ### 6. Rational-Function Superalgebra Model `ℂ(t) ⊕ θ ℂ(t)` for All `n, m ∈ ℤ` and `c ∈ ℂ` -/

section RatFuncSuperalgebra

open scoped nonZeroDivisors

/-- For every `c ∈ ℂ`, the shifted indeterminate `RatFunc.X + RatFunc.C c` is nonzero in the
rational function field `RatFunc ℂ`. -/
theorem ratFunc_X_add_C_ne_zero (c : ℂ) : (RatFunc.X : RatFunc ℂ) + RatFunc.C c ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_add]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_add_C_ne_zero c)

/-- `ℂ`-algebra endomorphism `f(t) ↦ f(t + c)` of `Polynomial ℂ`, defined via `Polynomial.aeval` at
`Polynomial.X + Polynomial.C c`. -/
noncomputable def polyShiftAlgHom (c : ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ :=
  Polynomial.aeval (Polynomial.X + Polynomial.C c)
/-- Definitional unfolding of `Papers.arxiv_1204_6373.polyShiftAlgHom`. -/
theorem polyShiftAlgHom_def (c : ℂ) :
    polyShiftAlgHom c = Polynomial.aeval (Polynomial.X + Polynomial.C c) := rfl
@[simp, grind =] theorem polyShiftAlgHom_X (c : ℂ) :
    polyShiftAlgHom c Polynomial.X = Polynomial.X + Polynomial.C c := by simp [polyShiftAlgHom_def]
@[simp, grind =] theorem polyShiftAlgHom_C (c a : ℂ) :
    polyShiftAlgHom c (Polynomial.C a) = Polynomial.C a := by simp [polyShiftAlgHom_def]

/-- Shifting by `c` followed by shifting by `-c` is the identity `ℂ`-algebra endomorphism of
`Polynomial ℂ`. -/
theorem polyShiftAlgHom_comp_neg (c : ℂ) :
    (polyShiftAlgHom (-c)).comp (polyShiftAlgHom c) = AlgHom.id ℂ (Polynomial ℂ) := by
  apply Polynomial.algHom_ext
  simp [map_neg, add_assoc]

/-- The polynomial shift `polyShiftAlgHom c` is injective for every `c ∈ ℂ`. -/
theorem polyShiftAlgHom_injective (c : ℂ) : Function.Injective (polyShiftAlgHom c) :=
  Function.LeftInverse.injective fun p ↦ congr($(polyShiftAlgHom_comp_neg c) p)

/-- `polyShiftAlgHom c` maps `nonZeroDivisors (Polynomial ℂ)` into itself. -/
theorem polyShiftAlgHom_nonZeroDivisors (c : ℂ) :
    (Polynomial ℂ)⁰ ≤ (Polynomial ℂ)⁰.comap (polyShiftAlgHom c) :=
  nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (polyShiftAlgHom_injective c)

/-- `ℂ`-algebra shift endomorphism `f(t) ↦ f(t + c)` on the rational function field `RatFunc ℂ`,
lifted from `polyShiftAlgHom c` via `RatFunc.mapAlgHom`. -/
noncomputable def ratFuncShift (c : ℂ) : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ :=
  RatFunc.mapAlgHom (polyShiftAlgHom c) (polyShiftAlgHom_nonZeroDivisors c)
/-- Definitional unfolding of `Papers.arxiv_1204_6373.ratFuncShift`. -/
theorem ratFuncShift_def (c : ℂ) :
    ratFuncShift c = RatFunc.mapAlgHom (polyShiftAlgHom c) (polyShiftAlgHom_nonZeroDivisors c) :=
  rfl

/-- Evaluation of `ratFuncShift c` on embedded polynomials
`algebraMap (Polynomial ℂ) (RatFunc ℂ)`. -/
@[simp, grind =] theorem ratFuncShift_algebraMap (c : ℂ) (p : Polynomial ℂ) :
    ratFuncShift c (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) (polyShiftAlgHom c p) := by
  have hp : algebraMap (Polynomial ℂ) (RatFunc ℂ) p =
      algebraMap (Polynomial ℂ) (RatFunc ℂ) p / algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 := by
    rw [map_one, div_one]
  rw [ratFuncShift_def, hp, RatFunc.coe_mapAlgHom_eq_coe_map, RatFunc.map_apply_div, map_one,
    map_one, div_one]

@[simp, grind =] theorem ratFuncShift_C (c a : ℂ) : ratFuncShift c (RatFunc.C a) = RatFunc.C a := by
  rw [← RatFunc.algebraMap_eq_C]
  exact (ratFuncShift c).commutes a

/-- `ratFuncShift c` maps `RatFunc.X` to `RatFunc.X + RatFunc.C c`. -/
@[simp, grind =] theorem ratFuncShift_X (c : ℂ) :
    ratFuncShift c RatFunc.X = RatFunc.X + RatFunc.C c := by
  rw [← RatFunc.algebraMap_X, ratFuncShift_algebraMap, polyShiftAlgHom_X, map_add,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]

/-- For every `c ∈ ℂ` and every integer exponent `n ∈ ℤ` (positive, zero, or negative),
`ratFuncShift c (X ^ n) = (X + C c) ^ n` in `RatFunc ℂ`. -/
@[grind =] theorem ratFuncShift_X_zpow (c : ℂ) (n : ℤ) :
    ratFuncShift c ((RatFunc.X : RatFunc ℂ) ^ n) = (RatFunc.X + RatFunc.C c) ^ n := by
  rw [map_zpow₀, ratFuncShift_X]

/-- Generator `t^n + θ t^m` (`n, m ∈ ℤ`) in the complex rational-function superalgebra
`DualNumber (RatFunc ℂ) = ℂ(t) ⊕ θ ℂ(t)`. -/
noncomputable def ratSuperGen (n m : ℤ) : DualNumber (RatFunc ℂ) :=
  TrivSqZeroExt.inl ((RatFunc.X : RatFunc ℂ) ^ n) +
    TrivSqZeroExt.inr ((RatFunc.X : RatFunc ℂ) ^ m)
/-- Definitional unfolding of `Papers.arxiv_1204_6373.ratSuperGen`. -/
theorem ratSuperGen_def (n m : ℤ) :
    ratSuperGen n m =
      TrivSqZeroExt.inl ((RatFunc.X : RatFunc ℂ) ^ n) +
        TrivSqZeroExt.inr ((RatFunc.X : RatFunc ℂ) ^ m) := rfl
@[simp, grind =] theorem fst_ratSuperGen (n m : ℤ) :
    (ratSuperGen n m).fst = (RatFunc.X : RatFunc ℂ) ^ n := by simp [ratSuperGen_def]
@[simp, grind =] theorem snd_ratSuperGen (n m : ℤ) :
    (ratSuperGen n m).snd = (RatFunc.X : RatFunc ℂ) ^ m := by simp [ratSuperGen_def]

/-- Even-part `ℂ`-linear projection `f + θ g ↦ f` on `DualNumber (RatFunc ℂ)`. -/
noncomputable def ratSuperProj : Module.End ℂ (DualNumber (RatFunc ℂ)) where
  toFun x := TrivSqZeroExt.inl x.fst
  map_add' x y := by ext <;> simp
  map_smul' r x := by ext <;> simp
/-- Definitional unfolding of `Papers.arxiv_1204_6373.ratSuperProj`. -/
theorem ratSuperProj_def :
    ratSuperProj =
      { toFun := fun (x : DualNumber (RatFunc ℂ)) ↦ TrivSqZeroExt.inl x.fst
        map_add' := fun x y ↦ by ext <;> simp
        map_smul' := fun r x ↦ by ext <;> simp } := rfl
@[simp, grind =] theorem ratSuperProj_apply (x : DualNumber (RatFunc ℂ)) :
    ratSuperProj x = TrivSqZeroExt.inl x.fst := rfl
@[grind =] theorem fst_ratSuperProj (x : DualNumber (RatFunc ℂ)) : (ratSuperProj x).fst = x.fst :=
  rfl
@[grind =] theorem snd_ratSuperProj (x : DualNumber (RatFunc ℂ)) : (ratSuperProj x).snd = 0 := rfl

/-- Evaluation of `ratSuperProj` on `ratSuperGen n m`: `∂(t^n + θ t^m) = t^n` for all
`n, m ∈ ℤ`. -/
@[grind =] theorem ratSuperProj_ratSuperGen (n m : ℤ) :
    ratSuperProj (ratSuperGen n m) = TrivSqZeroExt.inl ((RatFunc.X : RatFunc ℂ) ^ n) := by
  ext <;> simp

/-- `ℂ`-linear shift endomorphism `f(t) + θ g(t) ↦ f(t + c)` on `DualNumber (RatFunc ℂ)`. -/
noncomputable def ratSuperShift (c : ℂ) : Module.End ℂ (DualNumber (RatFunc ℂ)) where
  toFun x := TrivSqZeroExt.inl (ratFuncShift c x.fst)
  map_add' x y := by ext <;> simp
  map_smul' r x :=
    TrivSqZeroExt.ext ((ratFuncShift c).toLinearMap.map_smul r x.fst) (by simp)
/-- Definitional unfolding of `Papers.arxiv_1204_6373.ratSuperShift`. -/
theorem ratSuperShift_def (c : ℂ) :
    ratSuperShift c =
      { toFun := fun (x : DualNumber (RatFunc ℂ)) ↦ TrivSqZeroExt.inl (ratFuncShift c x.fst)
        map_add' := fun x y ↦ by ext <;> simp
        map_smul' := fun r x ↦
          TrivSqZeroExt.ext ((ratFuncShift c).toLinearMap.map_smul r x.fst) (by simp) } := rfl
@[simp, grind =] theorem ratSuperShift_apply (c : ℂ) (x : DualNumber (RatFunc ℂ)) :
    ratSuperShift c x = TrivSqZeroExt.inl (ratFuncShift c x.fst) := rfl
@[grind =] theorem fst_ratSuperShift (c : ℂ) (x : DualNumber (RatFunc ℂ)) :
    (ratSuperShift c x).fst = ratFuncShift c x.fst := rfl
@[grind =] theorem snd_ratSuperShift (c : ℂ) (x : DualNumber (RatFunc ℂ)) :
    (ratSuperShift c x).snd = 0 := rfl

/-- Action of `ratSuperShift c` on `ratSuperGen n m`:
`α_c(t^n + θ t^m) = (t + c)^n` for all `n, m ∈ ℤ` and `c ∈ ℂ`. -/
@[grind =] theorem ratSuperShift_ratSuperGen (c : ℂ) (n m : ℤ) :
    ratSuperShift c (ratSuperGen n m) =
      TrivSqZeroExt.inl ((RatFunc.X + RatFunc.C c) ^ n) := by ext <;> simp

/-- `ratSuperShift c` is a multiplicative endomorphism of usual multiplication on
`DualNumber (RatFunc ℂ)` for every `c ∈ ℂ`. -/
theorem isMultiplicative_mul_ratSuperShift (c : ℂ) :
    HomAlgebra.IsMultiplicative
      (LinearMap.mul ℂ (DualNumber (RatFunc ℂ))) (ratSuperShift c) :=
  HomAlgebra.isMultiplicative_iff.mpr fun x y ↦ by ext <;> simp

/-- `ratSuperProj` commutes with `ratSuperShift c` for every `c ∈ ℂ`. -/
theorem commute_ratSuperProj_ratSuperShift (c : ℂ) :
    Commute ratSuperProj (ratSuperShift c) := by ext x <;> simp

/-- Yau-twisted commutative Hom-associative product `x ·_c y = ratSuperShift c (x * y)` on
`DualNumber (RatFunc ℂ)`. -/
noncomputable def ratBullet (c : ℂ) :
    DualNumber (RatFunc ℂ) →ₗ[ℂ] DualNumber (RatFunc ℂ) →ₗ[ℂ] DualNumber (RatFunc ℂ) :=
  HomAlgebra.twistBilin (LinearMap.mul ℂ (DualNumber (RatFunc ℂ))) (ratSuperShift c)
/-- Definitional unfolding of `Papers.arxiv_1204_6373.ratBullet`. -/
theorem ratBullet_def (c : ℂ) :
    ratBullet c =
      HomAlgebra.twistBilin (LinearMap.mul ℂ (DualNumber (RatFunc ℂ))) (ratSuperShift c) := rfl
@[simp, grind =] theorem ratBullet_apply (c : ℂ) (x y : DualNumber (RatFunc ℂ)) :
    ratBullet c x y = ratSuperShift c (x * y) := rfl

/-- `(DualNumber (RatFunc ℂ), ratBullet c, ratSuperShift c)` is a commutative Hom-associative
`ℂ`-algebra for every `c ∈ ℂ`. -/
theorem isCommHomAssoc_ratBullet (c : ℂ) :
    HomAlgebra.IsCommHomAssoc (ratBullet c) (ratSuperShift c) := by
  rw [ratBullet_def]
  exact HomAlgebra.isCommHomAssoc_iff.mpr
    ⟨(isMultiplicative_mul_ratSuperShift c).isHomAssoc_twistBilin_of_assoc
        HomAlgebra.isHomAssoc_mul_id,
      HomAlgebra.isCommBilin_mul.twistBilin (ratSuperShift c)⟩

/-- Explicit generator formula `(t^{n₁} + θ t^{m₁}) ·_c (t^{n₂} + θ t^{m₂}) = (t + c)^{n₁ + n₂}` on
`DualNumber (RatFunc ℂ)` for all integer exponents `n₁, m₁, n₂, m₂ ∈ ℤ` and all `c ∈ ℂ`. -/
theorem ratBullet_ratSuperGen (c : ℂ) (n₁ m₁ n₂ m₂ : ℤ) :
    ratBullet c (ratSuperGen n₁ m₁) (ratSuperGen n₂ m₂) =
      TrivSqZeroExt.inl ((RatFunc.X + RatFunc.C c) ^ (n₁ + n₂)) := by
  ext
  · simp [← zpow_add₀ (ratFunc_X_add_C_ne_zero c)]
  · simp

/-- `ratSuperProj` satisfies the averaging identity `∂(x ·_c ∂(y)) = ∂(x) ·_c ∂(y)` with respect to
`ratBullet c` for every `c ∈ ℂ`. -/
theorem ratSuperProj_ratBullet_ratSuperProj (c : ℂ) (x y : DualNumber (RatFunc ℂ)) :
    ratSuperProj (ratBullet c x (ratSuperProj y)) =
      ratBullet c (ratSuperProj x) (ratSuperProj y) := by ext <;> simp

/-- Shifted right-operator Hom-Novikov product `x ⋆₂ y = ratBullet c x (ratSuperProj y)` on
`DualNumber (RatFunc ℂ)`. -/
noncomputable def ratStar2 (c : ℂ) :
    DualNumber (RatFunc ℂ) →ₗ[ℂ] DualNumber (RatFunc ℂ) →ₗ[ℂ] DualNumber (RatFunc ℂ) :=
  NovikovPoisson.rightOpMul (ratBullet c) ratSuperProj
/-- Definitional unfolding of `Papers.arxiv_1204_6373.ratStar2`. -/
theorem ratStar2_def (c : ℂ) :
    ratStar2 c = NovikovPoisson.rightOpMul (ratBullet c) ratSuperProj := rfl
@[simp, grind =] theorem ratStar2_apply (c : ℂ) (x y : DualNumber (RatFunc ℂ)) :
    ratStar2 c x y = ratBullet c x (ratSuperProj y) := rfl

/-- For every `c ∈ ℂ`, `(DualNumber (RatFunc ℂ), ratStar2 c, ratSuperShift c)` is a multiplicative
Hom-Novikov `ℂ`-algebra. -/
theorem isMultiplicativeHomNovikov_ratStar2 (c : ℂ) :
    HomAlgebra.IsMultiplicativeHomNovikov (ratStar2 c) (ratSuperShift c) := by
  rw [ratStar2_def]
  refine isMultiplicativeHomNovikov_rightOpMul_of_commHomAssoc
    (isCommHomAssoc_ratBullet c) ?_ (ratSuperProj_ratBullet_ratSuperProj c)
    (commute_ratSuperProj_ratSuperShift c)
  rw [ratBullet_def]
  exact (isMultiplicative_mul_ratSuperShift c).twistBilin_self

/-- Explicit generator formula `(t^{n₁} + θ t^{m₁}) ⋆₂ (t^{n₂} + θ t^{m₂}) = (t + c)^{n₁ + n₂}` on
`DualNumber (RatFunc ℂ)` for all integer exponents `n₁, m₁, n₂, m₂ ∈ ℤ` and all `c ∈ ℂ`. -/
theorem ratStar2_ratSuperGen (c : ℂ) (n₁ m₁ n₂ m₂ : ℤ) :
    ratStar2 c (ratSuperGen n₁ m₁) (ratSuperGen n₂ m₂) =
      TrivSqZeroExt.inl ((RatFunc.X + RatFunc.C c) ^ (n₁ + n₂)) := by
  ext
  · simp [← zpow_add₀ (ratFunc_X_add_C_ne_zero c)]
  · simp

end RatFuncSuperalgebra

end Papers.arxiv_1204_6373

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lamei Yuan and Hong You,
   "Hom-Novikov Algebras and Hom-Novikov-Poisson Algebras", arXiv:1204.6373 (v1),
   https://arxiv.org/abs/1204.6373v1. Original paper copyright (c) 2012 Lamei Yuan and Hong You,
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see Sections 5-6 of https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.HomAlgebra.QuadraticHomNovikov
public import Papers.arxiv_1204_6373.HomNovikov

/-!
# Quadratic Hom-Novikov Algebras, Higher Yau Twists, and Sub-Adjacent Hom-Lie Nilpotence

Formalization of Section 4 of Lamei Yuan and Hong You, *Hom-Novikov Algebras and
Hom-Novikov-Poisson Algebras* (`arXiv:1204.6373v1`, `main.tex`).

## Main declarations

- `Papers.arxiv_1204_6373.lieBracket_invariance_iff_neg_swap`,
  `Papers.arxiv_1204_6373.isQuadraticLie_lieBilin_iff`,
  `Papers.arxiv_1204_6373.isQuadraticNovikovBilin_iff_axioms`,
  `Papers.arxiv_1204_6373.isQuadraticHomLie_iff_axioms`,
  `Papers.arxiv_1204_6373.isMultiplicativeQuadraticHomNovikov_iff_axioms`,
  `Papers.arxiv_1204_6373.isQuadraticHomNovikov_id_iff_quadraticNovikov`,
  `Papers.arxiv_1204_6373.isMultiplicativeQuadraticHomNovikov_id_iff_quadraticNovikov`: quadratic
  Lie, quadratic
  Novikov, quadratic Hom-Lie, and quadratic Hom-Novikov characterizations and untwisted recovery.
- `Papers.arxiv_1204_6373.subAdjacentQuadraticHomLie_of_quadraticHomNovikov`,
  `Papers.arxiv_1204_6373.subAdjacentQuadraticHomLie_of_multiplicativeQuadraticHomNovikov`,
  `Papers.arxiv_1204_6373.subAdjacentQuadraticLie_of_quadraticNovikov`,
  `Papers.arxiv_1204_6373.quadraticHomLie_twist_subAdjacent_of_quadraticNovikov`: sub-adjacent
  quadratic Hom-Lie
  and twisted sub-adjacent quadratic Lie constructions.
- `Papers.arxiv_1204_6373.isQuadraticNovikovBilin_twistBilin_of_involutive`,
  `Papers.arxiv_1204_6373.isQuadraticNovikovBilin_twistBilin_symm_of_regular`,
  `Papers.arxiv_1204_6373.quadraticHomNovikov_twist_sq`,
  `Papers.arxiv_1204_6373.quadraticHomNovikov_higherTwist_two_mul_pow`,
  `Papers.arxiv_1204_6373.quadraticHomNovikov_higherTwist_succ_of_odd`,
  `Papers.arxiv_1204_6373.higherTwist_succ_complex_even_counterexample`,
  `Papers.arxiv_1204_6373.higherTwist_succ_complex_two_counterexample`: involutive and regular
  untwisting, higher
  Yau twists, odd-exponent specialization, even-exponent repair `B_{α^{2n}}`, and complex
  counterexamples for `B_{α^{n+1}}` at positive even `n`.
- `Papers.arxiv_1204_6373.novikovCenter_le_subAdjacentHomLieCenter`,
  `Papers.arxiv_1204_6373.derived_subAdjacentHomLie_le_novikovCenter`,
  `Papers.arxiv_1204_6373.isStepNilpotentHomLie_two_subAdjacentHomLie`,
  `Papers.arxiv_1204_6373.commBilin_commBilin_eq_zero_of_regularQuadraticHomNovikov`,
  `Papers.arxiv_1204_6373.complex_noncommutative_quadraticHomNovikov_witness`: inclusion
  `[HLie(A), HLie(A)] ⊆
  Z(A)`, two-step Hom-Lie nilpotence, and a 12-dimensional complex noncommutative regular witness.

## Source correspondence

From `main.tex`:
- Quadratic Lie invariance and quadratic Novikov preliminaries (`\label{F1}`,
  `main.tex:666-688`): `Papers.arxiv_1204_6373.lieBracket_invariance_iff_neg_swap`,
  `Papers.arxiv_1204_6373.isQuadraticLie_lieBilin_iff`, `NovikovPoisson.IsQuadraticNovikovBilin`,
  `Papers.arxiv_1204_6373.isQuadraticNovikovBilin_iff_axioms`.
- Definition 4.1 (`\label{F2}`, `main.tex:693-701`): `HomAlgebra.IsQuadraticHomLie`,
  `Papers.arxiv_1204_6373.isQuadraticHomLie_iff_axioms`.
- Definition 4.2 (`\label{quadratic}`, `main.tex:704-713`): `HomAlgebra.IsQuadraticHomNovikov`,
  `HomAlgebra.IsMultiplicativeQuadraticHomNovikov`,
  `Papers.arxiv_1204_6373.isMultiplicativeQuadraticHomNovikov_iff_axioms`,
  `Papers.arxiv_1204_6373.isQuadraticHomNovikov_id_iff_quadraticNovikov`,
  `Papers.arxiv_1204_6373.isMultiplicativeQuadraticHomNovikov_id_iff_quadraticNovikov`.
- Proposition 4.3 (`\label{p4}`, `main.tex:716-748`):
  `Papers.arxiv_1204_6373.subAdjacentQuadraticHomLie_of_quadraticHomNovikov`,
  `Papers.arxiv_1204_6373.subAdjacentQuadraticHomLie_of_multiplicativeQuadraticHomNovikov`.
- Corollary 4.4 (`main.tex:749-771`):
  `Papers.arxiv_1204_6373.subAdjacentQuadraticLie_of_quadraticNovikov`,
  `Papers.arxiv_1204_6373.quadraticHomLie_twist_subAdjacent_of_quadraticNovikov`.
- Proposition 4.5 (`main.tex:772-786`):
  `Papers.arxiv_1204_6373.isQuadraticNovikovBilin_twistBilin_of_involutive`,
  `Papers.arxiv_1204_6373.isQuadraticNovikovBilin_twistBilin_symm_of_regular`.
- Proposition 4.6 (`main.tex:788-810`): `Papers.arxiv_1204_6373.quadraticHomNovikov_twist_sq`.
- Corollary 4.7 (`main.tex:811-817`):
  `Papers.arxiv_1204_6373.quadraticHomNovikov_higherTwist_two_mul_pow`,
  `Papers.arxiv_1204_6373.quadraticHomNovikov_higherTwist_succ_of_odd`,
  `Papers.arxiv_1204_6373.higherTwist_succ_complex_even_counterexample`,
  `Papers.arxiv_1204_6373.exists_pos_not_quadraticHomNovikov_higherTwist_succ_complex`,
  `Papers.arxiv_1204_6373.higherTwist_succ_complex_two_counterexample`.
- Center, lower central series, and Proposition 4.8 (`\label{prop4}`, `main.tex:819-862`):
  `NovikovPoisson.novikovCenter`, `HomAlgebra.homLieLowerCentralSeries`,
  `HomAlgebra.IsStepNilpotentHomLie`, `HomAlgebra.homLieCenter`,
  `Papers.arxiv_1204_6373.novikovCenter_le_subAdjacentHomLieCenter`,
  `Papers.arxiv_1204_6373.derived_subAdjacentHomLie_le_novikovCenter`,
  `Papers.arxiv_1204_6373.isStepNilpotentHomLie_two_subAdjacentHomLie`,
  `Papers.arxiv_1204_6373.commBilin_commBilin_eq_zero_of_regularQuadraticHomNovikov`,
  `Papers.arxiv_1204_6373.complex_noncommutative_quadraticHomNovikov_witness`.

## Formalization Notes

1. **Exponent of the twisted bilinear form in Corollary 4.7 (`main.tex:811-817`)**: Corollary 4.7
   asserts that for a quadratic Hom-Novikov algebra `(A, μ, α, B)` with automorphism `α` satisfying
   `B(α(x), y) = B(x, α(y))`, the higher twist `(A, α^n ∘ μ, α^{n+1}, B_{α^{n+1}})` is a quadratic
   Hom-Novikov algebra for every `n > 0`. For odd `n`, `n + 1` is even and the statement holds as
   written (`Papers.arxiv_1204_6373.quadraticHomNovikov_higherTwist_succ_of_odd`). For every
   positive even `n`
   (such as `n = 2`), `B_{α^{n+1}}` fails Hom-invariance on `A = ℂ × ℂ` with `μ(x, y) =
   (x₂ y₂, x₁ y₁)`, `α(x₁, x₂) = (x₂, x₁)`, and `B(x, y) = x₁ y₁ + x₂ y₂`
   (`Papers.arxiv_1204_6373.higherTwist_succ_complex_even_counterexample`,
   `Papers.arxiv_1204_6373.higherTwist_succ_complex_two_counterexample`). Replacing `B_{α^{n+1}}`
   by `B_{α^{2n}}`
   (which agrees with `B_{α^2}` from Proposition 4.6 when `n = 1`) yields a quadratic Hom-Novikov
   algebra `(A, α^n ∘ μ, α^{n+1}, B_{α^{2n}})` for all `n`
   (`Papers.arxiv_1204_6373.quadraticHomNovikov_higherTwist_two_mul_pow`).
-/

@[expose] public section

namespace Papers.arxiv_1204_6373

/-! ### 1. Quadratic Lie, Quadratic Novikov, Quadratic Hom-Lie, and Quadratic Hom-Novikov Axioms -/

section QuadraticPreliminaries
variable {R G : Type*} [CommRing R] [LieRing G] [LieAlgebra R G]

/-- On any `LieAlgebra R G`, invariance `B ⁅x, y⁆ z = B x ⁅y, z⁆` of an `R`-bilinear form `B` is
equivalent to the skew-invariance identity `B ⁅x, y⁆ z = -B y ⁅x, z⁆`. -/
theorem lieBracket_invariance_iff_neg_swap (B : LinearMap.BilinForm R G) :
    (∀ x y z : G, B ⁅x, y⁆ z = B x ⁅y, z⁆) ↔ ∀ x y z : G, B ⁅x, y⁆ z = -B y ⁅x, z⁆ := by
  simpa only [HomAlgebra.isBilinInvariant_iff, HomAlgebra.lieBilin_apply] using
    (HomAlgebra.isSkewBilin_lieBilin (R := R) (L := G)).isBilinInvariant_iff B

/-- A `LieAlgebra R G` equipped with `B : LinearMap.BilinForm R G` satisfies
`HomAlgebra.IsQuadraticLie (HomAlgebra.lieBilin R G) B` if and only if `B` is symmetric,
nondegenerate, and Lie-invariant (`B ⁅x, y⁆ z = B x ⁅y, z⁆`). -/
theorem isQuadraticLie_lieBilin_iff (B : LinearMap.BilinForm R G) :
    HomAlgebra.IsQuadraticLie (HomAlgebra.lieBilin R G) B ↔
      B.IsSymm ∧ B.Nondegenerate ∧ ∀ x y z : G, B ⁅x, y⁆ z = B x ⁅y, z⁆ := by
  rw [HomAlgebra.isQuadraticLie_iff, HomAlgebra.isBilinInvariant_iff]
  simp only [HomAlgebra.isHomLie_lieBilin_id, HomAlgebra.lieBilin_apply, lie_self, implies_true,
    true_and]

end QuadraticPreliminaries

section QuadraticHomNovikovAxioms
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Explicit unpacked characterization of a quadratic Novikov `R`-algebra `(A, μ, B)` in terms of
right-commutativity, associator left-symmetry, symmetry and nondegeneracy of `B`, and associative
invariance `B (μ x y) z = B x (μ y z)`. -/
theorem isQuadraticNovikovBilin_iff_axioms (μ : A →ₗ[R] A →ₗ[R] A)
    (B : LinearMap.BilinForm R A) :
    NovikovPoisson.IsQuadraticNovikovBilin μ B ↔
      ((∀ x y z : A, μ (μ x y) z = μ (μ x z) y) ∧
        (∀ x y z : A, μ (μ x y) z - μ x (μ y z) = μ (μ y x) z - μ y (μ x z))) ∧
      B.IsSymm ∧ B.Nondegenerate ∧ (∀ x y z : A, B (μ x y) z = B x (μ y z)) := by
  rw [NovikovPoisson.isQuadraticNovikovBilin_iff, NovikovPoisson.isLeftNovikovBilin_iff]

/-- Explicit unpacked characterization of a quadratic Hom-Lie `R`-algebra `(A, bracket, α, B)`
(Benayadi--Makhlouf) in terms of skew-symmetry, the Hom-Jacobi identity, symmetry, nondegeneracy,
and invariance of `B`, and `B`-self-adjointness `B (α x) y = B x (α y)` of `α`. -/
theorem isQuadraticHomLie_iff_axioms (bracket : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A)
    (B : LinearMap.BilinForm R A) :
    HomAlgebra.IsQuadraticHomLie bracket α B ↔
      ((∀ x y : A, bracket x y = -bracket y x) ∧
        (∀ x y z : A,
          bracket (bracket x y) (α z) + bracket (bracket z x) (α y) +
            bracket (bracket y z) (α x) = 0)) ∧
      B.IsSymm ∧ B.Nondegenerate ∧
      (∀ x y z : A, B (bracket x y) z = B x (bracket y z)) ∧
      (∀ x y : A, B (α x) y = B x (α y)) := by
  rw [HomAlgebra.isQuadraticHomLie_iff, HomAlgebra.isHomLie_iff, HomAlgebra.isSkewBilin_iff,
    HomAlgebra.homJacobi_iff, HomAlgebra.isBilinInvariant_iff, HomAlgebra.isTwistedSelfAdjoint_iff]

/-- Explicit unpacked characterization of a multiplicative quadratic Hom-Novikov `R`-algebra
`(A, μ, α, B)` in terms of `HomAlgebra.IsMultiplicativeHomNovikov μ α`, symmetry and nondegeneracy
of `B`, and twisted invariance `B (μ x y) (α z) = B (α x) (μ y z)`. -/
theorem isMultiplicativeQuadraticHomNovikov_iff_axioms (μ : A →ₗ[R] A →ₗ[R] A)
    (α : Module.End R A) (B : LinearMap.BilinForm R A) :
    HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α B ↔
      HomAlgebra.IsMultiplicativeHomNovikov μ α ∧ B.IsSymm ∧ B.Nondegenerate ∧
        (∀ x y z : A, B (μ x y) (α z) = B (α x) (μ y z)) := by
  rw [HomAlgebra.isMultiplicativeQuadraticHomNovikov_iff, HomAlgebra.isHomBilinInvariant_iff]

/-- Setting `α = LinearMap.id` in a quadratic Hom-Novikov `R`-algebra recovers quadratic Novikov
`R`-algebras. -/
theorem isQuadraticHomNovikov_id_iff_quadraticNovikov (μ : A →ₗ[R] A →ₗ[R] A)
    (B : LinearMap.BilinForm R A) :
    HomAlgebra.IsQuadraticHomNovikov μ LinearMap.id B ↔
      NovikovPoisson.IsQuadraticNovikovBilin μ B :=
  HomAlgebra.isQuadraticHomNovikov_id_iff μ B

/-- Setting `α = LinearMap.id` in a multiplicative quadratic Hom-Novikov `R`-algebra recovers
quadratic Novikov `R`-algebras. -/
theorem isMultiplicativeQuadraticHomNovikov_id_iff_quadraticNovikov (μ : A →ₗ[R] A →ₗ[R] A)
    (B : LinearMap.BilinForm R A) :
    HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ LinearMap.id B ↔
      NovikovPoisson.IsQuadraticNovikovBilin μ B :=
  HomAlgebra.isMultiplicativeQuadraticHomNovikov_id_iff μ B

/-- Every multiplicative quadratic Hom-Novikov `R`-algebra `(A, μ, α.toLinearMap, B)` with
`α : A ≃ₗ[R] A` has an underlying regular Hom-Novikov structure
`Papers.arxiv_1204_6373.IsRegularHomNovikov μ α`. -/
theorem isRegularHomNovikov_of_multiplicativeQuadraticHomNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B) :
    IsRegularHomNovikov μ α :=
  isRegularHomNovikov_iff.mpr hQ.isMultiplicativeHomNovikov

/-! ### 2. Sub-Adjacent Quadratic Hom-Lie Algebras and Twisted Quadratic Novikov Algebras -/

/-- For any quadratic Hom-Novikov `R`-algebra `(A, μ, α.toLinearMap, B)` with `α : A ≃ₗ[R] A`
satisfying `B (α x) y = B x (α y)` (even without assuming multiplicativity of `α`), the
sub-adjacent Hom-Lie algebra `(A, commBilin μ, α.toLinearMap, twistBilinForm B α.toLinearMap)` is a
quadratic Hom-Lie `R`-algebra. -/
theorem subAdjacentQuadraticHomLie_of_quadraticHomNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : HomAlgebra.IsQuadraticHomNovikov μ α.toLinearMap B)
    (hadj : HomAlgebra.IsTwistedSelfAdjoint B α.toLinearMap) :
    HomAlgebra.IsQuadraticHomLie (HomAlgebra.commBilin μ) α.toLinearMap
      (HomAlgebra.twistBilinForm B α.toLinearMap) :=
  hQ.isQuadraticHomLie_commBilin hadj

/-- For any multiplicative quadratic Hom-Novikov `R`-algebra `(A, μ, α.toLinearMap, B)` whose
automorphism `α : A ≃ₗ[R] A` is `B`-self-adjoint, `(A, commBilin μ, α.toLinearMap,
twistBilinForm B α.toLinearMap)` is a multiplicative quadratic Hom-Lie `R`-algebra. -/
theorem subAdjacentQuadraticHomLie_of_multiplicativeQuadraticHomNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B)
    (hadj : HomAlgebra.IsTwistedSelfAdjoint B α.toLinearMap) :
    HomAlgebra.IsQuadraticHomLie (HomAlgebra.commBilin μ) α.toLinearMap
        (HomAlgebra.twistBilinForm B α.toLinearMap) ∧
      HomAlgebra.IsMultiplicative (HomAlgebra.commBilin μ) α.toLinearMap :=
  ⟨hQ.isQuadraticHomLie_commBilin hadj, hQ.isMultiplicative.commBilin⟩

/-- For any quadratic Novikov `R`-algebra `(A, μ, B)`, the sub-adjacent `LieAlgebra R A` structure
`Papers.arxiv_1204_6373.subAdjacentLieAlgebraOfNovikov hQ.isLeftNovikovBilin` has bundled Lie
bracket equal to
`HomAlgebra.commBilin μ` and satisfies `HomAlgebra.IsQuadraticLie (HomAlgebra.commBilin μ) B`. -/
theorem subAdjacentQuadraticLie_of_quadraticNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (hQ : NovikovPoisson.IsQuadraticNovikovBilin μ B) :
    @HomAlgebra.lieBilin R A _ (subAdjacentLieRingOfNovikov hQ.isLeftNovikovBilin)
        (subAdjacentLieAlgebraOfNovikov hQ.isLeftNovikovBilin) = HomAlgebra.commBilin μ ∧
      HomAlgebra.IsQuadraticLie (HomAlgebra.commBilin μ) B :=
  ⟨rfl, HomAlgebra.isQuadraticLie_commBilin_of_isQuadraticNovikovBilin hQ⟩

/-- Twisting the sub-adjacent commutator bracket `HomAlgebra.commBilin μ` of a quadratic Novikov
`R`-algebra `(A, μ, B)` by a `B`-self-adjoint Novikov automorphism `α : A ≃ₗ[R] A` yields a
quadratic Hom-Lie `R`-algebra `(A, twistBilin (commBilin μ) α.toLinearMap, α.toLinearMap,
twistBilinForm B α.toLinearMap)`. -/
theorem quadraticHomLie_twist_subAdjacent_of_quadraticNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    {B : LinearMap.BilinForm R A} (hQ : NovikovPoisson.IsQuadraticNovikovBilin μ B)
    {α : A ≃ₗ[R] A} (hmult : HomAlgebra.IsMultiplicative μ α.toLinearMap)
    (hadj : HomAlgebra.IsTwistedSelfAdjoint B α.toLinearMap) :
    HomAlgebra.IsQuadraticHomLie
      (HomAlgebra.twistBilin (HomAlgebra.commBilin μ) α.toLinearMap)
      α.toLinearMap (HomAlgebra.twistBilinForm B α.toLinearMap) :=
  HomAlgebra.isQuadraticHomLie_twistBilin_commBilin_of_isQuadraticNovikovBilin hQ hmult hadj

/-! ### 3. Involutive/Regular Untwisting and Higher Yau Twists -/

/-- If `(A, μ, α, B)` is an involutive quadratic Hom-Novikov `R`-algebra (`α ∘ α = id`), then
`(A, twistBilin μ α, B)` (`x ⋆ y = α(xy)`) is a quadratic Novikov `R`-algebra (without requiring
`B`-self-adjointness of `α`). -/
theorem isQuadraticNovikovBilin_twistBilin_of_involutive {μ : A →ₗ[R] A →ₗ[R] A}
    {α : Module.End R A} {B : LinearMap.BilinForm R A}
    (hinv : HomAlgebra.IsInvolutiveHomNovikov μ α)
    (hQ : HomAlgebra.IsQuadraticHomNovikov μ α B) :
    NovikovPoisson.IsQuadraticNovikovBilin (HomAlgebra.twistBilin μ α) B :=
  hinv.isQuadraticNovikovBilin_twistBilin hQ

/-- Untwisting any regular quadratic Hom-Novikov `R`-algebra `(A, μ, α.toLinearMap, B)` along
`α.symm` produces a quadratic Novikov `R`-algebra `(A, twistBilin μ α.symm.toLinearMap, B)`. -/
theorem isQuadraticNovikovBilin_twistBilin_symm_of_regular {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B) :
    NovikovPoisson.IsQuadraticNovikovBilin (HomAlgebra.twistBilin μ α.symm.toLinearMap) B :=
  hQ.isQuadraticNovikovBilin_twistBilin_symm

/-- For any regular quadratic Hom-Novikov `R`-algebra `(A, μ, α.toLinearMap, B)` whose automorphism
`α : A ≃ₗ[R] A` satisfies `B (α x) y = B x (α y)`, the first Yau twist
`(A, twistBilin μ α.toLinearMap, α.toLinearMap ^ 2, twistBilinForm B (α.toLinearMap ^ 2))` is a
multiplicative quadratic Hom-Novikov `R`-algebra. -/
theorem quadraticHomNovikov_twist_sq {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    {B : LinearMap.BilinForm R A}
    (hQ : HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B)
    (hadj : HomAlgebra.IsTwistedSelfAdjoint B α.toLinearMap) :
    HomAlgebra.IsMultiplicativeQuadraticHomNovikov (HomAlgebra.twistBilin μ α.toLinearMap)
      (α.toLinearMap ^ 2) (HomAlgebra.twistBilinForm B (α.toLinearMap ^ 2)) :=
  hQ.twistBilin_self_sq hadj

/-- **Repaired higher Yau twist for quadratic Hom-Novikov algebras**: for any regular quadratic
Hom-Novikov `R`-algebra `(A, μ, α.toLinearMap, B)` with `B`-self-adjoint automorphism `α` and every
`n : ℕ`, `(A, twistBilin μ (α.toLinearMap ^ n), α.toLinearMap ^ (n + 1),
twistBilinForm B (α.toLinearMap ^ (2 * n)))` (`B_{α^{2n}}`) is a multiplicative quadratic
Hom-Novikov `R`-algebra. -/
theorem quadraticHomNovikov_higherTwist_two_mul_pow {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    {B : LinearMap.BilinForm R A}
    (hQ : HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B)
    (hadj : HomAlgebra.IsTwistedSelfAdjoint B α.toLinearMap) (n : ℕ) :
    HomAlgebra.IsMultiplicativeQuadraticHomNovikov
      (HomAlgebra.twistBilin μ (α.toLinearMap ^ n))
      (α.toLinearMap ^ (n + 1))
      (HomAlgebra.twistBilinForm B (α.toLinearMap ^ (2 * n))) :=
  hQ.twistBilin_pow hadj n

/-- When `n : ℕ` is odd, `n + 1` is even, so `(A, twistBilin μ (α.toLinearMap ^ n),
α.toLinearMap ^ (n + 1), twistBilinForm B (α.toLinearMap ^ (n + 1)))` (`B_{α^{n+1}}`) is a
multiplicative quadratic Hom-Novikov `R`-algebra. -/
theorem quadraticHomNovikov_higherTwist_succ_of_odd {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    {B : LinearMap.BilinForm R A}
    (hQ : HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B)
    (hadj : HomAlgebra.IsTwistedSelfAdjoint B α.toLinearMap) {n : ℕ} (hn : Odd n) :
    HomAlgebra.IsMultiplicativeQuadraticHomNovikov
      (HomAlgebra.twistBilin μ (α.toLinearMap ^ n))
      (α.toLinearMap ^ (n + 1))
      (HomAlgebra.twistBilinForm B (α.toLinearMap ^ (n + 1))) :=
  hQ.twistBilin_pow_of_odd hadj hn

/-! ### 4. Center, Lower Central Series, and Two-Step Nilpotence -/

/-- Unconditional inclusion `Z(A) ⊆ C(HLie(A))` of the two-sided Novikov center
`NovikovPoisson.novikovCenter μ` inside the sub-adjacent Hom-Lie center
`HomAlgebra.homLieCenter (HomAlgebra.commBilin μ)`. -/
theorem novikovCenter_le_subAdjacentHomLieCenter (μ : A →ₗ[R] A →ₗ[R] A) :
    NovikovPoisson.novikovCenter μ ≤ HomAlgebra.homLieCenter (HomAlgebra.commBilin μ) :=
  HomAlgebra.novikovCenter_le_homLieCenter_commBilin μ

/-- For any regular quadratic Hom-Novikov `R`-algebra `(A, μ, α.toLinearMap, B)` (without assuming
`B`-self-adjointness of `α`), the derived submodule `[HLie(A), HLie(A)]`
(`HomAlgebra.homLieLowerCentralSeries (HomAlgebra.commBilin μ) 1`) is contained in the two-sided
Novikov center `NovikovPoisson.novikovCenter μ`. -/
theorem derived_subAdjacentHomLie_le_novikovCenter {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    {B : LinearMap.BilinForm R A}
    (hQ : HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B) :
    HomAlgebra.homLieLowerCentralSeries (HomAlgebra.commBilin μ) 1 ≤
      NovikovPoisson.novikovCenter μ := by
  rw [HomAlgebra.homLieLowerCentralSeries_one]
  exact HomAlgebra.derived_commBilin_le_novikovCenter hQ

/-- For any regular quadratic Hom-Novikov `R`-algebra `(A, μ, α.toLinearMap, B)`, the sub-adjacent
Hom-Lie algebra `HLie(A)` (`HomAlgebra.commBilin μ`) is `2`-step nilpotent
(`HomAlgebra.IsStepNilpotentHomLie (HomAlgebra.commBilin μ) 2`). -/
theorem isStepNilpotentHomLie_two_subAdjacentHomLie {μ : A →ₗ[R] A →ₗ[R] A} {α : A ≃ₗ[R] A}
    {B : LinearMap.BilinForm R A}
    (hQ : HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B) :
    HomAlgebra.IsStepNilpotentHomLie (HomAlgebra.commBilin μ) 2 :=
  HomAlgebra.isStepNilpotentHomLie_two_commBilin hQ

/-- Explicit triple-commutator vanishing `[x, [y, z]] = 0` and `[[x, y], z] = 0` in the
sub-adjacent Hom-Lie algebra of any regular quadratic Hom-Novikov `R`-algebra. -/
theorem commBilin_commBilin_eq_zero_of_regularQuadraticHomNovikov {μ : A →ₗ[R] A →ₗ[R] A}
    {α : A ≃ₗ[R] A} {B : LinearMap.BilinForm R A}
    (hQ : HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B) (x y z : A) :
    HomAlgebra.commBilin μ x (HomAlgebra.commBilin μ y z) = 0 ∧
      HomAlgebra.commBilin μ (HomAlgebra.commBilin μ x y) z = 0 := by
  have hyz : HomAlgebra.commBilin μ y z ∈ HomAlgebra.homLieCenter (HomAlgebra.commBilin μ) :=
    novikovCenter_le_subAdjacentHomLieCenter μ (HomAlgebra.commBilin_mem_novikovCenter hQ y z)
  have hxy : HomAlgebra.commBilin μ x y ∈ HomAlgebra.homLieCenter (HomAlgebra.commBilin μ) :=
    novikovCenter_le_subAdjacentHomLieCenter μ (HomAlgebra.commBilin_mem_novikovCenter hQ x y)
  exact ⟨(HomAlgebra.isSkewBilin_commBilin μ).apply_eq_zero_of_mem_homLieCenter_right hyz x,
    HomAlgebra.mem_homLieCenter_iff.mp hxy z⟩

end QuadraticHomNovikovAxioms

/-! ### 5. Complex Even-Exponent Counterexamples and 12-Dimensional Noncommutative Witness -/

section ComplexCounterexampleAndWitness

/-- On `A = ℂ × ℂ` with `μ(x, y) = (x₂ y₂, x₁ y₁)` (`HomAlgebra.swapProdMul ℂ`), coordinate-swap
automorphism `α(x₁, x₂) = (x₂, x₁)` (`HomAlgebra.swapEquiv ℂ`), and dot-product form
`B(x, y) = x₁ y₁ + x₂ y₂` (`HomAlgebra.dotFormProd ℂ`), `(A, μ, α, B)` is a multiplicative
quadratic Hom-Novikov `ℂ`-algebra with `B`-self-adjoint `α`, yet for every even `n : ℕ` (in
particular every positive even `n`), `B_{α^{n+1}}` fails Hom-invariance for `(α^n ∘ μ, α^{n+1})`
and hence `(A, α^n ∘ μ, α^{n+1}, B_{α^{n+1}})` is not a quadratic Hom-Novikov algebra. -/
theorem higherTwist_succ_complex_even_counterexample {n : ℕ} (hn_even : Even n) :
    let μ := HomAlgebra.swapProdMul ℂ
    let α := HomAlgebra.swapEquiv ℂ
    let B := HomAlgebra.dotFormProd ℂ
    HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B ∧
      HomAlgebra.IsTwistedSelfAdjoint B α.toLinearMap ∧
      ¬ HomAlgebra.IsHomBilinInvariant
          (HomAlgebra.twistBilin μ (α.toLinearMap ^ n))
          (α.toLinearMap ^ (n + 1))
          (HomAlgebra.twistBilinForm B (α.toLinearMap ^ (n + 1))) ∧
      ¬ HomAlgebra.IsQuadraticHomNovikov
          (HomAlgebra.twistBilin μ (α.toLinearMap ^ n))
          (α.toLinearMap ^ (n + 1))
          (HomAlgebra.twistBilinForm B (α.toLinearMap ^ (n + 1))) ∧
      ¬ HomAlgebra.IsMultiplicativeQuadraticHomNovikov
          (HomAlgebra.twistBilin μ (α.toLinearMap ^ n))
          (α.toLinearMap ^ (n + 1))
          (HomAlgebra.twistBilinForm B (α.toLinearMap ^ (n + 1))) := by
  have hnot := HomAlgebra.not_isHomBilinInvariant_twistBilin_swapProdMul_of_even (R := ℂ) hn_even
  exact ⟨HomAlgebra.isMultiplicativeQuadraticHomNovikov_swapProdMul ℂ,
    HomAlgebra.isTwistedSelfAdjoint_dotFormProd_swapEquiv ℂ, hnot,
    fun hQ ↦ hnot hQ.homInvariant, fun hMQ ↦ hnot hMQ.homInvariant⟩

/-- Direct `∃ n > 0` refutation of the `B_{α^{n+1}}` formula on `ℂ × ℂ`: there exists `n > 0`
(namely `n = 2`) for which `(ℂ × ℂ, α^n ∘ μ, α^{n+1}, B_{α^{n+1}})` fails both
`HomAlgebra.IsQuadraticHomNovikov` and `HomAlgebra.IsMultiplicativeQuadraticHomNovikov`. -/
theorem exists_pos_not_quadraticHomNovikov_higherTwist_succ_complex :
    let μ := HomAlgebra.swapProdMul ℂ
    let α := HomAlgebra.swapEquiv ℂ
    let B := HomAlgebra.dotFormProd ℂ
    HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B ∧
      HomAlgebra.IsTwistedSelfAdjoint B α.toLinearMap ∧
      ∃ n > 0,
        ¬ HomAlgebra.IsQuadraticHomNovikov
            (HomAlgebra.twistBilin μ (α.toLinearMap ^ n))
            (α.toLinearMap ^ (n + 1))
            (HomAlgebra.twistBilinForm B (α.toLinearMap ^ (n + 1))) ∧
        ¬ HomAlgebra.IsMultiplicativeQuadraticHomNovikov
            (HomAlgebra.twistBilin μ (α.toLinearMap ^ n))
            (α.toLinearMap ^ (n + 1))
            (HomAlgebra.twistBilinForm B (α.toLinearMap ^ (n + 1))) := by
  obtain ⟨hQ, hadj, _, hnotQ, hnotMQ⟩ :=
    higherTwist_succ_complex_even_counterexample (n := 2) ⟨1, rfl⟩
  exact ⟨hQ, hadj, 2, by decide, hnotQ, hnotMQ⟩

/-- Explicit `n = 2` complex counterexample on `ℂ × ℂ`: all hypotheses of the higher-twist
construction hold, `B_{α^3}((1, 0) ⋆_2 (1, 0), α^3(0, 1)) = 1`, and
`B_{α^3}(α^3(1, 0), (1, 0) ⋆_2 (0, 1)) = 0`, refuting `IsMultiplicativeQuadraticHomNovikov` for
`B_{α^3}` while `B_{α^4}` satisfies `IsMultiplicativeQuadraticHomNovikov`. -/
theorem higherTwist_succ_complex_two_counterexample :
    let μ := HomAlgebra.swapProdMul ℂ
    let α := HomAlgebra.swapEquiv ℂ
    let B := HomAlgebra.dotFormProd ℂ
    let star₂ := HomAlgebra.twistBilin μ (α.toLinearMap ^ 2)
    let B₃ := HomAlgebra.twistBilinForm B (α.toLinearMap ^ 3)
    let B₄ := HomAlgebra.twistBilinForm B (α.toLinearMap ^ 4)
    HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B ∧
      HomAlgebra.IsTwistedSelfAdjoint B α.toLinearMap ∧
      B₃ (star₂ (1, 0) (1, 0)) ((α.toLinearMap ^ 3) (0, 1)) = 1 ∧
      B₃ ((α.toLinearMap ^ 3) (1, 0)) (star₂ (1, 0) (0, 1)) = 0 ∧
      ¬ HomAlgebra.IsMultiplicativeQuadraticHomNovikov star₂ (α.toLinearMap ^ 3) B₃ ∧
      HomAlgebra.IsMultiplicativeQuadraticHomNovikov star₂ (α.toLinearMap ^ 3) B₄ := by
  have heven2 : Even 2 := ⟨1, rfl⟩
  have hpow2 := HomAlgebra.swapEquiv_pow_of_even ℂ heven2
  have hpow3 : (HomAlgebra.swapEquiv ℂ).toLinearMap ^ 3 =
      (HomAlgebra.swapEquiv ℂ).toLinearMap :=
    HomAlgebra.swapEquiv_pow_succ_of_even ℂ heven2
  have hQ := HomAlgebra.isMultiplicativeQuadraticHomNovikov_swapProdMul ℂ
  have hadj := HomAlgebra.isTwistedSelfAdjoint_dotFormProd_swapEquiv ℂ
  refine ⟨hQ, hadj, ?_, ?_, ?_, ?_⟩
  · simp only [hpow2, hpow3, HomAlgebra.twistBilin_id, HomAlgebra.twistBilinForm_apply,
      HomAlgebra.dotFormProd_apply, HomAlgebra.swapProdMul_apply, LinearEquiv.coe_coe,
      HomAlgebra.swapEquiv_apply, mul_one, mul_zero, add_zero]
  · simp only [hpow2, hpow3, HomAlgebra.twistBilin_id, HomAlgebra.twistBilinForm_apply,
      HomAlgebra.dotFormProd_apply, HomAlgebra.swapProdMul_apply, LinearEquiv.coe_coe,
      HomAlgebra.swapEquiv_apply, mul_zero, zero_mul, add_zero]
  · intro hMQ
    exact HomAlgebra.not_isHomBilinInvariant_twistBilin_swapProdMul_of_even (R := ℂ) heven2
      hMQ.homInvariant
  · simpa using quadraticHomNovikov_higherTwist_two_mul_pow hQ hadj 2

/-- Joint intended-domain witness over `ℂ`: on the 12-dimensional complex space
`HomAlgebra.Q6 ℂ × HomAlgebra.Q6 ℂ`, `(q6TwistMul ℂ, q6SwapEquiv ℂ, q6SumForm ℂ)` simultaneously
satisfies `IsMultiplicativeQuadraticHomNovikov`, `IsInvolutiveHomNovikov`, and `B`-self-adjointness
with a non-identity twisting automorphism, a nonzero derived subalgebra
`[HLie(A), HLie(A)] ≠ ⊥`, and `2`-step Hom-Lie nilpotence. -/
theorem complex_noncommutative_quadraticHomNovikov_witness :
    let μ := HomAlgebra.q6TwistMul ℂ
    let α := HomAlgebra.q6SwapEquiv ℂ
    let B := HomAlgebra.q6SumForm ℂ
    HomAlgebra.IsMultiplicativeQuadraticHomNovikov μ α.toLinearMap B ∧
      HomAlgebra.IsInvolutiveHomNovikov μ α.toLinearMap ∧
      HomAlgebra.IsTwistedSelfAdjoint B α.toLinearMap ∧
      α.toLinearMap ≠ LinearMap.id ∧
      HomAlgebra.homLieLowerCentralSeries (HomAlgebra.commBilin μ) 1 ≠ ⊥ ∧
      HomAlgebra.IsStepNilpotentHomLie (HomAlgebra.commBilin μ) 2 := by
  have hQ := HomAlgebra.isMultiplicativeQuadraticHomNovikov_q6TwistMul ℂ
  refine ⟨hQ, HomAlgebra.isInvolutiveHomNovikov_q6TwistMul ℂ,
    HomAlgebra.isTwistedSelfAdjoint_q6SumForm_q6SwapEquiv ℂ,
    HomAlgebra.q6SwapEquiv_toLinearMap_ne_id (R := ℂ), ?_,
    isStepNilpotentHomLie_two_subAdjacentHomLie hQ⟩
  rw [HomAlgebra.homLieLowerCentralSeries_one]
  exact HomAlgebra.derived_commBilin_q6TwistMul_ne_bot (R := ℂ)

end ComplexCounterexampleAndWitness

end Papers.arxiv_1204_6373

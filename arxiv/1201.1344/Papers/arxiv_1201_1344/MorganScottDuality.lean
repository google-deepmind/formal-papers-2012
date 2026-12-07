module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongxuan Luo, "An Invariant of Algebraic
   Curves from the Pascal Theorem", arXiv:1201.1344 (v1), https://arxiv.org/abs/1201.1344.
   Original paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1201_1344.GeneralizedMorganScottSingularity
public import Papers.arxiv_1201_1344.PascalTheorem

/-!
# Projective Duality, Shi's and Du–Shi–Wang Criteria, and Conic Spline-Duality Proof

This module formalizes under standard Lean axioms the affine-to-projective line duality bridge for
Morgan-Scott triangulations, Shi's concurrency criterion (Theorem 5.3), the Du–Shi–Wang conic
criterion and its Pascal-theorem duality equivalence with Shi's criterion (Theorem 5.4), the
spline-duality proof of the conic characteristic number theorem (Theorem 3.2), and concrete
rational-coordinate witnesses on `symmetricMorganScott` and `nonsingularMorganScott`, following
Zhongxuan Luo, *"An Invariant of Algebraic Curves from the Pascal Theorem"* (`arXiv:1201.1344v1`).
The Veronese-matrix cubic duality theory for $S_3^2(\Delta_{MS}^2)$ (Theorem 5.8, Remark 5.9, and
Appendix 5.2) is formalized in `Papers.arxiv_1201_1344.MorganScottCubicDuality`.

## Main declarations

- Affine-to-projective duality bridge: `affineLineVec`, `affineLineProj`, `ptProj`,
  `MorganScottConfig.dualInnerLines`, `MorganScottConfig.dualRayPoint`,
  `MorganScottConfig.primalInnerFigure`,
  `MorganScottConfig.triangleCharacteristicProduct_dualRayPoints`.
- Shi's concurrency criterion (Theorem 5.3):
  `MorganScottConfig.isConcurrent_Aa_Bb_Cc_iff_ratio_eq_one`,
  `MorganScottConfig.finrank_S21_eq_seven_iff_isConcurrent`,
  `MorganScottConfig.finrank_S21_eq_six_iff_not_isConcurrent`.
- Du–Shi–Wang conic criterion and Pascal duality (Theorem 5.4):
  `MorganScottConfig.exists_conic_dualRayPoints_iff_ratio_eq_one`,
  `MorganScottConfig.finrank_S21_eq_seven_iff_exists_conic`,
  `MorganScottConfig.finrank_S21_eq_six_iff_not_exists_conic`,
  `MorganScottConfig.pascalHexagonMeets_dualRayPoint_eq`,
  `MorganScottConfig.isCollinear_pascalHexagonMeets_iff_isConcurrent_Aa_Bb_Cc`,
  `MorganScottConfig.exists_conic_dualRayPoints_iff_isConcurrent_via_pascal`.
- Spline-duality proof of Theorem 3.2:
  `MorganScottConfig.conic_characteristicNumber_eq_one_via_S21`.
- Concrete witnesses: `symmetricMorganScott_isConcurrent`, `symmetricMorganScott_exists_conic`,
  `nonsingularMorganScott_not_isConcurrent`, `nonsingularMorganScott_not_exists_conic`.

## Source correspondence

- Theorem 3.2 (`Invariant_Luo_Final.tex`, lines 332–353):
  `MorganScottConfig.conic_characteristicNumber_eq_one_via_S21`.
- Theorem 5.3 (`Invariant_Luo_Final.tex`, lines 846–850):
  `MorganScottConfig.isConcurrent_Aa_Bb_Cc_iff_ratio_eq_one`,
  `MorganScottConfig.finrank_S21_eq_seven_iff_isConcurrent`,
  `MorganScottConfig.finrank_S21_eq_six_iff_not_isConcurrent`.
- Theorem 5.4 and Pascal duality (`Invariant_Luo_Final.tex`, lines 851–859):
  `MorganScottConfig.exists_conic_dualRayPoints_iff_ratio_eq_one`,
  `MorganScottConfig.finrank_S21_eq_seven_iff_exists_conic`,
  `MorganScottConfig.finrank_S21_eq_six_iff_not_exists_conic`,
  `MorganScottConfig.pascalHexagonMeets_dualRayPoint_eq`,
  `MorganScottConfig.exists_conic_dualRayPoints_iff_isConcurrent_via_pascal`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1201_1344

open Finset MvPolynomial Set SimplexSpline
open scoped LinearAlgebra.Projectivization Matrix

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Affine-to-Projective Line Duality Bridge -/

section AffineProjectiveBridge

/-- Homogeneous line coordinate vector `(α, β, γ)` of an affine functional
`ℓ(x, y) = α x + β y + γ` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def affineLineVec (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) : Fin 3 → ℝ :=
  ![ℓ.linear (EuclideanSpace.single 0 1), ℓ.linear (EuclideanSpace.single 1 1), ℓ 0]

/-- Unfolding equation for `affineLineVec`. -/
theorem affineLineVec_def (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    affineLineVec ℓ =
      ![ℓ.linear (EuclideanSpace.single 0 1), ℓ.linear (EuclideanSpace.single 1 1), ℓ 0] := by
  rfl

/-- `affineLineVec` maps the zero affine functional to `0`. -/
@[simp] theorem affineLineVec_zero :
    affineLineVec (0 : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) = 0 := by
  ext i; fin_cases i <;> simp [affineLineVec_def]

/-- `affineLineVec` is additive. -/
@[simp] theorem affineLineVec_add (ℓ₁ ℓ₂ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    affineLineVec (ℓ₁ + ℓ₂) = affineLineVec ℓ₁ + affineLineVec ℓ₂ := by
  ext i; fin_cases i <;> simp [affineLineVec_def]

/-- `affineLineVec` is homogeneous under scalar multiplication. -/
@[simp] theorem affineLineVec_smul (c : ℝ) (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    affineLineVec (c • ℓ) = c • affineLineVec ℓ := by
  ext i; fin_cases i <;> simp [affineLineVec_def]

/-- Evaluating the dot product of `affineLineVec ℓ` with the homogeneous affine lift
`![p 0, p 1, 1]` recovers `ℓ p`. -/
theorem dotProduct_affineLineVec_affineVec (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    affineLineVec ℓ ⬝ᵥ ![p 0, p 1, 1] = ℓ p := by
  have hℓ : ℓ p = ℓ.linear p + ℓ 0 := by
    simpa [vadd_eq_add] using ℓ.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) p
  rw [affineLineVec_def, hℓ]
  conv_rhs => rw [euclidean2_basis_expand p]
  simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_smul, smul_eq_mul,
    mul_one]
  ring

/-- An affine functional with nonzero linear part has nonzero homogeneous line vector. -/
theorem affineLineVec_ne_zero {ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ} (hℓ : ℓ.linear ≠ 0) :
    affineLineVec ℓ ≠ 0 := by
  intro h
  apply hℓ
  ext x
  rw [euclidean2_basis_expand x, map_add, map_smul, map_smul]
  have h0 : affineLineVec ℓ 0 = 0 := congrFun h 0
  have h1 : affineLineVec ℓ 1 = 0 := congrFun h 1
  simp only [affineLineVec_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  simp [h0, h1]

/-- Projective line (equivalently dual point in $\mathbb{P}^2(\mathbb{R})$) represented by an
affine functional with nonzero linear part. -/
noncomputable def affineLineProj (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0) :
    ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (affineLineVec ℓ) (affineLineVec_ne_zero hℓ)

/-- Unfolding equation for `affineLineProj`. -/
theorem affineLineProj_def (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0) :
    affineLineProj ℓ hℓ = Projectivization.mk ℝ (affineLineVec ℓ) (affineLineVec_ne_zero hℓ) := by
  rfl

/-- Canonical affine-to-projective embedding `p ↦ [p 0 : p 1 : 1]` of `EuclideanSpace ℝ (Fin 2)`
into $\mathbb{P}^2(\mathbb{R})$. -/
noncomputable def ptProj (p : EuclideanSpace ℝ (Fin 2)) : ℙ ℝ (Fin 3 → ℝ) :=
  affineToProj (p 0) (p 1)

/-- Unfolding equation for `ptProj`. -/
theorem ptProj_def (p : EuclideanSpace ℝ (Fin 2)) :
    ptProj p = affineToProj (p 0) (p 1) := by rfl

/-- The affine embedding `ptProj` is injective. -/
theorem ptProj_injective : Function.Injective ptProj := by
  intro p q hpq
  rw [ptProj_def, ptProj_def, affineToProj_eq_iff] at hpq
  ext i; fin_cases i
  · exact hpq.1
  · exact hpq.2

/-- An affine point `p` lies on `dualLine (affineLineProj ℓ hℓ)` iff `ℓ p = 0`. -/
theorem ptProj_mem_dualLine_affineLineProj_iff (p : EuclideanSpace ℝ (Fin 2))
    (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0) :
    ptProj p ∈ dualLine (affineLineProj ℓ hℓ) ↔ ℓ p = 0 := by
  rw [ptProj_def, affineToProj_def, affineLineProj_def, mk_mem_dualLine_mk_iff,
    dotProduct_affineLineVec_affineVec]

/-- Coordinate form of `ptProj_mem_dualLine_affineLineProj_iff` for `affineToProj x y`. -/
theorem affineToProj_mem_dualLine_affineLineProj_iff (x y : ℝ)
    (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0) :
    affineToProj x y ∈ dualLine (affineLineProj ℓ hℓ) ↔ ℓ (WithLp.toLp 2 ![x, y]) = 0 := by
  simpa [ptProj_def] using
    ptProj_mem_dualLine_affineLineProj_iff (WithLp.toLp 2 ![x, y]) ℓ hℓ

/-- The projective line of `lineFunctional p q` coincides with `joinLine` of `ptProj p` and
`ptProj q`. -/
theorem affineLineProj_lineFunctional {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    affineLineProj (lineFunctional p q) (lineFunctional_linear_ne_zero hpq) =
      joinLine (ptProj_injective.ne hpq) := by
  refine eq_joinLine_of_mem (ptProj_injective.ne hpq) ?_ ?_
  · rw [ptProj_mem_dualLine_affineLineProj_iff, lineFunctional_apply]
    exact signedArea_self_outer p q
  · rw [ptProj_mem_dualLine_affineLineProj_iff, lineFunctional_apply]
    exact signedArea_self_right p q

/-- Bivariate polynomial `affineToMvPoly ℓ` expressed via `affineLineVec ℓ`. -/
theorem affineToMvPoly_eq_affineLineVec (ℓ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ) :
    affineToMvPoly ℓ =
      MvPolynomial.C (affineLineVec ℓ 0) * MvPolynomial.X 0 +
      MvPolynomial.C (affineLineVec ℓ 1) * MvPolynomial.X 1 +
      MvPolynomial.C (affineLineVec ℓ 2) := by
  rw [affineToMvPoly_def, affineLineVec_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

end AffineProjectiveBridge

/-! ### 2. Projective Duality for `MorganScottConfig` and Theorem 5.3 (Shi 1991) -/

section ClassicalDualityAndShi

namespace MorganScottConfig

variable (Δ : MorganScottConfig)

/-- Nonzero linear part of the inner edge functional `Δ.u`. -/
theorem u_linear_ne_zero : Δ.u.linear ≠ 0 :=
  line_ne_zero_of_signedArea (by rw [signedArea_cycle]; exact Δ.habc.ne')

/-- Nonzero linear part of the inner edge functional `Δ.v`. -/
theorem v_linear_ne_zero : Δ.v.linear ≠ 0 :=
  line_ne_zero_of_signedArea (by rw [signedArea_cycle, signedArea_cycle]; exact Δ.habc.ne')

/-- Nonzero linear part of the inner edge functional `Δ.w`. -/
theorem w_linear_ne_zero : Δ.w.linear ≠ 0 :=
  line_ne_zero_of_signedArea Δ.habc.ne'

/-- Nonzero linear parts of the six outer ray functionals `Δ.l₁ .. Δ.l₆`. -/
theorem l₁_linear_ne_zero : Δ.l₁.linear ≠ 0 := line_ne_zero_of_signedArea Δ.hcAa
/-- Nonzero linear part of `Δ.l₂`. -/
theorem l₂_linear_ne_zero : Δ.l₂.linear ≠ 0 := line_ne_zero_of_signedArea Δ.hcBb
/-- Nonzero linear part of `Δ.l₃`. -/
theorem l₃_linear_ne_zero : Δ.l₃.linear ≠ 0 := line_ne_zero_of_signedArea Δ.haBb
/-- Nonzero linear part of `Δ.l₄`. -/
theorem l₄_linear_ne_zero : Δ.l₄.linear ≠ 0 := line_ne_zero_of_signedArea Δ.haCc
/-- Nonzero linear part of `Δ.l₅`. -/
theorem l₅_linear_ne_zero : Δ.l₅.linear ≠ 0 := line_ne_zero_of_signedArea Δ.hbCc
/-- Nonzero linear part of `Δ.l₆`. -/
theorem l₆_linear_ne_zero : Δ.l₆.linear ≠ 0 := line_ne_zero_of_signedArea Δ.hbAa

/-- Distinctness of outer vertex `A` and inner vertex `a`. -/
theorem A_ne_a : Δ.A ≠ Δ.a := by
  intro h; have := Δ.hABa; rw [h, signedArea_self_outer] at this; exact lt_irrefl 0 this

/-- Distinctness of outer vertex `B` and inner vertex `b`. -/
theorem B_ne_b : Δ.B ≠ Δ.b := Δ.rot.A_ne_a

/-- Distinctness of outer vertex `C` and inner vertex `c`. -/
theorem C_ne_c : Δ.C ≠ Δ.c := Δ.rot.rot.A_ne_a

/-- The three inner triangle edges `u, v, w` as projective dual points/lines in
$\mathbb{P}^2(\mathbb{R})$. -/
noncomputable def dualInnerLines : Fin 3 → ℙ ℝ (Fin 3 → ℝ) :=
  ![affineLineProj Δ.u Δ.u_linear_ne_zero,
    affineLineProj Δ.v Δ.v_linear_ne_zero,
    affineLineProj Δ.w Δ.w_linear_ne_zero]

/-- Unfolding equation for `MorganScottConfig.dualInnerLines`. -/
theorem dualInnerLines_def :
    Δ.dualInnerLines =
      ![affineLineProj Δ.u Δ.u_linear_ne_zero,
        affineLineProj Δ.v Δ.v_linear_ne_zero,
        affineLineProj Δ.w Δ.w_linear_ne_zero] := by rfl

/-- The homogeneous line vectors of `Δ.u, Δ.v, Δ.w` are linearly independent in `ℝ³`. -/
theorem linearIndependent_dualInnerLineVecs :
    LinearIndependent ℝ ![affineLineVec Δ.u, affineLineVec Δ.v, affineLineVec Δ.w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have eval_at (p : Pt) :
      g 0 * Δ.u p + g 1 * Δ.v p + g 2 * Δ.w p = 0 := by
    have hdot : (∑ i : Fin 3, g i • ![affineLineVec Δ.u, affineLineVec Δ.v, affineLineVec Δ.w] i) ⬝ᵥ
        ![p 0, p 1, 1] = 0 := by rw [hg, zero_dotProduct]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dotProduct_affineLineVec_affineVec] at hdot
    exact hdot
  have hg0 : g 0 = 0 := by
    have h := eval_at Δ.a; rw [Δ.v_a, Δ.w_a, mul_zero, mul_zero, add_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right Δ.u_a
  have hg1 : g 1 = 0 := by
    have h := eval_at Δ.b; rw [Δ.u_b, Δ.w_b, mul_zero, mul_zero, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right Δ.v_b
  have hg2 : g 2 = 0 := by
    have h := eval_at Δ.c; rw [Δ.u_c, Δ.v_c, mul_zero, mul_zero, add_zero, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_right Δ.w_c
  intro i; fin_cases i
  · exact hg0
  · exact hg1
  · exact hg2

private lemma dualInnerLineVecs_det_ne_zero :
    (Matrix.of ![affineLineVec Δ.u, affineLineVec Δ.v, affineLineVec Δ.w]).det ≠ 0 := by
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![affineLineVec Δ.u, affineLineVec Δ.v, affineLineVec Δ.w]
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    (Matrix.of ![![Δ.a 0, Δ.a 1, 1], ![Δ.b 0, Δ.b 1, 1], ![Δ.c 0, Δ.c 1, 1]])ᵀ
  have hdot (ℓ : Pt →ᵃ[ℝ] ℝ) (p : Pt) :
      affineLineVec ℓ 0 * p 0 + affineLineVec ℓ 1 * p 1 + affineLineVec ℓ 2 = ℓ p := by
    simpa [dotProduct, Fin.sum_univ_three] using dotProduct_affineLineVec_affineVec ℓ p
  have hUV : U * V = Matrix.diagonal ![Δ.u Δ.a, Δ.v Δ.b, Δ.w Δ.c] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, V, Matrix.mul_apply, Fin.sum_univ_three, hdot,
        Δ.v_a, Δ.w_a, Δ.u_b, Δ.w_b, Δ.u_c, Δ.v_c]
  have hdet : (U * V).det ≠ 0 := by
    rw [hUV, Matrix.det_diagonal]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact mul_ne_zero (mul_ne_zero Δ.u_a Δ.v_b) Δ.w_c
  rw [Matrix.det_mul] at hdet
  exact left_ne_zero_of_mul hdet

/-- The three inner edge lines `u, v, w` are non-concurrent in $\mathbb{P}^2(\mathbb{R})$. -/
theorem not_isConcurrent_dualInnerLines :
    ¬ IsConcurrent ({Δ.dualInnerLines 0, Δ.dualInnerLines 1, Δ.dualInnerLines 2} :
      Set (ℙ ℝ (Fin 3 → ℝ))) := by
  rw [← isCollinear_triple_iff_isConcurrent_triple, dualInnerLines_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, affineLineProj_def]
  rw [isCollinear_triple_mk_iff]
  exact Δ.dualInnerLineVecs_det_ne_zero

/-- The three inner vertices `c, a, b` (dual lines of the dual triangle) are non-concurrent in
$\mathbb{P}^2(\mathbb{R})$. -/
theorem not_isConcurrent_innerPts :
    ¬ IsConcurrent ({ptProj Δ.c, ptProj Δ.a, ptProj Δ.b} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  rw [← isCollinear_triple_iff_isConcurrent_triple, ptProj_def, ptProj_def, ptProj_def,
    affineToProj_def, affineToProj_def, affineToProj_def, isCollinear_triple_mk_iff]
  have hdet :
      (Matrix.of ![![Δ.c 0, Δ.c 1, 1], ![Δ.a 0, Δ.a 1, 1], ![Δ.b 0, Δ.b 1, 1]]).det =
        2 * signedArea Δ.a Δ.b Δ.c := by
    rw [Matrix.det_fin_three, signedArea_def]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [hdet]
  exact mul_ne_zero two_ne_zero Δ.habc.ne'

/-- Homogeneous dual vectors `(α_i, β_i, γ_i)` of the six rays `l₁ .. l₆`. -/
noncomputable def dualRayVec : Fin 6 → (Fin 3 → ℝ)
  | 0 => affineLineVec Δ.l₁
  | 1 => affineLineVec Δ.l₂
  | 2 => affineLineVec Δ.l₃
  | 3 => affineLineVec Δ.l₄
  | 4 => affineLineVec Δ.l₅
  | 5 => affineLineVec Δ.l₆

/-- Unfolding equation for `MorganScottConfig.dualRayVec`. -/
theorem dualRayVec_def :
    Δ.dualRayVec =
      ![affineLineVec Δ.l₁, affineLineVec Δ.l₂, affineLineVec Δ.l₃,
        affineLineVec Δ.l₄, affineLineVec Δ.l₅, affineLineVec Δ.l₆] := by
  ext i j; fin_cases i <;> rfl

/-- Each `Δ.dualRayVec i` is nonzero. -/
theorem dualRayVec_ne_zero (i : Fin 6) : Δ.dualRayVec i ≠ 0 := by
  fin_cases i
  · exact affineLineVec_ne_zero Δ.l₁_linear_ne_zero
  · exact affineLineVec_ne_zero Δ.l₂_linear_ne_zero
  · exact affineLineVec_ne_zero Δ.l₃_linear_ne_zero
  · exact affineLineVec_ne_zero Δ.l₄_linear_ne_zero
  · exact affineLineVec_ne_zero Δ.l₅_linear_ne_zero
  · exact affineLineVec_ne_zero Δ.l₆_linear_ne_zero

/-- The six dual ray points `[(α_i, β_i, γ_i)] ∈ ℙ²(ℝ)` corresponding to `l₁ .. l₆`. -/
noncomputable def dualRayPoint (i : Fin 6) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (Δ.dualRayVec i) (Δ.dualRayVec_ne_zero i)

/-- Unfolding equation for `MorganScottConfig.dualRayPoint`. -/
theorem dualRayPoint_def (i : Fin 6) :
    Δ.dualRayPoint i = Projectivization.mk ℝ (Δ.dualRayVec i) (Δ.dualRayVec_ne_zero i) := by rfl

/-- Exact dual-line incidences of the six dual ray points on the dual triangle sides
`ptProj Δ.c`, `ptProj Δ.a`, `ptProj Δ.b`. -/
theorem dualRayPoint_mem_dualLine :
    Δ.dualRayPoint 0 ∈ dualLine (ptProj Δ.c) ∧ Δ.dualRayPoint 1 ∈ dualLine (ptProj Δ.c) ∧
    Δ.dualRayPoint 2 ∈ dualLine (ptProj Δ.a) ∧ Δ.dualRayPoint 3 ∈ dualLine (ptProj Δ.a) ∧
    Δ.dualRayPoint 4 ∈ dualLine (ptProj Δ.b) ∧ Δ.dualRayPoint 5 ∈ dualLine (ptProj Δ.b) := by
  have hmem (ℓ : Pt →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0) (p : Pt) (hp : ℓ p = 0) :
      Projectivization.mk ℝ (affineLineVec ℓ) (affineLineVec_ne_zero hℓ) ∈ dualLine (ptProj p) := by
    rw [mem_dualLine_comm]; exact (ptProj_mem_dualLine_affineLineProj_iff p ℓ hℓ).mpr hp
  refine ⟨hmem Δ.l₁ Δ.l₁_linear_ne_zero Δ.c (signedArea_self_outer _ _),
    hmem Δ.l₂ Δ.l₂_linear_ne_zero Δ.c (signedArea_self_outer _ _),
    hmem Δ.l₃ Δ.l₃_linear_ne_zero Δ.a (signedArea_self_outer _ _),
    hmem Δ.l₄ Δ.l₄_linear_ne_zero Δ.a (signedArea_self_outer _ _),
    hmem Δ.l₅ Δ.l₅_linear_ne_zero Δ.b (signedArea_self_outer _ _),
    hmem Δ.l₆ Δ.l₆_linear_ne_zero Δ.b (signedArea_self_outer _ _)⟩

/-- The primal inner-vertex and outer-ray planar figure of `Δ`: points are the three inner
vertices `c, a, b` and lines are the six rays `l₁ .. l₆`. -/
noncomputable def primalInnerFigure : PlanarFigure ℝ where
  points := {ptProj Δ.c, ptProj Δ.a, ptProj Δ.b}
  lines := Set.range Δ.dualRayPoint

/-- Unfolding equation for `MorganScottConfig.primalInnerFigure`. -/
theorem primalInnerFigure_def :
    Δ.primalInnerFigure =
      ⟨{ptProj Δ.c, ptProj Δ.a, ptProj Δ.b}, Set.range Δ.dualRayPoint⟩ := by rfl

/-- The projective dual of `Δ.primalInnerFigure` has points `Set.range Δ.dualRayPoint` and lines
`{ptProj Δ.c, ptProj Δ.a, ptProj Δ.b}`. -/
theorem primalInnerFigure_dual :
    Δ.primalInnerFigure.dual.points = Set.range Δ.dualRayPoint ∧
      Δ.primalInnerFigure.dual.lines = {ptProj Δ.c, ptProj Δ.a, ptProj Δ.b} := by
  exact ⟨PlanarFigure.dual_points _, PlanarFigure.dual_lines _⟩

/-- Incidence in the dual figure `Δ.primalInnerFigure.dual` coincides with primal point-on-ray
incidence via `PlanarFigure.incident_dual_iff`. -/
theorem primalInnerFigure_dual_incident (i : Fin 6) (p : EuclideanSpace ℝ (Fin 2))
    (hp : ptProj p ∈ ({ptProj Δ.c, ptProj Δ.a, ptProj Δ.b} : Set (ℙ ℝ (Fin 3 → ℝ)))) :
    Δ.primalInnerFigure.dual.Incident (Δ.dualRayPoint i) (ptProj p) ↔
      Δ.dualRayPoint i ∈ dualLine (ptProj p) := by
  rw [PlanarFigure.incident_dual_iff, PlanarFigure.incident_iff, mem_dualLine_comm]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hp, Set.mem_range_self i, h⟩⟩

/-- The meet points of the dual triangle `(ptProj Δ.c, ptProj Δ.a, ptProj Δ.b)` are the three
inner edge dual points `affineLineProj Δ.u`, `affineLineProj Δ.v`, `affineLineProj Δ.w`. -/
theorem dualTriangle_meetPoints :
    let hne := pairwise_ne_of_not_isConcurrent Δ.not_isConcurrent_innerPts
    meetPoint hne.2.2 = Δ.dualInnerLines 0 ∧
    meetPoint hne.1 = Δ.dualInnerLines 1 ∧
    meetPoint hne.2.1 = Δ.dualInnerLines 2 := by
  intro hne
  refine ⟨(eq_meetPoint_of_mem hne.2.2 ?_ ?_).symm,
    (eq_meetPoint_of_mem hne.1 ?_ ?_).symm,
    (eq_meetPoint_of_mem hne.2.1 ?_ ?_).symm⟩
  · rw [dualInnerLines_def, mem_dualLine_comm]
    simpa [Matrix.cons_val_zero] using
      (ptProj_mem_dualLine_affineLineProj_iff Δ.b Δ.u Δ.u_linear_ne_zero).mpr Δ.u_b
  · rw [dualInnerLines_def, mem_dualLine_comm]
    simpa [Matrix.cons_val_zero] using
      (ptProj_mem_dualLine_affineLineProj_iff Δ.c Δ.u Δ.u_linear_ne_zero).mpr Δ.u_c
  · rw [dualInnerLines_def, mem_dualLine_comm]
    simpa [Matrix.cons_val_one] using
      (ptProj_mem_dualLine_affineLineProj_iff Δ.c Δ.v Δ.v_linear_ne_zero).mpr Δ.v_c
  · rw [dualInnerLines_def, mem_dualLine_comm]
    simpa [Matrix.cons_val_one] using
      (ptProj_mem_dualLine_affineLineProj_iff Δ.a Δ.v Δ.v_linear_ne_zero).mpr Δ.v_a
  · rw [dualInnerLines_def, mem_dualLine_comm]
    simpa [Matrix.cons_val_two] using
      (ptProj_mem_dualLine_affineLineProj_iff Δ.a Δ.w Δ.w_linear_ne_zero).mpr Δ.w_a
  · rw [dualInnerLines_def, mem_dualLine_comm]
    simpa [Matrix.cons_val_two] using
      (ptProj_mem_dualLine_affineLineProj_iff Δ.b Δ.w Δ.w_linear_ne_zero).mpr Δ.w_b

/-- Exact coordinate ratios of the six dual ray points with respect to `(affineLineVec Δ.u,
affineLineVec Δ.v, affineLineVec Δ.w)`. -/
theorem coordRatio_dualRayPoint :
    coordRatio (affineLineVec Δ.u) (affineLineVec Δ.v) (Δ.dualRayPoint 0) = Δ.b₁ / Δ.a₁ ∧
    coordRatio (affineLineVec Δ.u) (affineLineVec Δ.v) (Δ.dualRayPoint 1) = Δ.b₂ / Δ.a₂ ∧
    coordRatio (affineLineVec Δ.v) (affineLineVec Δ.w) (Δ.dualRayPoint 2) = Δ.b₃ / Δ.a₃ ∧
    coordRatio (affineLineVec Δ.v) (affineLineVec Δ.w) (Δ.dualRayPoint 3) = Δ.b₄ / Δ.a₄ ∧
    coordRatio (affineLineVec Δ.w) (affineLineVec Δ.u) (Δ.dualRayPoint 4) = Δ.b₅ / Δ.a₅ ∧
    coordRatio (affineLineVec Δ.w) (affineLineVec Δ.u) (Δ.dualRayPoint 5) = Δ.b₆ / Δ.a₆ := by
  have hne := pairwise_ne_of_not_isConcurrent Δ.not_isConcurrent_dualInnerLines
  have huv : Projectivization.mk ℝ (affineLineVec Δ.u) (affineLineVec_ne_zero Δ.u_linear_ne_zero) ≠
      Projectivization.mk ℝ (affineLineVec Δ.v) (affineLineVec_ne_zero Δ.v_linear_ne_zero) :=
    hne.1
  have hvw : Projectivization.mk ℝ (affineLineVec Δ.v) (affineLineVec_ne_zero Δ.v_linear_ne_zero) ≠
      Projectivization.mk ℝ (affineLineVec Δ.w) (affineLineVec_ne_zero Δ.w_linear_ne_zero) :=
    hne.2.1
  have hwu : Projectivization.mk ℝ (affineLineVec Δ.w) (affineLineVec_ne_zero Δ.w_linear_ne_zero) ≠
      Projectivization.mk ℝ (affineLineVec Δ.u) (affineLineVec_ne_zero Δ.u_linear_ne_zero) :=
    hne.2.2
  have hmk {p q : Fin 3 → ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
      (hpq : Projectivization.mk ℝ p hp ≠ Projectivization.mk ℝ q hq)
      {v : Fin 3 → ℝ} (hv : v ≠ 0) {α β : ℝ} (heq : v = α • p + β • q) :
      coordRatio p q (Projectivization.mk ℝ v hv) = β / α := by
    subst heq; exact coordRatio_mk hp hq hpq α β hv
  refine ⟨hmk _ _ huv (Δ.dualRayVec_ne_zero 0) (by simp [dualRayVec, Δ.l₁_eq]),
    hmk _ _ huv (Δ.dualRayVec_ne_zero 1) (by simp [dualRayVec, Δ.l₂_eq]),
    hmk _ _ hvw (Δ.dualRayVec_ne_zero 2) (by simp [dualRayVec, Δ.l₃_eq]),
    hmk _ _ hvw (Δ.dualRayVec_ne_zero 3) (by simp [dualRayVec, Δ.l₄_eq]),
    hmk _ _ hwu (Δ.dualRayVec_ne_zero 4) (by simp [dualRayVec, Δ.l₅_eq]),
    hmk _ _ hwu (Δ.dualRayVec_ne_zero 5) (by simp [dualRayVec, Δ.l₆_eq])⟩

/-- The `triangleCharacteristicProduct` of the six dual ray points on the dual triangle
`(ptProj Δ.c, ptProj Δ.a, ptProj Δ.b)` equals the Morgan-Scott ratio product
`((b₁ * b₂) / (a₁ * a₂)) * ((b₃ * b₄) / (a₃ * a₄)) * ((b₅ * b₆) / (a₅ * a₆))`. -/
theorem triangleCharacteristicProduct_dualRayPoints :
    triangleCharacteristicProduct Δ.not_isConcurrent_innerPts
      ![Δ.dualRayPoint 0, Δ.dualRayPoint 1]
      ![Δ.dualRayPoint 2, Δ.dualRayPoint 3]
      ![Δ.dualRayPoint 4, Δ.dualRayPoint 5] =
    ((Δ.b₁ * Δ.b₂) / (Δ.a₁ * Δ.a₂)) * ((Δ.b₃ * Δ.b₄) / (Δ.a₃ * Δ.a₄)) *
      ((Δ.b₅ * Δ.b₆) / (Δ.a₅ * Δ.a₆)) := by
  have hm := Δ.dualTriangle_meetPoints
  have hu_mem : affineLineVec Δ.u ∈
      (meetPoint (pairwise_ne_of_not_isConcurrent Δ.not_isConcurrent_innerPts).2.2).submodule := by
    rw [hm.1, dualInnerLines_def]; simp [affineLineProj_def, Projectivization.submodule_mk]
  have hv_mem : affineLineVec Δ.v ∈
      (meetPoint (pairwise_ne_of_not_isConcurrent Δ.not_isConcurrent_innerPts).1).submodule := by
    rw [hm.2.1, dualInnerLines_def]; simp [affineLineProj_def, Projectivization.submodule_mk]
  have hw_mem : affineLineVec Δ.w ∈
      (meetPoint (pairwise_ne_of_not_isConcurrent Δ.not_isConcurrent_innerPts).2.1).submodule := by
    rw [hm.2.2, dualInnerLines_def]; simp [affineLineProj_def, Projectivization.submodule_mk]
  have hinc := Δ.dualRayPoint_mem_dualLine
  have hne := pairwise_ne_of_not_isConcurrent Δ.not_isConcurrent_dualInnerLines
  have huv : Projectivization.mk ℝ (affineLineVec Δ.u) (affineLineVec_ne_zero Δ.u_linear_ne_zero) ≠
      Projectivization.mk ℝ (affineLineVec Δ.v) (affineLineVec_ne_zero Δ.v_linear_ne_zero) :=
    hne.1
  have hvw : Projectivization.mk ℝ (affineLineVec Δ.v) (affineLineVec_ne_zero Δ.v_linear_ne_zero) ≠
      Projectivization.mk ℝ (affineLineVec Δ.w) (affineLineVec_ne_zero Δ.w_linear_ne_zero) :=
    hne.2.1
  have hwu : Projectivization.mk ℝ (affineLineVec Δ.w) (affineLineVec_ne_zero Δ.w_linear_ne_zero) ≠
      Projectivization.mk ℝ (affineLineVec Δ.u) (affineLineVec_ne_zero Δ.u_linear_ne_zero) :=
    hne.2.2
  have hoff {p q : Fin 3 → ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
      (hpq : Projectivization.mk ℝ p hp ≠ Projectivization.mk ℝ q hq)
      {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {r : Fin 3 → ℝ} (hr : r ≠ 0)
      (heq : r = a • p + b • q) :
      Projectivization.mk ℝ r hr ≠ Projectivization.mk ℝ p hp ∧
      Projectivization.mk ℝ r hr ≠ Projectivization.mk ℝ q hq := by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ hr hp).mp h
      apply hpq; rw [eq_comm, Projectivization.mk_eq_mk_iff']
      refine ⟨(t - a) * b⁻¹, ?_⟩
      ext j; have := congrFun ht j
      simp only [heq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hb]; linarith
    · obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ hr hq).mp h
      apply hpq; rw [Projectivization.mk_eq_mk_iff']
      refine ⟨(t - b) * a⁻¹, ?_⟩
      ext j; have := congrFun ht j
      simp only [heq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp [ha]; linarith
  have h0 := hoff _ _ huv Δ.a₁_ne_zero Δ.b₁_ne_zero (Δ.dualRayVec_ne_zero 0)
    (by simp [dualRayVec, Δ.l₁_eq])
  have h1 := hoff _ _ huv Δ.a₂_ne_zero Δ.b₂_ne_zero (Δ.dualRayVec_ne_zero 1)
    (by simp [dualRayVec, Δ.l₂_eq])
  have h2 := hoff _ _ hvw Δ.a₃_ne_zero Δ.b₃_ne_zero (Δ.dualRayVec_ne_zero 2)
    (by simp [dualRayVec, Δ.l₃_eq])
  have h3 := hoff _ _ hvw Δ.a₄_ne_zero Δ.b₄_ne_zero (Δ.dualRayVec_ne_zero 3)
    (by simp [dualRayVec, Δ.l₄_eq])
  have h4 := hoff _ _ hwu Δ.a₅_ne_zero Δ.b₅_ne_zero (Δ.dualRayVec_ne_zero 4)
    (by simp [dualRayVec, Δ.l₅_eq])
  have h5 := hoff _ _ hwu Δ.a₆_ne_zero Δ.b₆_ne_zero (Δ.dualRayVec_ne_zero 5)
    (by simp [dualRayVec, Δ.l₆_eq])
  have hm0 := hm.1; have hm1 := hm.2.1; have hm2 := hm.2.2
  simp only [dualInnerLines_def, affineLineProj_def] at hm0 hm1 hm2
  rw [← triangleCharacteristicProduct_eq_of_reps Δ.not_isConcurrent_innerPts
      (affineLineVec_ne_zero Δ.u_linear_ne_zero)
      (affineLineVec_ne_zero Δ.v_linear_ne_zero)
      (affineLineVec_ne_zero Δ.w_linear_ne_zero) hu_mem hv_mem hw_mem
      (fun i ↦ by fin_cases i <;> [exact hinc.1; exact hinc.2.1])
      (fun i ↦ by fin_cases i <;> [exact hinc.2.2.1; exact hinc.2.2.2.1])
      (fun i ↦ by fin_cases i <;> [exact hinc.2.2.2.2.1; exact hinc.2.2.2.2.2])
      (fun i ↦ by fin_cases i <;> [exact hm0 ▸ h0.1; exact hm0 ▸ h1.1])
      (fun i ↦ by fin_cases i <;> [exact hm1 ▸ h0.2; exact hm1 ▸ h1.2])
      (fun i ↦ by fin_cases i <;> [exact hm1 ▸ h2.1; exact hm1 ▸ h3.1])
      (fun i ↦ by fin_cases i <;> [exact hm2 ▸ h2.2; exact hm2 ▸ h3.2])
      (fun i ↦ by fin_cases i <;> [exact hm2 ▸ h4.1; exact hm2 ▸ h5.1])
      (fun i ↦ by fin_cases i <;> [exact hm0 ▸ h4.2; exact hm0 ▸ h5.2])]
  have hr := Δ.coordRatio_dualRayPoint
  simp only [characteristicRatio_def, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2]
  ring

private lemma sa_swap_outer (p q r : Pt) : signedArea p q r = -signedArea r q p := by
  rw [signedArea_def, signedArea_def]; ring

private lemma a₆_eq_neg_b₁ : Δ.a₆ = -Δ.b₁ := by
  rw [a₆_def, b₁_def, ← neg_div, sa_swap_outer]

private lemma a₂_eq_neg_b₃ : Δ.a₂ = -Δ.b₃ := by
  rw [a₂_def, b₃_def, ← neg_div, sa_swap_outer]

private lemma a₄_eq_neg_b₅ : Δ.a₄ = -Δ.b₅ := by
  rw [a₄_def, b₅_def, ← neg_div, sa_swap_outer]

private lemma u_apply (x : Pt) : Δ.u x = signedArea Δ.b Δ.c x := lineFunctional_apply _ _ _
private lemma v_apply (x : Pt) : Δ.v x = signedArea Δ.c Δ.a x := lineFunctional_apply _ _ _
private lemma w_apply (x : Pt) : Δ.w x = signedArea Δ.a Δ.b x := lineFunctional_apply _ _ _
private lemma l₁_apply (x : Pt) : Δ.l₁ x = signedArea Δ.c Δ.A x := lineFunctional_apply _ _ _
private lemma l₂_apply (x : Pt) : Δ.l₂ x = signedArea Δ.c Δ.B x := lineFunctional_apply _ _ _
private lemma l₃_apply (x : Pt) : Δ.l₃ x = signedArea Δ.a Δ.B x := lineFunctional_apply _ _ _
private lemma l₄_apply (x : Pt) : Δ.l₄ x = signedArea Δ.a Δ.C x := lineFunctional_apply _ _ _
private lemma l₅_apply (x : Pt) : Δ.l₅ x = signedArea Δ.b Δ.C x := lineFunctional_apply _ _ _
private lemma l₆_apply (x : Pt) : Δ.l₆ x = signedArea Δ.b Δ.A x := lineFunctional_apply _ _ _

private lemma joinLine_Aa_eq :
    joinLine (ptProj_injective.ne Δ.A_ne_a) =
      Projectivization.mk ℝ (Δ.b₆ • affineLineVec Δ.v + Δ.a₁ • affineLineVec Δ.w) (by
        intro h
        have hli := Δ.linearIndependent_dualInnerLineVecs
        rw [Fintype.linearIndependent_iff] at hli
        have h0 := hli ![0, Δ.b₆, Δ.a₁] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_smul, zero_add]
          exact h) 1
        exact Δ.b₆_ne_zero h0) := by
  refine (eq_joinLine_of_mem (ptProj_injective.ne Δ.A_ne_a) ?_ ?_).symm
  · rw [ptProj_def, affineToProj_def, mk_mem_dualLine_mk_iff]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_affineLineVec_affineVec]
    have hvA : Δ.v Δ.A = -(signedArea Δ.a Δ.b Δ.c * Δ.a₁) := by
      rw [Δ.v_apply, a₁_def, mul_div_cancel₀ _ Δ.habc.ne', signedArea_swap]
    have hwA : Δ.w Δ.A = signedArea Δ.a Δ.b Δ.c * Δ.b₆ := by
      rw [Δ.w_apply, b₆_def, mul_div_cancel₀ _ Δ.habc.ne', signedArea_cycle,
        signedArea_cycle]
    rw [hvA, hwA]; ring
  · rw [ptProj_def, affineToProj_def, mk_mem_dualLine_mk_iff]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_affineLineVec_affineVec,
      Δ.v_a, Δ.w_a, mul_zero, add_zero]

private lemma joinLine_Bb_eq :
    joinLine (ptProj_injective.ne Δ.B_ne_b) =
      Projectivization.mk ℝ (Δ.a₃ • affineLineVec Δ.u + Δ.b₂ • affineLineVec Δ.w) (by
        intro h
        have hli := Δ.linearIndependent_dualInnerLineVecs
        rw [Fintype.linearIndependent_iff] at hli
        have h0 := hli ![Δ.a₃, 0, Δ.b₂] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_smul, add_zero]
          exact h) 0
        exact Δ.a₃_ne_zero h0) := by
  refine (eq_joinLine_of_mem (ptProj_injective.ne Δ.B_ne_b) ?_ ?_).symm
  · rw [ptProj_def, affineToProj_def, mk_mem_dualLine_mk_iff]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_affineLineVec_affineVec]
    have huB : Δ.u Δ.B = signedArea Δ.a Δ.b Δ.c * Δ.b₂ := by
      rw [Δ.u_apply, b₂_def, mul_div_cancel₀ _ Δ.habc.ne', signedArea_cycle,
        signedArea_cycle]
    have hwB : Δ.w Δ.B = -(signedArea Δ.a Δ.b Δ.c * Δ.a₃) := by
      rw [Δ.w_apply, a₃_def, mul_div_cancel₀ _ Δ.habc.ne', signedArea_swap]
    rw [huB, hwB]; ring
  · rw [ptProj_def, affineToProj_def, mk_mem_dualLine_mk_iff]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_affineLineVec_affineVec,
      Δ.u_b, Δ.w_b, mul_zero, add_zero]

private lemma joinLine_Cc_eq :
    joinLine (ptProj_injective.ne Δ.C_ne_c) =
      Projectivization.mk ℝ (Δ.b₄ • affineLineVec Δ.u + Δ.a₅ • affineLineVec Δ.v) (by
        intro h
        have hli := Δ.linearIndependent_dualInnerLineVecs
        rw [Fintype.linearIndependent_iff] at hli
        have h0 := hli ![Δ.b₄, Δ.a₅, 0] (by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_smul, add_zero]
          exact h) 0
        exact Δ.b₄_ne_zero h0) := by
  refine (eq_joinLine_of_mem (ptProj_injective.ne Δ.C_ne_c) ?_ ?_).symm
  · rw [ptProj_def, affineToProj_def, mk_mem_dualLine_mk_iff]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_affineLineVec_affineVec]
    have huC : Δ.u Δ.C = -(signedArea Δ.a Δ.b Δ.c * Δ.a₅) := by
      rw [Δ.u_apply, a₅_def, mul_div_cancel₀ _ Δ.habc.ne', signedArea_swap]
    have hvC : Δ.v Δ.C = signedArea Δ.a Δ.b Δ.c * Δ.b₄ := by
      rw [Δ.v_apply, b₄_def, mul_div_cancel₀ _ Δ.habc.ne', signedArea_cycle,
        signedArea_cycle]
    rw [huC, hvC]; ring
  · rw [ptProj_def, affineToProj_def, mk_mem_dualLine_mk_iff]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_affineLineVec_affineVec,
      Δ.u_c, Δ.v_c, mul_zero, add_zero]

/-- **Algebraic equivalence for Shi's concurrency condition**: the three lines `Aa`, `Bb`, `Cc` are
concurrent in $\mathbb{P}^2(\mathbb{R})$ if and only if the Morgan-Scott characteristic ratio
product equals `1`. -/
theorem isConcurrent_Aa_Bb_Cc_iff_ratio_eq_one :
    IsConcurrent ({joinLine (ptProj_injective.ne Δ.A_ne_a),
      joinLine (ptProj_injective.ne Δ.B_ne_b),
      joinLine (ptProj_injective.ne Δ.C_ne_c)} : Set (ℙ ℝ (Fin 3 → ℝ))) ↔
    ((Δ.b₁ * Δ.b₂) / (Δ.a₁ * Δ.a₂)) * ((Δ.b₃ * Δ.b₄) / (Δ.a₃ * Δ.a₄)) *
      ((Δ.b₅ * Δ.b₆) / (Δ.a₅ * Δ.a₆)) = 1 := by
  rw [← isCollinear_triple_iff_isConcurrent_triple,
    Δ.joinLine_Aa_eq, Δ.joinLine_Bb_eq, Δ.joinLine_Cc_eq, isCollinear_triple_mk_iff]
  let C : Matrix (Fin 3) (Fin 3) ℝ := ![![0, Δ.b₆, Δ.a₁], ![Δ.a₃, 0, Δ.b₂], ![Δ.b₄, Δ.a₅, 0]]
  let U : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![affineLineVec Δ.u, affineLineVec Δ.v, affineLineVec Δ.w]
  have hCU : Matrix.of ![Δ.b₆ • affineLineVec Δ.v + Δ.a₁ • affineLineVec Δ.w,
      Δ.a₃ • affineLineVec Δ.u + Δ.b₂ • affineLineVec Δ.w,
      Δ.b₄ • affineLineVec Δ.u + Δ.a₅ • affineLineVec Δ.v] = C * U := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> simp [C, U]
  have hU_det : U.det ≠ 0 := Δ.dualInnerLineVecs_det_ne_zero
  have hC_det : C.det = Δ.b₂ * Δ.b₄ * Δ.b₆ + Δ.a₁ * Δ.a₃ * Δ.a₅ := by
    rw [Matrix.det_fin_three]
    simp only [C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [hCU, Matrix.det_mul, mul_eq_zero, or_iff_left hU_det, hC_det]
  have hratio :
      ((Δ.b₁ * Δ.b₂) / (Δ.a₁ * Δ.a₂)) * ((Δ.b₃ * Δ.b₄) / (Δ.a₃ * Δ.a₄)) *
        ((Δ.b₅ * Δ.b₆) / (Δ.a₅ * Δ.a₆)) =
      -(Δ.b₂ * Δ.b₄ * Δ.b₆) / (Δ.a₁ * Δ.a₃ * Δ.a₅) := by
    have h2 : Δ.b₃ = -Δ.a₂ := by linarith [Δ.a₂_eq_neg_b₃]
    have h4 : Δ.b₅ = -Δ.a₄ := by linarith [Δ.a₄_eq_neg_b₅]
    have h6 : Δ.b₁ = -Δ.a₆ := by linarith [Δ.a₆_eq_neg_b₁]
    rw [h2, h4, h6]
    field_simp [Δ.a₁_ne_zero, Δ.a₂_ne_zero, Δ.a₃_ne_zero, Δ.a₄_ne_zero, Δ.a₅_ne_zero, Δ.a₆_ne_zero]
  rw [hratio]
  have hden : Δ.a₁ * Δ.a₃ * Δ.a₅ ≠ 0 :=
    mul_ne_zero (mul_ne_zero Δ.a₁_ne_zero Δ.a₃_ne_zero) Δ.a₅_ne_zero
  rw [div_eq_one_iff_eq hden]
  constructor <;> intro h <;> linarith

/-- **Shi's concurrency criterion (singular case)**: the classical Morgan-Scott spline space
$S_2^1(\Delta_{MS})$ is singular (`finrank = 7`) if and only if the three lines `Aa`, `Bb`, `Cc`
are concurrent in $\mathbb{P}^2(\mathbb{R})$. -/
theorem finrank_S21_eq_seven_iff_isConcurrent :
    Module.finrank ℝ (bivariateSplineSpace Δ.triangles 2 1) = 7 ↔
      IsConcurrent ({joinLine (ptProj_injective.ne Δ.A_ne_a),
        joinLine (ptProj_injective.ne Δ.B_ne_b),
        joinLine (ptProj_injective.ne Δ.C_ne_c)} : Set (ℙ ℝ (Fin 3 → ℝ))) :=
  Δ.finrank_S21_eq_seven_iff.trans Δ.isConcurrent_Aa_Bb_Cc_iff_ratio_eq_one.symm

/-- **Shi's concurrency criterion (non-singular case)**: the classical Morgan-Scott spline space
$S_2^1(\Delta_{MS})$ has generic dimension `6` if and only if the three lines `Aa`, `Bb`, `Cc`
are not concurrent. -/
theorem finrank_S21_eq_six_iff_not_isConcurrent :
    Module.finrank ℝ (bivariateSplineSpace Δ.triangles 2 1) = 6 ↔
      ¬ IsConcurrent ({joinLine (ptProj_injective.ne Δ.A_ne_a),
        joinLine (ptProj_injective.ne Δ.B_ne_b),
        joinLine (ptProj_injective.ne Δ.C_ne_c)} : Set (ℙ ℝ (Fin 3 → ℝ))) :=
  Δ.finrank_S21_eq_six_iff.trans (not_congr Δ.isConcurrent_Aa_Bb_Cc_iff_ratio_eq_one).symm

/-! ### 3. Theorem 5.4 (Du–Shi–Wang Conic Criterion) and Pascal Duality Equivalence -/

private lemma dualRayPoint_side_ne :
    Δ.dualRayPoint 0 ≠ Δ.dualRayPoint 1 ∧
    Δ.dualRayPoint 2 ≠ Δ.dualRayPoint 3 ∧
    Δ.dualRayPoint 4 ≠ Δ.dualRayPoint 5 := by
  have hr := Δ.coordRatio_dualRayPoint
  refine ⟨fun h ↦ Δ.ratio_c_ne ?_, fun h ↦ Δ.ratio_a_ne ?_, fun h ↦ Δ.ratio_b_ne ?_⟩
  · rw [← hr.1, ← hr.2.1, h]
  · rw [← hr.2.2.1, ← hr.2.2.2.1, h]
  · rw [← hr.2.2.2.2.1, ← hr.2.2.2.2.2, h]

private lemma dualRayPoint_notMem_other_sides :
    (Δ.dualRayPoint 2 ∉ dualLine (ptProj Δ.c) ∧ Δ.dualRayPoint 3 ∉ dualLine (ptProj Δ.c) ∧
     Δ.dualRayPoint 4 ∉ dualLine (ptProj Δ.c) ∧ Δ.dualRayPoint 5 ∉ dualLine (ptProj Δ.c)) ∧
    (Δ.dualRayPoint 0 ∉ dualLine (ptProj Δ.a) ∧ Δ.dualRayPoint 1 ∉ dualLine (ptProj Δ.a) ∧
     Δ.dualRayPoint 4 ∉ dualLine (ptProj Δ.a) ∧ Δ.dualRayPoint 5 ∉ dualLine (ptProj Δ.a)) ∧
    (Δ.dualRayPoint 0 ∉ dualLine (ptProj Δ.b) ∧ Δ.dualRayPoint 1 ∉ dualLine (ptProj Δ.b) ∧
     Δ.dualRayPoint 2 ∉ dualLine (ptProj Δ.b) ∧ Δ.dualRayPoint 3 ∉ dualLine (ptProj Δ.b)) := by
  have hnot (ℓ : Pt →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0) (p : Pt) (hp : ℓ p ≠ 0) :
      Projectivization.mk ℝ (affineLineVec ℓ) (affineLineVec_ne_zero hℓ) ∉
        dualLine (ptProj p) := by
    rw [mem_dualLine_comm]; exact mt (ptProj_mem_dualLine_affineLineProj_iff p ℓ hℓ).mp hp
  have hl3c : Δ.l₃ Δ.c ≠ 0 := by
    rw [Δ.l₃_apply, signedArea_swap_left]; exact neg_ne_zero.mpr Δ.hBac.ne'
  have hl6c : Δ.l₆ Δ.c ≠ 0 := by
    rw [Δ.l₆_apply, signedArea_cycle, signedArea_cycle]; exact Δ.hAcb.ne'
  have hl2a : Δ.l₂ Δ.a ≠ 0 := by
    rw [Δ.l₂_apply, signedArea_cycle, signedArea_cycle]; exact Δ.hBac.ne'
  have hl5a : Δ.l₅ Δ.a ≠ 0 := by
    rw [Δ.l₅_apply, signedArea_swap_left]; exact neg_ne_zero.mpr Δ.hCba.ne'
  have hl1b : Δ.l₁ Δ.b ≠ 0 := by
    rw [Δ.l₁_apply, signedArea_swap, signedArea_cycle]
    exact neg_ne_zero.mpr Δ.hAcb.ne'
  have hl4b : Δ.l₄ Δ.b ≠ 0 := by
    rw [Δ.l₄_apply, signedArea_cycle, signedArea_cycle]; exact Δ.hCba.ne'
  exact ⟨⟨hnot _ Δ.l₃_linear_ne_zero _ hl3c, hnot _ Δ.l₄_linear_ne_zero _ Δ.haCc,
      hnot _ Δ.l₅_linear_ne_zero _ Δ.hbCc, hnot _ Δ.l₆_linear_ne_zero _ hl6c⟩,
    ⟨hnot _ Δ.l₁_linear_ne_zero _ Δ.hcAa, hnot _ Δ.l₂_linear_ne_zero _ hl2a,
      hnot _ Δ.l₅_linear_ne_zero _ hl5a, hnot _ Δ.l₆_linear_ne_zero _ Δ.hbAa⟩,
    ⟨hnot _ Δ.l₁_linear_ne_zero _ hl1b, hnot _ Δ.l₂_linear_ne_zero _ Δ.hcBb,
      hnot _ Δ.l₃_linear_ne_zero _ Δ.haBb, hnot _ Δ.l₄_linear_ne_zero _ hl4b⟩⟩

private lemma dualRayPoint_off_vertices :
    let hne := pairwise_ne_of_not_isConcurrent Δ.not_isConcurrent_innerPts
    (Δ.dualRayPoint 0 ≠ meetPoint hne.2.2 ∧ Δ.dualRayPoint 0 ≠ meetPoint hne.1) ∧
    (Δ.dualRayPoint 1 ≠ meetPoint hne.2.2 ∧ Δ.dualRayPoint 1 ≠ meetPoint hne.1) ∧
    (Δ.dualRayPoint 2 ≠ meetPoint hne.1 ∧ Δ.dualRayPoint 2 ≠ meetPoint hne.2.1) ∧
    (Δ.dualRayPoint 3 ≠ meetPoint hne.1 ∧ Δ.dualRayPoint 3 ≠ meetPoint hne.2.1) ∧
    (Δ.dualRayPoint 4 ≠ meetPoint hne.2.1 ∧ Δ.dualRayPoint 4 ≠ meetPoint hne.2.2) ∧
    (Δ.dualRayPoint 5 ≠ meetPoint hne.2.1 ∧ Δ.dualRayPoint 5 ≠ meetPoint hne.2.2) := by
  intro hne
  have hm := Δ.dualTriangle_meetPoints
  have hno := Δ.dualRayPoint_notMem_other_sides
  have hneq {i : Fin 6} {k : Fin 3} {p : Pt}
      (h1 : Δ.dualRayPoint i ∉ dualLine (ptProj p))
      (h2 : Δ.dualInnerLines k ∈ dualLine (ptProj p)) :
      Δ.dualRayPoint i ≠ Δ.dualInnerLines k := fun heq ↦ h1 (heq ▸ h2)
  have hmem (ℓ : Pt →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0) (p : Pt) (hp : ℓ p = 0) :
      Projectivization.mk ℝ (affineLineVec ℓ) (affineLineVec_ne_zero hℓ) ∈
        dualLine (ptProj p) := by
    rw [mem_dualLine_comm]; exact (ptProj_mem_dualLine_affineLineProj_iff p ℓ hℓ).mpr hp
  have hu_b : Δ.dualInnerLines 0 ∈ dualLine (ptProj Δ.b) := hmem Δ.u Δ.u_linear_ne_zero Δ.b Δ.u_b
  have hv_a : Δ.dualInnerLines 1 ∈ dualLine (ptProj Δ.a) := hmem Δ.v Δ.v_linear_ne_zero Δ.a Δ.v_a
  have hw_b : Δ.dualInnerLines 2 ∈ dualLine (ptProj Δ.b) := hmem Δ.w Δ.w_linear_ne_zero Δ.b Δ.w_b
  have hu_c : Δ.dualInnerLines 0 ∈ dualLine (ptProj Δ.c) := hmem Δ.u Δ.u_linear_ne_zero Δ.c Δ.u_c
  have hv_c : Δ.dualInnerLines 1 ∈ dualLine (ptProj Δ.c) := hmem Δ.v Δ.v_linear_ne_zero Δ.c Δ.v_c
  have hw_a : Δ.dualInnerLines 2 ∈ dualLine (ptProj Δ.a) := hmem Δ.w Δ.w_linear_ne_zero Δ.a Δ.w_a
  rw [hm.1, hm.2.1, hm.2.2]
  exact ⟨⟨hneq hno.2.2.1 hu_b, hneq hno.2.1.1 hv_a⟩,
    ⟨hneq hno.2.2.2.1 hu_b, hneq hno.2.1.2.1 hv_a⟩,
    ⟨hneq hno.1.1 hv_c, hneq hno.2.2.2.2.1 hw_b⟩,
    ⟨hneq hno.1.2.1 hv_c, hneq hno.2.2.2.2.2 hw_b⟩,
    ⟨hneq hno.2.1.2.2.1 hw_a, hneq hno.1.2.2.1 hu_c⟩,
    ⟨hneq hno.2.1.2.2.2 hw_a, hneq hno.1.2.2.2 hu_c⟩⟩

private lemma isHomogeneous_one_of_mul_linePoly {a : ℙ ℝ (Fin 3 → ℝ)}
    {R : MvPolynomial (Fin 3) ℝ} (hQ : (linePoly a * R).IsHomogeneous 2) :
    R.IsHomogeneous 1 := by
  have hcz : ∀ d, d ≠ 1 → MvPolynomial.homogeneousComponent d R = 0 := fun d hd1 ↦ by
    have hm := (isHomogeneous_linePoly a).homogeneousComponent_mul_right R (d + 1)
    rw [mul_comm R (linePoly a), ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_left 1 d)).elim),
      Nat.add_sub_cancel] at hm
    have h0 := MvPolynomial.homogeneousComponent_eq_zero' (d + 1) (linePoly a * R) fun s hs ↦ by
      have hd : s.degree = 2 := by
        simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using
          hQ (MvPolynomial.mem_support_iff.mp hs)
      omega
    exact (mul_eq_zero.mp (h0 ▸ hm).symm).resolve_right (linePoly_ne_zero a)
  have hR_eq : R = MvPolynomial.homogeneousComponent 1 R := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent R]
    by_cases hlt : 1 ∈ Finset.range (R.totalDegree + 1)
    · rw [Finset.sum_eq_single 1 (fun d _ ↦ hcz d) (fun h ↦ (h hlt).elim)]
    · rw [Finset.sum_eq_zero fun d hd ↦ hcz d (fun h ↦ hlt (by subst h; exact hd))]
      exact (MvPolynomial.homogeneousComponent_eq_zero 1 R (by
        simp only [Finset.mem_range, not_lt] at hlt; omega)).symm
  exact hR_eq ▸ MvPolynomial.homogeneousComponent_isHomogeneous 1 R

private lemma conic_not_isLineComponent_side {a b c : ℙ ℝ (Fin 3 → ℝ)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ ℝ (Fin 3 → ℝ))))
    {p₁ p₂ q₁ q₂ : ℙ ℝ (Fin 3 → ℝ)}
    (hp₁ : p₁ ∈ dualLine b) (hp₂ : p₂ ∈ dualLine b) (hpne : p₁ ≠ p₂)
    (hq₁ : q₁ ∈ dualLine c) (hq₂ : q₂ ∈ dualLine c) (hqne : q₁ ≠ q₂)
    (hp₁a : p₁ ∉ dualLine a) (hp₂a : p₂ ∉ dualLine a)
    (hq₁a : q₁ ∉ dualLine a) (hq₂a : q₂ ∉ dualLine a)
    {Q : MvPolynomial (Fin 3) ℝ} (hQ0 : Q ≠ 0) (hQ : Q.IsHomogeneous 2)
    (hQp₁ : p₁ ∈ curveZeroLocus Q) (hQp₂ : p₂ ∈ curveZeroLocus Q)
    (hQq₁ : q₁ ∈ curveZeroLocus Q) (hQq₂ : q₂ ∈ curveZeroLocus Q) :
    ¬ IsLineComponent a Q := by
  intro hcomp
  rw [isLineComponent_iff] at hcomp
  obtain ⟨R, hQR⟩ := hcomp
  have hR_hom : R.IsHomogeneous 1 := isHomogeneous_one_of_mul_linePoly (hQR ▸ hQ)
  let w : Fin 3 → ℝ := fun j ↦ R.coeff (Finsupp.single j 1)
  have hR_eq : R = ∑ j : Fin 3, MvPolynomial.C (w j) * MvPolynomial.X j := by
    simpa [w, MvPolynomial.smul_eq_C_mul, MvPolynomial.homogeneousComponent_eq_self hR_hom] using
      MvPolynomial.homogeneousComponent_one_eq_sum R
  have hw0 : w ≠ 0 := fun h ↦ hQ0 (by simp [hQR, hR_eq, h])
  let l' := Projectivization.mk ℝ w hw0
  have hzero_R : curveZeroLocus R = (dualLine l' : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    ext q; rw [mem_curveZeroLocus_iff_eval_rep hR_hom, hR_eq, SetLike.mem_coe,
      mem_dualLine_mk_iff hw0]; simp [dotProduct]
  have hmem_R : ∀ p, p ∉ dualLine a → p ∈ curveZeroLocus Q → p ∈ dualLine l' := fun p hpa hQp ↦ by
    rw [hQR, curveZeroLocus_mul (isHomogeneous_linePoly a) hR_hom, curveZeroLocus_linePoly,
      hzero_R, Set.mem_union] at hQp
    exact hQp.resolve_left hpa
  have hb_eq : b = l' :=
    (eq_joinLine_of_mem hpne hp₁ hp₂).trans
      (eq_joinLine_of_mem hpne (hmem_R p₁ hp₁a hQp₁) (hmem_R p₂ hp₂a hQp₂)).symm
  have hc_eq : c = l' :=
    (eq_joinLine_of_mem hqne hq₁ hq₂).trans
      (eq_joinLine_of_mem hqne (hmem_R q₁ hq₁a hQq₁) (hmem_R q₂ hq₂a hQq₂)).symm
  exact (pairwise_ne_of_not_isConcurrent hnc).2.1 (hb_eq.trans hc_eq.symm)

/-- **Du–Shi–Wang conic criterion (algebraic form)**: the six dual ray points `Δ.dualRayPoint`
of a Morgan-Scott configuration lie on a nonzero conic if and only if the characteristic ratio
product equals `1`. -/
theorem exists_conic_dualRayPoints_iff_ratio_eq_one :
    (∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧
      ∀ i : Fin 6, Δ.dualRayPoint i ∈ curveZeroLocus Q) ↔
    ((Δ.b₁ * Δ.b₂) / (Δ.a₁ * Δ.a₂)) * ((Δ.b₃ * Δ.b₄) / (Δ.a₃ * Δ.a₄)) *
      ((Δ.b₅ * Δ.b₆) / (Δ.a₅ * Δ.a₆)) = 1 := by
  rw [← Δ.triangleCharacteristicProduct_dualRayPoints]
  have hinc := Δ.dualRayPoint_mem_dualLine
  have hsd := Δ.dualRayPoint_side_ne
  have hoff := Δ.dualRayPoint_off_vertices
  have hnot := Δ.dualRayPoint_notMem_other_sides
  have hnc := Δ.not_isConcurrent_innerPts
  have hnc_ab : ¬ IsConcurrent ({ptProj Δ.a, ptProj Δ.b, ptProj Δ.c} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    have hs : ({ptProj Δ.a, ptProj Δ.b, ptProj Δ.c} : Set (ℙ ℝ (Fin 3 → ℝ))) =
        {ptProj Δ.c, ptProj Δ.a, ptProj Δ.b} := by ext x; simp; tauto
    rwa [hs]
  have hnc_bc : ¬ IsConcurrent ({ptProj Δ.b, ptProj Δ.c, ptProj Δ.a} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    have hs : ({ptProj Δ.b, ptProj Δ.c, ptProj Δ.a} : Set (ℙ ℝ (Fin 3 → ℝ))) =
        {ptProj Δ.c, ptProj Δ.a, ptProj Δ.b} := by ext x; simp; tauto
    rwa [hs]
  have hmain := exists_conic_through_six_on_triangle_iff hnc
    hinc.1 hinc.2.1 hinc.2.2.1 hinc.2.2.2.1 hinc.2.2.2.2.1 hinc.2.2.2.2.2
    hsd.1 hsd.2.1 hsd.2.2
    hoff.1.1 hoff.1.2 hoff.2.1.1 hoff.2.1.2 hoff.2.2.1.1 hoff.2.2.1.2
    hoff.2.2.2.1.1 hoff.2.2.2.1.2 hoff.2.2.2.2.1.1 hoff.2.2.2.2.1.2
    hoff.2.2.2.2.2.1 hoff.2.2.2.2.2.2
  rw [← hmain]
  refine ⟨fun ⟨Q, hQ0, hQ, hall⟩ ↦ ⟨Q, hQ0, hQ,
      conic_not_isLineComponent_side hnc hinc.2.2.1 hinc.2.2.2.1 hsd.2.1 hinc.2.2.2.2.1
        hinc.2.2.2.2.2 hsd.2.2 hnot.1.1 hnot.1.2.1 hnot.1.2.2.1 hnot.1.2.2.2
        hQ0 hQ (hall 2) (hall 3) (hall 4) (hall 5),
      conic_not_isLineComponent_side hnc_ab hinc.2.2.2.2.1 hinc.2.2.2.2.2 hsd.2.2 hinc.1
        hinc.2.1 hsd.1 hnot.2.1.2.2.1 hnot.2.1.2.2.2 hnot.2.1.1 hnot.2.1.2.1
        hQ0 hQ (hall 4) (hall 5) (hall 0) (hall 1),
      conic_not_isLineComponent_side hnc_bc hinc.1 hinc.2.1 hsd.1 hinc.2.2.1
        hinc.2.2.2.1 hsd.2.1 hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2.1 hnot.2.2.2.2.2
        hQ0 hQ (hall 0) (hall 1) (hall 2) (hall 3), hall⟩,
    fun ⟨Q, hQ0, hQ, _, _, _, hall⟩ ↦ ⟨Q, hQ0, hQ, hall⟩⟩

/-- **Du–Shi–Wang conic criterion (singular case)**: the classical Morgan-Scott spline space
$S_2^1(\Delta_{MS})$ is singular (`finrank = 7`) if and only if the six dual ray points
`Δ.dualRayPoint` lie on a nonzero conic in $\mathbb{P}^2(\mathbb{R})$. -/
theorem finrank_S21_eq_seven_iff_exists_conic :
    Module.finrank ℝ (bivariateSplineSpace Δ.triangles 2 1) = 7 ↔
      ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧
        ∀ i : Fin 6, Δ.dualRayPoint i ∈ curveZeroLocus Q :=
  Δ.finrank_S21_eq_seven_iff.trans Δ.exists_conic_dualRayPoints_iff_ratio_eq_one.symm

/-- **Du–Shi–Wang conic criterion (non-singular case)**: the classical Morgan-Scott spline
space $S_2^1(\Delta_{MS})$ has generic dimension `6` if and only if the six dual ray points do not
lie on any nonzero conic. -/
theorem finrank_S21_eq_six_iff_not_exists_conic :
    Module.finrank ℝ (bivariateSplineSpace Δ.triangles 2 1) = 6 ↔
      ¬ ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧
        ∀ i : Fin 6, Δ.dualRayPoint i ∈ curveZeroLocus Q :=
  Δ.finrank_S21_eq_six_iff.trans (not_congr Δ.exists_conic_dualRayPoints_iff_ratio_eq_one).symm

/-- The six hexagon sides of `Δ.dualRayPoint` equal `ptProj Δ.c`, `ptProj Δ.B`, `ptProj Δ.a`,
`ptProj Δ.C`, `ptProj Δ.b`, and `ptProj Δ.A`, and its three Pascal opposite-side meets
`pascalHexagonMeets` equal `Cc`, `Bb`, and `Aa`. -/
theorem pascalHexagonMeets_dualRayPoint_eq (hp : NoThreeCollinear Δ.dualRayPoint) :
    pascalHexagonMeets hp 0 = joinLine (ptProj_injective.ne Δ.C_ne_c) ∧
    pascalHexagonMeets hp 1 = joinLine (ptProj_injective.ne Δ.B_ne_b) ∧
    pascalHexagonMeets hp 2 = joinLine (ptProj_injective.ne Δ.A_ne_a) := by
  have hmem (ℓ : Pt →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0) (p : Pt) (hp0 : ℓ p = 0) :
      Projectivization.mk ℝ (affineLineVec ℓ) (affineLineVec_ne_zero hℓ) ∈
        dualLine (ptProj p) := by
    rw [mem_dualLine_comm]; exact (ptProj_mem_dualLine_affineLineProj_iff p ℓ hℓ).mpr hp0
  have h01 : joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)) = ptProj Δ.c :=
    (eq_joinLine_of_mem _ Δ.dualRayPoint_mem_dualLine.1 Δ.dualRayPoint_mem_dualLine.2.1).symm
  have h12 : joinLine (hp.1.ne (by decide : (1 : Fin 6) ≠ 2)) = ptProj Δ.B :=
    (eq_joinLine_of_mem _ (hmem Δ.l₂ Δ.l₂_linear_ne_zero Δ.B (signedArea_self_right _ _))
      (hmem Δ.l₃ Δ.l₃_linear_ne_zero Δ.B (signedArea_self_right _ _))).symm
  have h23 : joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)) = ptProj Δ.a :=
    (eq_joinLine_of_mem _ Δ.dualRayPoint_mem_dualLine.2.2.1
      Δ.dualRayPoint_mem_dualLine.2.2.2.1).symm
  have h34 : joinLine (hp.1.ne (by decide : (3 : Fin 6) ≠ 4)) = ptProj Δ.C :=
    (eq_joinLine_of_mem _ (hmem Δ.l₄ Δ.l₄_linear_ne_zero Δ.C (signedArea_self_right _ _))
      (hmem Δ.l₅ Δ.l₅_linear_ne_zero Δ.C (signedArea_self_right _ _))).symm
  have h45 : joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5)) = ptProj Δ.b :=
    (eq_joinLine_of_mem _ Δ.dualRayPoint_mem_dualLine.2.2.2.2.1
      Δ.dualRayPoint_mem_dualLine.2.2.2.2.2).symm
  have h50 : joinLine (hp.1.ne (by decide : (5 : Fin 6) ≠ 0)) = ptProj Δ.A :=
    (eq_joinLine_of_mem _ (hmem Δ.l₆ Δ.l₆_linear_ne_zero Δ.A (signedArea_self_right _ _))
      (hmem Δ.l₁ Δ.l₁_linear_ne_zero Δ.A (signedArea_self_right _ _))).symm
  have hmeet {x y x' y' : ℙ ℝ (Fin 3 → ℝ)} (hxy : x ≠ y) (hxy' : x' ≠ y')
      (hx : x = x') (hy : y = y') : meetPoint hxy = joinLine hxy' := by
    subst hx; subst hy; rw [meetPoint_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [pascalHexagonMeets_zero, hmeet _ (ptProj_injective.ne Δ.C_ne_c.symm) h01 h34,
      joinLine_comm]
  · rw [pascalHexagonMeets_one, hmeet _ (ptProj_injective.ne Δ.B_ne_b) h12 h45]
  · rw [pascalHexagonMeets_two, hmeet _ (ptProj_injective.ne Δ.A_ne_a.symm) h23 h50,
      joinLine_comm]

/-- Collinearity of the Pascal opposite-side meets of `Δ.dualRayPoint` is equivalent to
concurrency of `Aa, Bb, Cc`. -/
theorem isCollinear_pascalHexagonMeets_iff_isConcurrent_Aa_Bb_Cc
    (hp : NoThreeCollinear Δ.dualRayPoint) :
    Projectivization.IsCollinear ({pascalHexagonMeets hp 0, pascalHexagonMeets hp 1,
      pascalHexagonMeets hp 2} : Set (ℙ ℝ (Fin 3 → ℝ))) ↔
    IsConcurrent ({joinLine (ptProj_injective.ne Δ.A_ne_a),
      joinLine (ptProj_injective.ne Δ.B_ne_b),
      joinLine (ptProj_injective.ne Δ.C_ne_c)} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  obtain ⟨h0, h1, h2⟩ := Δ.pascalHexagonMeets_dualRayPoint_eq hp
  rw [h0, h1, h2, isCollinear_triple_iff_isConcurrent_triple]
  have hset : ({joinLine (ptProj_injective.ne Δ.C_ne_c),
      joinLine (ptProj_injective.ne Δ.B_ne_b),
      joinLine (ptProj_injective.ne Δ.A_ne_a)} : Set (ℙ ℝ (Fin 3 → ℝ))) =
    {joinLine (ptProj_injective.ne Δ.A_ne_a),
      joinLine (ptProj_injective.ne Δ.B_ne_b),
      joinLine (ptProj_injective.ne Δ.C_ne_c)} := by
    ext x; simp; tauto
  rw [hset]

/-- **Pascal duality equivalence between concurrency and conic incidence**: when `Δ.dualRayPoint`
has no three collinear, the six dual ray points lie on a conic iff `Aa, Bb, Cc` are concurrent,
directly via `pascal_theorem_iff`. -/
theorem exists_conic_dualRayPoints_iff_isConcurrent_via_pascal
    (hp : NoThreeCollinear Δ.dualRayPoint) :
    (∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧
      ∀ i : Fin 6, Δ.dualRayPoint i ∈ curveZeroLocus Q) ↔
    IsConcurrent ({joinLine (ptProj_injective.ne Δ.A_ne_a),
      joinLine (ptProj_injective.ne Δ.B_ne_b),
      joinLine (ptProj_injective.ne Δ.C_ne_c)} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  have h01 : joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)) = ptProj Δ.c :=
    (eq_joinLine_of_mem _ Δ.dualRayPoint_mem_dualLine.1 Δ.dualRayPoint_mem_dualLine.2.1).symm
  have h23 : joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)) = ptProj Δ.a :=
    (eq_joinLine_of_mem _ Δ.dualRayPoint_mem_dualLine.2.2.1
      Δ.dualRayPoint_mem_dualLine.2.2.2.1).symm
  have h45 : joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5)) = ptProj Δ.b :=
    (eq_joinLine_of_mem _ Δ.dualRayPoint_mem_dualLine.2.2.2.2.1
      Δ.dualRayPoint_mem_dualLine.2.2.2.2.2).symm
  have hnc : ¬ IsConcurrent ({joinLine (hp.1.ne (by decide : (0 : Fin 6) ≠ 1)),
      joinLine (hp.1.ne (by decide : (2 : Fin 6) ≠ 3)),
      joinLine (hp.1.ne (by decide : (4 : Fin 6) ≠ 5))} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    rw [h01, h23, h45]; exact Δ.not_isConcurrent_innerPts
  exact (pascal_theorem_iff hp hnc).trans
    (Δ.isCollinear_pascalHexagonMeets_iff_isConcurrent_Aa_Bb_Cc hp)

/-- **Spline-duality conic invariant on $\Delta_{MS}$**: if the six dual ray points
`Δ.dualRayPoint` lie on a nonzero conic `Q`, then $S_2^1(\Delta_{MS})$ is singular (`finrank = 7`),
and hence their triangle characteristic product equals `1`. -/
theorem conic_characteristicNumber_eq_one_via_S21
    (hQ : ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧
      ∀ i : Fin 6, Δ.dualRayPoint i ∈ curveZeroLocus Q) :
    triangleCharacteristicProduct Δ.not_isConcurrent_innerPts
      ![Δ.dualRayPoint 0, Δ.dualRayPoint 1]
      ![Δ.dualRayPoint 2, Δ.dualRayPoint 3]
      ![Δ.dualRayPoint 4, Δ.dualRayPoint 5] = 1 := by
  have h7 : Module.finrank ℝ (bivariateSplineSpace Δ.triangles 2 1) = 7 :=
    Δ.finrank_S21_eq_seven_iff_exists_conic.mpr hQ
  rw [Δ.triangleCharacteristicProduct_dualRayPoints]
  exact Δ.finrank_S21_eq_seven_iff.mp h7

end MorganScottConfig

end ClassicalDualityAndShi

/-! ### 4. Concrete Classical Morgan-Scott Duality Witnesses -/

section ClassicalWitnesses

/-- In `symmetricMorganScott`, the lines `Aa, Bb, Cc` are concurrent. -/
theorem symmetricMorganScott_isConcurrent :
    IsConcurrent ({joinLine (ptProj_injective.ne symmetricMorganScott.A_ne_a),
      joinLine (ptProj_injective.ne symmetricMorganScott.B_ne_b),
      joinLine (ptProj_injective.ne symmetricMorganScott.C_ne_c)} : Set (ℙ ℝ (Fin 3 → ℝ))) :=
  symmetricMorganScott.finrank_S21_eq_seven_iff_isConcurrent.mp finrank_symmetricMorganScott_S21

/-- In `symmetricMorganScott`, the six dual ray points lie on a nonzero conic. -/
theorem symmetricMorganScott_exists_conic :
    ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧
      ∀ i : Fin 6, symmetricMorganScott.dualRayPoint i ∈ curveZeroLocus Q :=
  symmetricMorganScott.finrank_S21_eq_seven_iff_exists_conic.mp finrank_symmetricMorganScott_S21

/-- In `nonsingularMorganScott`, the lines `Aa, Bb, Cc` are not concurrent. -/
theorem nonsingularMorganScott_not_isConcurrent :
    ¬ IsConcurrent ({joinLine (ptProj_injective.ne nonsingularMorganScott.A_ne_a),
      joinLine (ptProj_injective.ne nonsingularMorganScott.B_ne_b),
      joinLine (ptProj_injective.ne nonsingularMorganScott.C_ne_c)} : Set (ℙ ℝ (Fin 3 → ℝ))) :=
  nonsingularMorganScott.finrank_S21_eq_six_iff_not_isConcurrent.mp
    finrank_nonsingularMorganScott_S21

/-- In `nonsingularMorganScott`, the six dual ray points do not lie on any nonzero conic. -/
theorem nonsingularMorganScott_not_exists_conic :
    ¬ ∃ Q : MvPolynomial (Fin 3) ℝ, Q ≠ 0 ∧ Q.IsHomogeneous 2 ∧
      ∀ i : Fin 6, nonsingularMorganScott.dualRayPoint i ∈ curveZeroLocus Q :=
  nonsingularMorganScott.finrank_S21_eq_six_iff_not_exists_conic.mp
    finrank_nonsingularMorganScott_S21

end ClassicalWitnesses

end Papers.arxiv_1201_1344

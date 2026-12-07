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

public import Papers.arxiv_1201_1344.MorganScottDuality
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Veronese Cubic Duality for $S_3^2(\Delta_{MS}^2)$ and Appendix 5.2 Spline-Duality Proof

This module formalizes under standard Lean axioms the $10 \times 9$ cubic Veronese matrix
$\mathbb{M}$ (Equation (5.10)), its right-kernel isomorphism with `msGlobalSyzygySpace 2`, the
Luo–Wang cubic singularity criteria for $S_3^2(\Delta_{MS}^2)$ (Theorem 5.8 and Remark 5.9), the
spline-duality proofs of the cubic characteristic number theorem (Theorem 4.1 / Appendix 5.2) both
on `GeneralizedMorganScottConfig 2` and for arbitrary non-concurrent real projective triangles, and
concrete witnesses on `symmetricMS2` and `nonsingularMS2`, following Appendix 5.1–5.2 of
Zhongxuan Luo, *"An Invariant of Algebraic Curves from the Pascal Theorem"* (`arXiv:1201.1344v1`).

## Main declarations

- Veronese $10 \times 9$ cubic matrix and $\bar{\mathbb{P}}_3$ subspace:
  `cubicExp`, `veroneseCubicMatrix`, `InCubicSubspacePBar3`.
- Generalized Morgan-Scott $S_3^2(\Delta_{MS}^2)$ duality and Theorem 5.8 / Remark 5.9:
  `GeneralizedMorganScottConfig.dualRayVec`, `GeneralizedMorganScottConfig.dualRayPoint`,
  `GeneralizedMorganScottConfig.innerTriangleCubic`,
  `GeneralizedMorganScottConfig.msGlobalSyzygyEquivKerVeronese`,
  `GeneralizedMorganScottConfig.eight_le_rank_veroneseCubicMatrix`,
  `GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff_rank_veronese_eq_eight`,
  `GeneralizedMorganScottConfig.finrank_S32_eq_ten_iff_rank_veronese_eq_nine`,
  `GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff_exists_pBar3_cubic`,
  `GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff_exists_cubic`.
- Appendix 5.2 spline-duality proofs of Theorem 4.1:
  `GeneralizedMorganScottConfig.cubic_characteristicNumber_eq_neg_one_via_S32`,
  `cubic_characteristicNumber_eq_neg_one_via_splineDuality`.
- Concrete witnesses: `symmetricMS2_rank_veronese_eq_eight`, `symmetricMS2_exists_pBar3_cubic`,
  `nonsingularMS2_rank_veronese_eq_nine`, `nonsingularMS2_not_exists_cubic`.

## Source correspondence

- Equation (5.10), Theorem 5.8, and Remark 5.9
  (`Invariant_Luo_Final.tex`, lines 956–1140):
  `veroneseCubicMatrix`, `InCubicSubspacePBar3`,
  `GeneralizedMorganScottConfig.msGlobalSyzygyEquivKerVeronese`,
  `GeneralizedMorganScottConfig.eight_le_rank_veroneseCubicMatrix`,
  `GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff_rank_veronese_eq_eight`,
  `GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff_exists_pBar3_cubic`,
  `GeneralizedMorganScottConfig.finrank_S32_eq_eleven_iff_exists_cubic`.
- Appendix 5.2 (`Invariant_Luo_Final.tex`, lines 1142–1182):
  `GeneralizedMorganScottConfig.cubic_characteristicNumber_eq_neg_one_via_S32`,
  `cubic_characteristicNumber_eq_neg_one_via_splineDuality`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1201_1344

open Finset MvPolynomial Set SimplexSpline
open scoped LinearAlgebra.Projectivization Matrix

private abbrev Pt := EuclideanSpace ℝ (Fin 2)

/-! ### 1. The $10 \times 9$ Cubic Veronese Matrix and Subspaces $\bar{\mathbb{P}}_3$ -/

section VeroneseCubic

/-- The ten exponent triples `(e₀, e₁, e₂)` of homogeneous degree-3 monomials in three variables,
ordered as `x³, x²y, xy², y³, x²z, xyz, y²z, xz², yz², z³`. -/
def cubicExp : Fin 10 → Fin 3 → ℕ
  | 0 => ![3, 0, 0]
  | 1 => ![2, 1, 0]
  | 2 => ![1, 2, 0]
  | 3 => ![0, 3, 0]
  | 4 => ![2, 0, 1]
  | 5 => ![1, 1, 1]
  | 6 => ![0, 2, 1]
  | 7 => ![1, 0, 2]
  | 8 => ![0, 1, 2]
  | 9 => ![0, 0, 3]

/-- Unfolding equation for `cubicExp`. -/
theorem cubicExp_def :
    cubicExp =
      ![![3, 0, 0], ![2, 1, 0], ![1, 2, 0], ![0, 3, 0], ![2, 0, 1],
        ![1, 1, 1], ![0, 2, 1], ![1, 0, 2], ![0, 1, 2], ![0, 0, 3]] := by
  ext k j; fin_cases k <;> fin_cases j <;> rfl

/-- The $10 \times 9$ cubic Veronese matrix $\mathbb{M}$ for nine homogeneous vectors
`v : Fin 9 → (Fin 3 → ℝ)`: entry `(k, i)` is `v i 0 ^ e₀ * v i 1 ^ e₁ * v i 2 ^ e₂`. -/
def veroneseCubicMatrix (v : Fin 9 → (Fin 3 → ℝ)) : Matrix (Fin 10) (Fin 9) ℝ :=
  Matrix.of fun k i ↦
    (v i 0) ^ (cubicExp k 0) * (v i 1) ^ (cubicExp k 1) * (v i 2) ^ (cubicExp k 2)

/-- Unfolding equation for `veroneseCubicMatrix`. -/
theorem veroneseCubicMatrix_def (v : Fin 9 → (Fin 3 → ℝ)) :
    veroneseCubicMatrix v = Matrix.of fun k i ↦
      (v i 0) ^ (cubicExp k 0) * (v i 1) ^ (cubicExp k 1) * (v i 2) ^ (cubicExp k 2) := by
  rfl

/-- Membership in one of the nine-monomial cubic subspaces $\bar{\mathbb{P}}_3$ spanned by nine of
the ten degree-3 monomials in `x, y, z`: homogeneous of degree 3 with at least one vanishing
degree-3 monomial coefficient. -/
def InCubicSubspacePBar3 (F : MvPolynomial (Fin 3) ℝ) : Prop :=
  F.IsHomogeneous 3 ∧ ∃ m : Fin 3 →₀ ℕ, m.degree = 3 ∧ F.coeff m = 0

/-- Unfolding equation for `InCubicSubspacePBar3`. -/
theorem inCubicSubspacePBar3_def (F : MvPolynomial (Fin 3) ℝ) :
    InCubicSubspacePBar3 F =
      (F.IsHomogeneous 3 ∧ ∃ m : Fin 3 →₀ ℕ, m.degree = 3 ∧ F.coeff m = 0) := by
  rfl

/-- Characterization of `InCubicSubspacePBar3`. -/
@[grind =]
theorem inCubicSubspacePBar3_iff {F : MvPolynomial (Fin 3) ℝ} :
    InCubicSubspacePBar3 F ↔
      F.IsHomogeneous 3 ∧ ∃ m : Fin 3 →₀ ℕ, m.degree = 3 ∧ F.coeff m = 0 :=
  Iff.rfl

private def cubicMultinom : Fin 10 → ℝ
  | 0 => 1 | 1 => 3 | 2 => 3 | 3 => 1 | 4 => 3
  | 5 => 6 | 6 => 3 | 7 => 3 | 8 => 3 | 9 => 1

private lemma cubicMultinom_ne_zero (k : Fin 10) : cubicMultinom k ≠ 0 := by
  fin_cases k <;> norm_num [cubicMultinom]

private noncomputable def bivExp (k : Fin 10) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (cubicExp k 0) + Finsupp.single 1 (cubicExp k 1)

private noncomputable def triExp (k : Fin 10) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (cubicExp k 0) + Finsupp.single 1 (cubicExp k 1) +
    Finsupp.single 2 (cubicExp k 2)

private lemma bivExp_injective : Function.Injective bivExp := by
  intro j k h
  have h0 : bivExp j 0 = bivExp k 0 := congrArg (fun f ↦ f 0) h
  have h1 : bivExp j 1 = bivExp k 1 := congrArg (fun f ↦ f 1) h
  fin_cases j <;> fin_cases k <;>
    simp [bivExp, cubicExp] at h0 h1 <;> rfl

private lemma triExp_injective : Function.Injective triExp := by
  intro j k h
  have h0 : triExp j 0 = triExp k 0 := congrArg (fun f ↦ f 0) h
  have h1 : triExp j 1 = triExp k 1 := congrArg (fun f ↦ f 1) h
  have h2 : triExp j 2 = triExp k 2 := congrArg (fun f ↦ f 2) h
  fin_cases j <;> fin_cases k <;>
    simp [triExp, cubicExp] at h0 h1 h2 <;> rfl

private lemma degree_fin3 (m : Fin 3 →₀ ℕ) : m.degree = m 0 + m 1 + m 2 := by
  rw [Finsupp.degree_apply,
    Finset.sum_subset (Finset.subset_univ _) (fun _ _ hx ↦ Finsupp.notMem_support_iff.mp hx),
    Fin.sum_univ_three]

private lemma triExp_degree (k : Fin 10) : (triExp k).degree = 3 := by
  rw [degree_fin3]
  fin_cases k <;> simp [triExp, cubicExp]

private lemma surj_triExp {m : Fin 3 →₀ ℕ} (hm : m.degree = 3) :
    ∃ k : Fin 10, triExp k = m := by
  have hsum : m 0 + m 1 + m 2 = 3 := by rwa [degree_fin3] at hm
  have h0 : m 0 ≤ 3 := by omega
  have h1 : m 1 ≤ 3 := by omega
  have h2 : m 2 ≤ 3 := by omega
  have mk_eq (k : Fin 10) (c0 : m 0 = cubicExp k 0) (c1 : m 1 = cubicExp k 1)
      (c2 : m 2 = cubicExp k 2) : triExp k = m := by
    ext i; fin_cases i <;> simp [triExp, c0, c1, c2]
  interval_cases hm0 : m 0 <;> interval_cases hm1 : m 1 <;> interval_cases hm2 : m 2 <;>
    try omega
  · exact ⟨9, mk_eq 9 rfl rfl rfl⟩
  · exact ⟨8, mk_eq 8 rfl rfl rfl⟩
  · exact ⟨6, mk_eq 6 rfl rfl rfl⟩
  · exact ⟨3, mk_eq 3 rfl rfl rfl⟩
  · exact ⟨7, mk_eq 7 rfl rfl rfl⟩
  · exact ⟨5, mk_eq 5 rfl rfl rfl⟩
  · exact ⟨2, mk_eq 2 rfl rfl rfl⟩
  · exact ⟨4, mk_eq 4 rfl rfl rfl⟩
  · exact ⟨1, mk_eq 1 rfl rfl rfl⟩
  · exact ⟨0, mk_eq 0 rfl rfl rfl⟩

private lemma monomial_bivExp (k : Fin 10) :
    (MvPolynomial.monomial (bivExp k) (1 : ℝ) : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.X 0 ^ cubicExp k 0 * MvPolynomial.X 1 ^ cubicExp k 1 := by
  simp [bivExp, MvPolynomial.X_pow_eq_monomial]

private lemma monomial_triExp (k : Fin 10) :
    (MvPolynomial.monomial (triExp k) (1 : ℝ) : MvPolynomial (Fin 3) ℝ) =
      MvPolynomial.X 0 ^ cubicExp k 0 * MvPolynomial.X 1 ^ cubicExp k 1 *
        MvPolynomial.X 2 ^ cubicExp k 2 := by
  simp [triExp, MvPolynomial.X_pow_eq_monomial]

private lemma sum_fin10 {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ k : Fin 10, f k =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + f 9)))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

private lemma sum_fin9 {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ k : Fin 9, f k =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl

private lemma expand_cube_biv (w : Fin 3 → ℝ) :
    (MvPolynomial.C (w 0) * MvPolynomial.X 0 + MvPolynomial.C (w 1) * MvPolynomial.X 1 +
      MvPolynomial.C (w 2) : MvPolynomial (Fin 2) ℝ) ^ 3 =
    ∑ k : Fin 10, MvPolynomial.C (cubicMultinom k *
      (w 0 ^ cubicExp k 0 * w 1 ^ cubicExp k 1 * w 2 ^ cubicExp k 2)) *
        MvPolynomial.monomial (bivExp k) 1 := by
  rw [sum_fin10]
  simp only [monomial_bivExp, cubicMultinom, cubicExp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_mul, map_pow, map_ofNat,
    pow_zero, pow_one, mul_one, one_mul]
  ring

private lemma expand_cube_tri (w : Fin 3 → ℝ) :
    (MvPolynomial.C (w 0) * MvPolynomial.X 0 + MvPolynomial.C (w 1) * MvPolynomial.X 1 +
      MvPolynomial.C (w 2) * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) ^ 3 =
    ∑ k : Fin 10, MvPolynomial.C (cubicMultinom k *
      (w 0 ^ cubicExp k 0 * w 1 ^ cubicExp k 1 * w 2 ^ cubicExp k 2)) *
        MvPolynomial.monomial (triExp k) 1 := by
  rw [sum_fin10]
  simp only [monomial_triExp, cubicMultinom, cubicExp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_mul, map_pow, map_ofNat,
    pow_zero, pow_one, mul_one, one_mul]
  ring

private lemma veroneseCubicMatrix_mulVec_eq_zero_iff_biv (v : Fin 9 → (Fin 3 → ℝ))
    (Λ : Fin 9 → ℝ) :
    veroneseCubicMatrix v *ᵥ Λ = 0 ↔
      ∑ i : Fin 9, MvPolynomial.C (Λ i) *
        (MvPolynomial.C (v i 0) * MvPolynomial.X 0 + MvPolynomial.C (v i 1) * MvPolynomial.X 1 +
          MvPolynomial.C (v i 2) : MvPolynomial (Fin 2) ℝ) ^ 3 = 0 := by
  have hexp :
      ∑ i : Fin 9, MvPolynomial.C (Λ i) *
        (MvPolynomial.C (v i 0) * MvPolynomial.X 0 + MvPolynomial.C (v i 1) * MvPolynomial.X 1 +
          MvPolynomial.C (v i 2) : MvPolynomial (Fin 2) ℝ) ^ 3 =
      ∑ k : Fin 10, MvPolynomial.C (cubicMultinom k * (veroneseCubicMatrix v *ᵥ Λ) k) *
        MvPolynomial.monomial (bivExp k) 1 := by
    simp_rw [expand_cube_biv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, veroneseCubicMatrix_def, Matrix.of_apply,
      Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp]
  constructor
  · intro h; simp [h]
  · intro h
    ext k
    have hc := congrArg (fun p : MvPolynomial (Fin 2) ℝ ↦ p.coeff (bivExp k)) h
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hc
    have hterm : ∀ j : Fin 10,
        (MvPolynomial.C (cubicMultinom j * (veroneseCubicMatrix v *ᵥ Λ) j) *
          MvPolynomial.monomial (bivExp j) 1).coeff (bivExp k) =
        if j = k then cubicMultinom k * (veroneseCubicMatrix v *ᵥ Λ) k else 0 := fun j ↦ by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : bivExp j ≠ bivExp k := fun heq ↦ hjk (bivExp_injective heq)
        simp [hjk, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
    exact (mul_eq_zero.mp hc).resolve_left (cubicMultinom_ne_zero k)

private lemma veroneseCubicMatrix_mulVec_eq_zero_iff_tri (v : Fin 9 → (Fin 3 → ℝ))
    (Λ : Fin 9 → ℝ) :
    veroneseCubicMatrix v *ᵥ Λ = 0 ↔
      ∑ i : Fin 9, MvPolynomial.C (Λ i) *
        (MvPolynomial.C (v i 0) * MvPolynomial.X 0 + MvPolynomial.C (v i 1) * MvPolynomial.X 1 +
          MvPolynomial.C (v i 2) * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) ^ 3 = 0 := by
  have hexp :
      ∑ i : Fin 9, MvPolynomial.C (Λ i) *
        (MvPolynomial.C (v i 0) * MvPolynomial.X 0 + MvPolynomial.C (v i 1) * MvPolynomial.X 1 +
          MvPolynomial.C (v i 2) * MvPolynomial.X 2 : MvPolynomial (Fin 3) ℝ) ^ 3 =
      ∑ k : Fin 10, MvPolynomial.C (cubicMultinom k * (veroneseCubicMatrix v *ᵥ Λ) k) *
        MvPolynomial.monomial (triExp k) 1 := by
    simp_rw [expand_cube_tri, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, veroneseCubicMatrix_def, Matrix.of_apply,
      Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hexp]
  constructor
  · intro h; simp [h]
  · intro h
    ext k
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℝ ↦ p.coeff (triExp k)) h
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_sum] at hc
    have hterm : ∀ j : Fin 10,
        (MvPolynomial.C (cubicMultinom j * (veroneseCubicMatrix v *ᵥ Λ) j) *
          MvPolynomial.monomial (triExp j) 1).coeff (triExp k) =
        if j = k then cubicMultinom k * (veroneseCubicMatrix v *ᵥ Λ) k else 0 := fun j ↦ by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : triExp j ≠ triExp k := fun heq ↦ hjk (triExp_injective heq)
        simp [hjk, hne]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
    exact (mul_eq_zero.mp hc).resolve_left (cubicMultinom_ne_zero k)

private noncomputable def cubicPolyOfVec (a : Fin 10 → ℝ) : MvPolynomial (Fin 3) ℝ :=
  ∑ k : Fin 10, MvPolynomial.C (a k) * MvPolynomial.monomial (triExp k) 1

private lemma cubicPolyOfVec_isHomogeneous (a : Fin 10 → ℝ) :
    (cubicPolyOfVec a).IsHomogeneous 3 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
  rw [MvPolynomial.C_mul_monomial, mul_one]
  exact MvPolynomial.isHomogeneous_monomial (a k) (triExp_degree k)

private lemma cubicPolyOfVec_add (a b : Fin 10 → ℝ) :
    cubicPolyOfVec (a + b) = cubicPolyOfVec a + cubicPolyOfVec b := by
  simp [cubicPolyOfVec, add_mul, Finset.sum_add_distrib]

private lemma cubicPolyOfVec_smul (c : ℝ) (a : Fin 10 → ℝ) :
    cubicPolyOfVec (c • a) = MvPolynomial.C c * cubicPolyOfVec a := by
  simp [cubicPolyOfVec, Finset.mul_sum, mul_assoc]

private lemma coeff_triExp_cubicPolyOfVec (a : Fin 10 → ℝ) (k : Fin 10) :
    (cubicPolyOfVec a).coeff (triExp k) = a k := by
  rw [cubicPolyOfVec, MvPolynomial.coeff_sum]
  have hterm : ∀ j : Fin 10,
      (MvPolynomial.C (a j) * MvPolynomial.monomial (triExp j) 1).coeff (triExp k) =
      if j = k then a k else 0 := fun j ↦ by
    by_cases hjk : j = k
    · subst hjk; simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
    · have hne : triExp j ≠ triExp k := fun heq ↦ hjk (triExp_injective heq)
      simp [hjk, hne, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma cubicPolyOfVec_coeff_eq_self {F : MvPolynomial (Fin 3) ℝ}
    (hF : F.IsHomogeneous 3) :
    cubicPolyOfVec (fun k ↦ F.coeff (triExp k)) = F := by
  ext m
  by_cases hm : m.degree = 3
  · obtain ⟨k, rfl⟩ := surj_triExp hm
    exact coeff_triExp_cubicPolyOfVec (fun j ↦ F.coeff (triExp j)) k
  · have h1 : (cubicPolyOfVec (fun k ↦ F.coeff (triExp k))).coeff m = 0 :=
      (cubicPolyOfVec_isHomogeneous _).coeff_eq_zero hm
    have h2 : F.coeff m = 0 := hF.coeff_eq_zero hm
    rw [h1, h2]

private lemma eval_cubicPolyOfVec (a : Fin 10 → ℝ) (w : Fin 3 → ℝ) :
    MvPolynomial.eval w (cubicPolyOfVec a) =
      ∑ k : Fin 10, a k * (w 0 ^ cubicExp k 0 * w 1 ^ cubicExp k 1 * w 2 ^ cubicExp k 2) := by
  simp only [cubicPolyOfVec, map_sum, map_mul, eval_C, monomial_triExp, map_pow, eval_X]

private lemma mulVec_transpose_veronese_apply (v : Fin 9 → (Fin 3 → ℝ)) (a : Fin 10 → ℝ)
    (i : Fin 9) :
    ((veroneseCubicMatrix v)ᵀ *ᵥ a) i = MvPolynomial.eval (v i) (cubicPolyOfVec a) := by
  rw [eval_cubicPolyOfVec]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, veroneseCubicMatrix_def,
    Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private lemma rank_veronese_add_finrank_ker (v : Fin 9 → (Fin 3 → ℝ)) :
    (veroneseCubicMatrix v).rank +
      Module.finrank ℝ (LinearMap.ker (veroneseCubicMatrix v).mulVecLin) = 9 := by
  have h := LinearMap.finrank_range_add_finrank_ker (veroneseCubicMatrix v).mulVecLin
  simpa [Matrix.rank, Module.finrank_fin_fun] using h

private lemma rank_veronese_add_finrank_ker_transpose (v : Fin 9 → (Fin 3 → ℝ)) :
    (veroneseCubicMatrix v).rank +
      Module.finrank ℝ (LinearMap.ker (veroneseCubicMatrix v)ᵀ.mulVecLin) = 10 := by
  have h := LinearMap.finrank_range_add_finrank_ker (veroneseCubicMatrix v)ᵀ.mulVecLin
  have htr : (veroneseCubicMatrix v)ᵀ.rank = (veroneseCubicMatrix v).rank :=
    Matrix.rank_transpose _
  rw [← Matrix.rank, htr, Module.finrank_fin_fun] at h
  exact h

private lemma rank_veronese_le_eight_of_exists_cubic {v : Fin 9 → (Fin 3 → ℝ)}
    (hv : ∀ i, v i ≠ 0) {C₃ : MvPolynomial (Fin 3) ℝ} (hC0 : C₃ ≠ 0) (hCh : C₃.IsHomogeneous 3)
    (hCv : ∀ i : Fin 9, Projectivization.mk ℝ (v i) (hv i) ∈ curveZeroLocus C₃)
    {F : MvPolynomial (Fin 3) ℝ} (hFh : F.IsHomogeneous 3)
    (hFdiff : ∀ c : ℝ, F ≠ MvPolynomial.C c * C₃)
    (hFv : ∀ i : Fin 9, Projectivization.mk ℝ (v i) (hv i) ∈ curveZeroLocus F) :
    (veroneseCubicMatrix v).rank ≤ 8 := by
  let aC : Fin 10 → ℝ := fun k ↦ C₃.coeff (triExp k)
  let aF : Fin 10 → ℝ := fun k ↦ F.coeff (triExp k)
  have haC_ker : aC ∈ LinearMap.ker (veroneseCubicMatrix v)ᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    rw [mulVec_transpose_veronese_apply, cubicPolyOfVec_coeff_eq_self hCh]
    exact (mem_curveZeroLocus_mk_iff hCh (hv i)).mp (hCv i)
  have haF_ker : aF ∈ LinearMap.ker (veroneseCubicMatrix v)ᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    rw [mulVec_transpose_veronese_apply, cubicPolyOfVec_coeff_eq_self hFh]
    exact (mem_curveZeroLocus_mk_iff hFh (hv i)).mp (hFv i)
  let wC : LinearMap.ker (veroneseCubicMatrix v)ᵀ.mulVecLin := ⟨aC, haC_ker⟩
  let wF : LinearMap.ker (veroneseCubicMatrix v)ᵀ.mulVecLin := ⟨aF, haF_ker⟩
  have hli : LinearIndependent ℝ ![wF, wC] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hvec : g 0 • aF + g 1 • aC = 0 := by
      have hval := congrArg Subtype.val hg
      simpa [Fin.sum_univ_two, wF, wC] using hval
    have hpoly : MvPolynomial.C (g 0) * F + MvPolynomial.C (g 1) * C₃ = 0 := by
      have hc := congrArg cubicPolyOfVec hvec
      rw [cubicPolyOfVec_add, cubicPolyOfVec_smul, cubicPolyOfVec_smul,
        cubicPolyOfVec_coeff_eq_self hFh, cubicPolyOfVec_coeff_eq_self hCh] at hc
      simpa [cubicPolyOfVec] using hc
    have hg0 : g 0 = 0 := by
      by_contra hne
      apply hFdiff (-(g 1 / g 0))
      have h1 : MvPolynomial.C (g 0) * (F - MvPolynomial.C (-(g 1 / g 0)) * C₃) = 0 := by
        rw [mul_sub, ← mul_assoc, ← map_mul]
        have : g 0 * -(g 1 / g 0) = -g 1 := by field_simp [hne]
        rw [this, map_neg, neg_mul, sub_neg_eq_add]
        exact hpoly
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by simp [hne]))
    have hg1 : g 1 = 0 := by
      rw [hg0, map_zero, zero_mul, zero_add] at hpoly
      simpa using (mul_eq_zero.mp hpoly).resolve_right hC0
    intro i; fin_cases i <;> assumption
  have h2 : 2 ≤ Module.finrank ℝ (LinearMap.ker (veroneseCubicMatrix v)ᵀ.mulVecLin) := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  have hrk := rank_veronese_add_finrank_ker_transpose v
  omega

private lemma exists_pBar3_cubic_of_rank_veronese_le_eight {v : Fin 9 → (Fin 3 → ℝ)}
    (hv : ∀ i, v i ≠ 0) {C₃ : MvPolynomial (Fin 3) ℝ} (hC0 : C₃ ≠ 0) (hCh : C₃.IsHomogeneous 3)
    (hCv : ∀ i : Fin 9, Projectivization.mk ℝ (v i) (hv i) ∈ curveZeroLocus C₃)
    (hrk : (veroneseCubicMatrix v).rank ≤ 8) :
    ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ InCubicSubspacePBar3 F ∧
      (∀ c : ℝ, F ≠ MvPolynomial.C c * C₃) ∧
      ∀ i : Fin 9, Projectivization.mk ℝ (v i) (hv i) ∈ curveZeroLocus F := by
  let aC : Fin 10 → ℝ := fun k ↦ C₃.coeff (triExp k)
  have haC_ker : aC ∈ LinearMap.ker (veroneseCubicMatrix v)ᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext i
    rw [mulVec_transpose_veronese_apply, cubicPolyOfVec_coeff_eq_self hCh]
    exact (mem_curveZeroLocus_mk_iff hCh (hv i)).mp (hCv i)
  let wC : LinearMap.ker (veroneseCubicMatrix v)ᵀ.mulVecLin := ⟨aC, haC_ker⟩
  have h2 : 2 ≤ Module.finrank ℝ (LinearMap.ker (veroneseCubicMatrix v)ᵀ.mulVecLin) := by
    have h := rank_veronese_add_finrank_ker_transpose v; omega
  have hne_top : Submodule.span ℝ ({wC} : Set _) ≠ ⊤ := by
    intro htop
    have hle : Module.finrank ℝ (LinearMap.ker (veroneseCubicMatrix v)ᵀ.mulVecLin) ≤ 1 := by
      rw [← finrank_top, ← htop]
      by_cases hwC : wC = 0
      · rw [hwC, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · exact (finrank_span_singleton hwC).le
    omega
  have hex : ∃ w : LinearMap.ker (veroneseCubicMatrix v)ᵀ.mulVecLin, w ∉ Submodule.span ℝ {wC} := by
    by_contra hall
    push Not at hall
    exact hne_top (eq_top_iff.mpr fun w _ ↦ hall w)
  obtain ⟨w₁, hw₁⟩ := hex
  let F₁ : MvPolynomial (Fin 3) ℝ := cubicPolyOfVec w₁.1
  have hF₁h : F₁.IsHomogeneous 3 := cubicPolyOfVec_isHomogeneous w₁.1
  have hF₁v : ∀ i : Fin 9, Projectivization.mk ℝ (v i) (hv i) ∈ curveZeroLocus F₁ := fun i ↦ by
    rw [mem_curveZeroLocus_mk_iff hF₁h (hv i), ← mulVec_transpose_veronese_apply]
    exact congrFun (LinearMap.mem_ker.mp w₁.2) i
  have hF₁diff : ∀ c : ℝ, F₁ ≠ MvPolynomial.C c * C₃ := fun c hEq ↦ by
    apply hw₁
    rw [Submodule.mem_span_singleton]
    refine ⟨c, Subtype.ext ?_⟩
    ext k
    have hc := congrArg (fun p : MvPolynomial (Fin 3) ℝ ↦ p.coeff (triExp k)) hEq
    rw [coeff_triExp_cubicPolyOfVec, MvPolynomial.coeff_C_mul] at hc
    simpa [wC, aC] using hc.symm
  have hex_k : ∃ k : Fin 10, C₃.coeff (triExp k) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hC0
    rw [← cubicPolyOfVec_coeff_eq_self hCh]
    simp [cubicPolyOfVec, hall]
  obtain ⟨k₀, hk₀⟩ := hex_k
  let d : ℝ := F₁.coeff (triExp k₀) / C₃.coeff (triExp k₀)
  let F : MvPolynomial (Fin 3) ℝ := F₁ - MvPolynomial.C d * C₃
  have hFh : F.IsHomogeneous 3 :=
    hF₁h.sub (by simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) d).mul hCh)
  have hFdiff : ∀ c : ℝ, F ≠ MvPolynomial.C c * C₃ := fun c hEq ↦ by
    apply hF₁diff (c + d)
    rw [map_add, add_mul]
    linear_combination hEq
  have hF0 : F ≠ 0 := by
    intro h0; exact hFdiff 0 (by simp [h0])
  have hFpBar : InCubicSubspacePBar3 F := by
    refine ⟨hFh, triExp k₀, triExp_degree k₀, ?_⟩
    have hsub : F.coeff (triExp k₀) =
        F₁.coeff (triExp k₀) - (MvPolynomial.C d * C₃).coeff (triExp k₀) :=
      map_sub (MvPolynomial.coeffAddMonoidHom (triExp k₀)) F₁ (MvPolynomial.C d * C₃)
    rw [hsub, MvPolynomial.coeff_C_mul]
    simp only [d, div_mul_cancel₀ _ hk₀, sub_self]
  have hFv : ∀ i : Fin 9, Projectivization.mk ℝ (v i) (hv i) ∈ curveZeroLocus F := fun i ↦ by
    rw [mem_curveZeroLocus_mk_iff hFh (hv i)]
    have h1 := (mem_curveZeroLocus_mk_iff hF₁h (hv i)).mp (hF₁v i)
    have h2 := (mem_curveZeroLocus_mk_iff hCh (hv i)).mp (hCv i)
    simp [F, h1, h2]
  exact ⟨F, hF0, hFpBar, hFdiff, hFv⟩

end VeroneseCubic

/-! ### 2. Theorem 5.8 and Remark 5.9 for $S_3^2(\Delta_{MS}^2)$ -/

section GeneralizedMS2Duality

namespace GeneralizedMorganScottConfig

variable (G : GeneralizedMorganScottConfig 2)

private lemma lC_linear_ne_zero (i : Fin 3) : (G.lC i).linear ≠ 0 := by
  have h : signedArea G.base.c (G.ptC i) G.base.a ≠ 0 := by
    have ha := G.aC_ne_zero i
    rw [G.aC_def] at ha
    exact fun h0 ↦ ha (by simp [h0])
  rw [G.lC_def]; exact line_ne_zero_of_signedArea h

private lemma lA_linear_ne_zero (j : Fin 3) : (G.lA j).linear ≠ 0 := by
  have h : signedArea G.base.a (G.ptA j) G.base.b ≠ 0 := by
    have ha := G.aA_ne_zero j
    rw [G.aA_def] at ha
    exact fun h0 ↦ ha (by simp [h0])
  rw [G.lA_def]; exact line_ne_zero_of_signedArea h

private lemma lB_linear_ne_zero (r : Fin 3) : (G.lB r).linear ≠ 0 := by
  have h : signedArea G.base.b (G.ptB r) G.base.c ≠ 0 := by
    have ha := G.aB_ne_zero r
    rw [G.aB_def] at ha
    exact fun h0 ↦ ha (by simp [h0])
  rw [G.lB_def]; exact line_ne_zero_of_signedArea h

/-- The nine homogeneous dual ray vectors `((α_i, β_i, γ_i))_{i=1}^9` of the nine outer rays
`lC 0..2, lA 0..2, lB 0..2` of a generalized Morgan-Scott configuration $\Delta_{MS}^2$. -/
noncomputable def dualRayVec : Fin 9 → (Fin 3 → ℝ)
  | 0 => affineLineVec (G.lC 0)
  | 1 => affineLineVec (G.lC 1)
  | 2 => affineLineVec (G.lC 2)
  | 3 => affineLineVec (G.lA 0)
  | 4 => affineLineVec (G.lA 1)
  | 5 => affineLineVec (G.lA 2)
  | 6 => affineLineVec (G.lB 0)
  | 7 => affineLineVec (G.lB 1)
  | 8 => affineLineVec (G.lB 2)

/-- Unfolding equation for `GeneralizedMorganScottConfig.dualRayVec`. -/
theorem dualRayVec_def :
    G.dualRayVec =
      ![affineLineVec (G.lC 0), affineLineVec (G.lC 1), affineLineVec (G.lC 2),
        affineLineVec (G.lA 0), affineLineVec (G.lA 1), affineLineVec (G.lA 2),
        affineLineVec (G.lB 0), affineLineVec (G.lB 1), affineLineVec (G.lB 2)] := by
  ext i j; fin_cases i <;> rfl

/-- Each of the nine dual ray vectors `G.dualRayVec i` is nonzero. -/
theorem dualRayVec_ne_zero (i : Fin 9) : G.dualRayVec i ≠ 0 := by
  fin_cases i
  · exact affineLineVec_ne_zero (G.lC_linear_ne_zero 0)
  · exact affineLineVec_ne_zero (G.lC_linear_ne_zero 1)
  · exact affineLineVec_ne_zero (G.lC_linear_ne_zero 2)
  · exact affineLineVec_ne_zero (G.lA_linear_ne_zero 0)
  · exact affineLineVec_ne_zero (G.lA_linear_ne_zero 1)
  · exact affineLineVec_ne_zero (G.lA_linear_ne_zero 2)
  · exact affineLineVec_ne_zero (G.lB_linear_ne_zero 0)
  · exact affineLineVec_ne_zero (G.lB_linear_ne_zero 1)
  · exact affineLineVec_ne_zero (G.lB_linear_ne_zero 2)

/-- The nine projective dual ray points `p_i = [(α_i, β_i, γ_i)] ∈ ℙ²(ℝ)` of
`G : GeneralizedMorganScottConfig 2`. -/
noncomputable def dualRayPoint (i : Fin 9) : ℙ ℝ (Fin 3 → ℝ) :=
  Projectivization.mk ℝ (G.dualRayVec i) (G.dualRayVec_ne_zero i)

/-- Unfolding equation for `GeneralizedMorganScottConfig.dualRayPoint`. -/
theorem dualRayPoint_def (i : Fin 9) :
    G.dualRayPoint i = Projectivization.mk ℝ (G.dualRayVec i) (G.dualRayVec_ne_zero i) := by
  rfl

/-- The reducible inner-triangle cubic $C_3 = l_a \cdot l_b \cdot l_c$ vanishing on the dual lines
of the three inner vertices `a, b, c`. -/
noncomputable def innerTriangleCubic : MvPolynomial (Fin 3) ℝ :=
  linePoly (ptProj G.base.a) * linePoly (ptProj G.base.b) * linePoly (ptProj G.base.c)

/-- Unfolding equation for `GeneralizedMorganScottConfig.innerTriangleCubic`. -/
theorem innerTriangleCubic_def :
    G.innerTriangleCubic =
      linePoly (ptProj G.base.a) * linePoly (ptProj G.base.b) * linePoly (ptProj G.base.c) := by
  rfl

/-- The inner-triangle cubic `G.innerTriangleCubic` is nonzero. -/
theorem innerTriangleCubic_ne_zero : G.innerTriangleCubic ≠ 0 := by
  rw [innerTriangleCubic_def]
  exact mul_ne_zero (mul_ne_zero (linePoly_ne_zero _) (linePoly_ne_zero _)) (linePoly_ne_zero _)

/-- The inner-triangle cubic `G.innerTriangleCubic` is homogeneous of degree 3. -/
theorem innerTriangleCubic_isHomogeneous : G.innerTriangleCubic.IsHomogeneous 3 := by
  rw [innerTriangleCubic_def]
  simpa using ((isHomogeneous_linePoly (ptProj G.base.a)).mul
    (isHomogeneous_linePoly (ptProj G.base.b))).mul (isHomogeneous_linePoly (ptProj G.base.c))

/-- Every dual ray point `G.dualRayPoint i` lies on the inner-triangle cubic
`G.innerTriangleCubic`. -/
theorem dualRayPoint_mem_innerTriangleCubic (i : Fin 9) :
    G.dualRayPoint i ∈ curveZeroLocus G.innerTriangleCubic := by
  have hmem (ℓ : Pt →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0) (p : Pt) (hp : ℓ p = 0) :
      Projectivization.mk ℝ (affineLineVec ℓ) (affineLineVec_ne_zero hℓ) ∈
        curveZeroLocus (linePoly (ptProj p)) := by
    rw [curveZeroLocus_linePoly, SetLike.mem_coe, mem_dualLine_comm, ← affineLineProj_def]
    exact (ptProj_mem_dualLine_affineLineProj_iff p ℓ hℓ).mpr hp
  have hab : (linePoly (ptProj G.base.a) * linePoly (ptProj G.base.b)).IsHomogeneous 2 := by
    simpa using (isHomogeneous_linePoly _).mul (isHomogeneous_linePoly _)
  rw [innerTriangleCubic_def, curveZeroLocus_mul hab (isHomogeneous_linePoly _),
    curveZeroLocus_mul (isHomogeneous_linePoly _) (isHomogeneous_linePoly _)]
  fin_cases i
  · exact Or.inr (hmem (G.lC 0) (G.lC_linear_ne_zero 0) G.base.c
      (by rw [G.lC_def, lineFunctional_apply]; exact signedArea_self_outer _ _))
  · exact Or.inr (hmem (G.lC 1) (G.lC_linear_ne_zero 1) G.base.c
      (by rw [G.lC_def, lineFunctional_apply]; exact signedArea_self_outer _ _))
  · exact Or.inr (hmem (G.lC 2) (G.lC_linear_ne_zero 2) G.base.c
      (by rw [G.lC_def, lineFunctional_apply]; exact signedArea_self_outer _ _))
  · exact Or.inl (Or.inl (hmem (G.lA 0) (G.lA_linear_ne_zero 0) G.base.a
      (by rw [G.lA_def, lineFunctional_apply]; exact signedArea_self_outer _ _)))
  · exact Or.inl (Or.inl (hmem (G.lA 1) (G.lA_linear_ne_zero 1) G.base.a
      (by rw [G.lA_def, lineFunctional_apply]; exact signedArea_self_outer _ _)))
  · exact Or.inl (Or.inl (hmem (G.lA 2) (G.lA_linear_ne_zero 2) G.base.a
      (by rw [G.lA_def, lineFunctional_apply]; exact signedArea_self_outer _ _)))
  · exact Or.inl (Or.inr (hmem (G.lB 0) (G.lB_linear_ne_zero 0) G.base.b
      (by rw [G.lB_def, lineFunctional_apply]; exact signedArea_self_outer _ _)))
  · exact Or.inl (Or.inr (hmem (G.lB 1) (G.lB_linear_ne_zero 1) G.base.b
      (by rw [G.lB_def, lineFunctional_apply]; exact signedArea_self_outer _ _)))
  · exact Or.inl (Or.inr (hmem (G.lB 2) (G.lB_linear_ne_zero 2) G.base.b
      (by rw [G.lB_def, lineFunctional_apply]; exact signedArea_self_outer _ _)))

private def pack9 (c : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) : Fin 9 → ℝ
  | 0 => c.1 0 | 1 => c.1 1 | 2 => c.1 2
  | 3 => c.2.1 0 | 4 => c.2.1 1 | 5 => c.2.1 2
  | 6 => c.2.2 0 | 7 => c.2.2 1 | 8 => c.2.2 2

private def unpack9 (Λ : Fin 9 → ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (![Λ 0, Λ 1, Λ 2], ![Λ 3, Λ 4, Λ 5], ![Λ 6, Λ 7, Λ 8])

private lemma pack9_unpack9 (Λ : Fin 9 → ℝ) : pack9 (unpack9 Λ) = Λ := by
  ext i; fin_cases i <;> rfl

private lemma unpack9_pack9 (c : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    unpack9 (pack9 c) = c := by
  rcases c with ⟨c₁, c₂, c₃⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i; fin_cases i <;> rfl)

private lemma pack9_add (x y : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    pack9 (x + y) = pack9 x + pack9 y := by
  ext i; fin_cases i <;> rfl

private lemma pack9_smul (r : ℝ) (x : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    pack9 (r • x) = r • pack9 x := by
  ext i; fin_cases i <;> rfl

private lemma pack9_mem_ker_veronese_iff (l₁ l₂ l₃ : Fin 3 → (Pt →ᵃ[ℝ] ℝ))
    (c : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    let v : Fin 9 → (Fin 3 → ℝ) :=
      ![affineLineVec (l₁ 0), affineLineVec (l₁ 1), affineLineVec (l₁ 2),
        affineLineVec (l₂ 0), affineLineVec (l₂ 1), affineLineVec (l₂ 2),
        affineLineVec (l₃ 0), affineLineVec (l₃ 1), affineLineVec (l₃ 2)]
    pack9 c ∈ LinearMap.ker (veroneseCubicMatrix v).mulVecLin ↔
      c ∈ msGlobalSyzygySpace 2 l₁ l₂ l₃ := by
  intro v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, veroneseCubicMatrix_mulVec_eq_zero_iff_biv,
    mem_msGlobalSyzygySpace_iff]
  have h0 : v 0 = affineLineVec (l₁ 0) := rfl
  have h1 : v 1 = affineLineVec (l₁ 1) := rfl
  have h2 : v 2 = affineLineVec (l₁ 2) := rfl
  have h3 : v 3 = affineLineVec (l₂ 0) := rfl
  have h4 : v 4 = affineLineVec (l₂ 1) := rfl
  have h5 : v 5 = affineLineVec (l₂ 2) := rfl
  have h6 : v 6 = affineLineVec (l₃ 0) := rfl
  have h7 : v 7 = affineLineVec (l₃ 1) := rfl
  have h8 : v 8 = affineLineVec (l₃ 2) := rfl
  have hsum :
      (∑ i : Fin 9, MvPolynomial.C (pack9 c i) *
        (MvPolynomial.C (v i 0) * MvPolynomial.X 0 + MvPolynomial.C (v i 1) * MvPolynomial.X 1 +
          MvPolynomial.C (v i 2) : MvPolynomial (Fin 2) ℝ) ^ 3) =
      (∑ i : Fin 3, MvPolynomial.C (c.1 i) * affineToMvPoly (l₁ i) ^ 3) +
      (∑ j : Fin 3, MvPolynomial.C (c.2.1 j) * affineToMvPoly (l₂ j) ^ 3) +
      (∑ r : Fin 3, MvPolynomial.C (c.2.2 r) * affineToMvPoly (l₃ r) ^ 3) := by
    rw [sum_fin9, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      h0, h1, h2, h3, h4, h5, h6, h7, h8]
    simp only [pack9, ← affineToMvPoly_eq_affineLineVec]
    ring
  rw [hsum]

private lemma pack9_mem_ker_veronese_G_iff (c : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    pack9 c ∈ LinearMap.ker (veroneseCubicMatrix G.dualRayVec).mulVecLin ↔
      c ∈ msGlobalSyzygySpace 2 G.lC G.lA G.lB := by
  rw [G.dualRayVec_def]
  exact pack9_mem_ker_veronese_iff G.lC G.lA G.lB c

/-- Linear isomorphism between the degree-3 global power-syzygy space
`msGlobalSyzygySpace 2 G.lC G.lA G.lB` and the right kernel of the
$10 \times 9$ cubic Veronese matrix `veroneseCubicMatrix G.dualRayVec`. -/
noncomputable def msGlobalSyzygyEquivKerVeronese :
    msGlobalSyzygySpace 2 G.lC G.lA G.lB ≃ₗ[ℝ]
      LinearMap.ker (veroneseCubicMatrix G.dualRayVec).mulVecLin where
  toFun Λ := ⟨pack9 Λ.1, (G.pack9_mem_ker_veronese_G_iff Λ.1).mpr Λ.2⟩
  invFun w := ⟨unpack9 w.1,
    (G.pack9_mem_ker_veronese_G_iff (unpack9 w.1)).mp (by rw [pack9_unpack9]; exact w.2)⟩
  left_inv Λ := Subtype.ext (unpack9_pack9 Λ.1)
  right_inv w := Subtype.ext (pack9_unpack9 w.1)
  map_add' x y := Subtype.ext (pack9_add x.1 y.1)
  map_smul' r x := Subtype.ext (pack9_smul r x.1)

private lemma finrank_ker_veronese_eq_finrank_conf :
    Module.finrank ℝ (LinearMap.ker (veroneseCubicMatrix G.dualRayVec).mulVecLin) =
      Module.finrank ℝ (msConformalitySpace 2 G.base.u G.base.v G.base.w G.lC G.lA G.lB) := by
  have e1 := msConformalityToGlobalSyzygyEquiv 2 G.base.u_c G.base.v_c G.base.w_c G.base.v_a
    G.base.w_a G.base.u_a G.base.w_b G.base.u_b G.base.v_b G.lC_eq G.lA_eq G.lB_eq
  rw [← G.msGlobalSyzygyEquivKerVeronese.finrank_eq, e1.finrank_eq]

private lemma finrank_ker_veronese_le_one :
    Module.finrank ℝ (LinearMap.ker (veroneseCubicMatrix G.dualRayVec).mulVecLin) ≤ 1 := by
  rw [G.finrank_ker_veronese_eq_finrank_conf]
  have h1 := finrank_msConformalitySpace_eq_one_iff 2 G.base.u_c G.base.v_c G.base.w_c G.base.v_a
    G.base.w_a G.base.u_a G.base.w_b G.base.u_b G.base.v_b G.lC_eq G.lA_eq G.lB_eq
    G.aC_ne_zero G.bC_ne_zero G.pairwise_ratio_C G.aA_ne_zero G.bA_ne_zero G.pairwise_ratio_A
    G.aB_ne_zero G.bB_ne_zero G.pairwise_ratio_B
  have h0 := finrank_msConformalitySpace_eq_zero_iff 2 G.base.u_c G.base.v_c G.base.w_c G.base.v_a
    G.base.w_a G.base.u_a G.base.w_b G.base.u_b G.base.v_b G.lC_eq G.lA_eq G.lB_eq
    G.aC_ne_zero G.bC_ne_zero G.pairwise_ratio_C G.aA_ne_zero G.bA_ne_zero G.pairwise_ratio_A
    G.aB_ne_zero G.bB_ne_zero G.pairwise_ratio_B
  by_cases hr : ((∏ i, G.aC i) / (∏ i, G.bC i)) * ((∏ j, G.aA j) / (∏ j, G.bA j)) *
      ((∏ r, G.aB r) / (∏ r, G.bB r)) = (-1 : ℝ) ^ (2 + 1)
  · rw [h1.mpr hr]
  · rw [h0.mpr hr]; exact Nat.zero_le 1

/-- Lower rank bound `8 ≤ rank 𝕄` for the $10 \times 9$ cubic Veronese matrix of any
$\Delta_{MS}^2$ configuration. -/
theorem eight_le_rank_veroneseCubicMatrix :
    8 ≤ (veroneseCubicMatrix G.dualRayVec).rank := by
  have hsum := rank_veronese_add_finrank_ker G.dualRayVec
  have hle := G.finrank_ker_veronese_le_one
  omega

/-- The spline space $S_3^2(\Delta_{MS}^2)$ is singular (`finrank = 11`) if and only if the
$10 \times 9$ cubic Veronese matrix $\mathbb{M}$ has rank `8`. -/
theorem finrank_S32_eq_eleven_iff_rank_veronese_eq_eight :
    Module.finrank ℝ (bivariateSplineSpace G.triangles 3 2) = 11 ↔
      (veroneseCubicMatrix G.dualRayVec).rank = 8 := by
  have hdim : Module.finrank ℝ (bivariateSplineSpace G.triangles 3 2) =
      10 + Module.finrank ℝ (LinearMap.ker (veroneseCubicMatrix G.dualRayVec).mulVecLin) := by
    have h := finrank_bivariateSplineSpace_eq_choose_add G.triangles 3 2 .inner
    norm_num only [Nat.choose] at h
    rw [h, G.homogeneousEquivMsConformality.finrank_eq, G.finrank_ker_veronese_eq_finrank_conf]
  have hsum := rank_veronese_add_finrank_ker G.dualRayVec
  omega

/-- The spline space $S_3^2(\Delta_{MS}^2)$ has generic dimension `10` if and only if the
$10 \times 9$ cubic Veronese matrix $\mathbb{M}$ has full column rank `9`. -/
theorem finrank_S32_eq_ten_iff_rank_veronese_eq_nine :
    Module.finrank ℝ (bivariateSplineSpace G.triangles 3 2) = 10 ↔
      (veroneseCubicMatrix G.dualRayVec).rank = 9 := by
  have hdim : Module.finrank ℝ (bivariateSplineSpace G.triangles 3 2) =
      10 + Module.finrank ℝ (LinearMap.ker (veroneseCubicMatrix G.dualRayVec).mulVecLin) := by
    have h := finrank_bivariateSplineSpace_eq_choose_add G.triangles 3 2 .inner
    norm_num only [Nat.choose] at h
    rw [h, G.homogeneousEquivMsConformality.finrank_eq, G.finrank_ker_veronese_eq_finrank_conf]
  have hsum := rank_veronese_add_finrank_ker G.dualRayVec
  omega

/-- **Luo–Wang criterion**: the spline space $S_3^2(\Delta_{MS}^2)$ is singular (`finrank = 11`)
if and only if the nine dual ray points `G.dualRayPoint` lie on a nonzero plane cubic in
$\bar{\mathbb{P}}_3$ differing from $C_3 = l_a \cdot l_b \cdot l_c$. -/
theorem finrank_S32_eq_eleven_iff_exists_pBar3_cubic :
    Module.finrank ℝ (bivariateSplineSpace G.triangles 3 2) = 11 ↔
      ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ InCubicSubspacePBar3 F ∧
        (∀ c : ℝ, F ≠ MvPolynomial.C c * G.innerTriangleCubic) ∧
        ∀ i : Fin 9, G.dualRayPoint i ∈ curveZeroLocus F := by
  rw [G.finrank_S32_eq_eleven_iff_rank_veronese_eq_eight]
  constructor
  · intro hrk
    exact exists_pBar3_cubic_of_rank_veronese_le_eight G.dualRayVec_ne_zero
      G.innerTriangleCubic_ne_zero G.innerTriangleCubic_isHomogeneous
      G.dualRayPoint_mem_innerTriangleCubic hrk.le
  · rintro ⟨F, _, hFpBar, hFdiff, hFv⟩
    have hle := rank_veronese_le_eight_of_exists_cubic G.dualRayVec_ne_zero
      G.innerTriangleCubic_ne_zero G.innerTriangleCubic_isHomogeneous
      G.dualRayPoint_mem_innerTriangleCubic hFpBar.1 hFdiff hFv
    have hge := G.eight_le_rank_veroneseCubicMatrix
    omega

/-- **General cubic singularity criterion**: the spline space $S_3^2(\Delta_{MS}^2)$ is singular
(`finrank = 11`) if and only if the nine dual ray points `G.dualRayPoint` lie on any nonzero
homogeneous cubic differing from $C_3 = l_a \cdot l_b \cdot l_c$. -/
theorem finrank_S32_eq_eleven_iff_exists_cubic :
    Module.finrank ℝ (bivariateSplineSpace G.triangles 3 2) = 11 ↔
      ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.IsHomogeneous 3 ∧
        (∀ c : ℝ, F ≠ MvPolynomial.C c * G.innerTriangleCubic) ∧
        ∀ i : Fin 9, G.dualRayPoint i ∈ curveZeroLocus F := by
  constructor
  · intro h11
    obtain ⟨F, hF0, hFpBar, hFdiff, hFv⟩ := G.finrank_S32_eq_eleven_iff_exists_pBar3_cubic.mp h11
    exact ⟨F, hF0, hFpBar.1, hFdiff, hFv⟩
  · rintro ⟨F, _, hFh, hFdiff, hFv⟩
    rw [G.finrank_S32_eq_eleven_iff_rank_veronese_eq_eight]
    have hle := rank_veronese_le_eight_of_exists_cubic G.dualRayVec_ne_zero
      G.innerTriangleCubic_ne_zero G.innerTriangleCubic_isHomogeneous
      G.dualRayPoint_mem_innerTriangleCubic hFh hFdiff hFv
    have hge := G.eight_le_rank_veroneseCubicMatrix
    omega

/-! ### 3. Appendix 5.2 Spline-Duality Proofs of Theorem 4.1 -/

/-- Exact evaluation of `triangleCharacteristicProduct` on the nine dual ray points of
`G : GeneralizedMorganScottConfig 2`. -/
theorem triangleCharacteristicProduct_dualRayPoints :
    triangleCharacteristicProduct G.base.not_isConcurrent_innerPts
      ![G.dualRayPoint 0, G.dualRayPoint 1, G.dualRayPoint 2]
      ![G.dualRayPoint 3, G.dualRayPoint 4, G.dualRayPoint 5]
      ![G.dualRayPoint 6, G.dualRayPoint 7, G.dualRayPoint 8] =
    ((∏ i : Fin 3, G.bC i) / (∏ i : Fin 3, G.aC i)) *
      ((∏ j : Fin 3, G.bA j) / (∏ j : Fin 3, G.aA j)) *
      ((∏ r : Fin 3, G.bB r) / (∏ r : Fin 3, G.aB r)) := by
  have hm := G.base.dualTriangle_meetPoints
  have hu_mem : affineLineVec G.base.u ∈
      (meetPoint (pairwise_ne_of_not_isConcurrent
        G.base.not_isConcurrent_innerPts).2.2).submodule := by
    rw [hm.1, MorganScottConfig.dualInnerLines_def]
    simp [affineLineProj_def, Projectivization.submodule_mk]
  have hv_mem : affineLineVec G.base.v ∈
      (meetPoint (pairwise_ne_of_not_isConcurrent
        G.base.not_isConcurrent_innerPts).1).submodule := by
    rw [hm.2.1, MorganScottConfig.dualInnerLines_def]
    simp [affineLineProj_def, Projectivization.submodule_mk]
  have hw_mem : affineLineVec G.base.w ∈
      (meetPoint (pairwise_ne_of_not_isConcurrent
        G.base.not_isConcurrent_innerPts).2.1).submodule := by
    rw [hm.2.2, MorganScottConfig.dualInnerLines_def]
    simp [affineLineProj_def, Projectivization.submodule_mk]
  have hmem (ℓ : Pt →ᵃ[ℝ] ℝ) (hℓ : ℓ.linear ≠ 0) (p : Pt) (hp : ℓ p = 0) :
      Projectivization.mk ℝ (affineLineVec ℓ) (affineLineVec_ne_zero hℓ) ∈
        dualLine (ptProj p) := by
    rw [mem_dualLine_comm, ← affineLineProj_def]
    exact (ptProj_mem_dualLine_affineLineProj_iff p ℓ hℓ).mpr hp
  have hincC : ∀ i : Fin 3,
      (![G.dualRayPoint 0, G.dualRayPoint 1, G.dualRayPoint 2] i) ∈ dualLine (ptProj G.base.c) := by
    intro i; fin_cases i <;>
      exact hmem (G.lC _) (G.lC_linear_ne_zero _) G.base.c
        (by rw [G.lC_def, lineFunctional_apply]; exact signedArea_self_outer _ _)
  have hincA : ∀ j : Fin 3,
      (![G.dualRayPoint 3, G.dualRayPoint 4, G.dualRayPoint 5] j) ∈ dualLine (ptProj G.base.a) := by
    intro j; fin_cases j <;>
      exact hmem (G.lA _) (G.lA_linear_ne_zero _) G.base.a
        (by rw [G.lA_def, lineFunctional_apply]; exact signedArea_self_outer _ _)
  have hincB : ∀ r : Fin 3,
      (![G.dualRayPoint 6, G.dualRayPoint 7, G.dualRayPoint 8] r) ∈ dualLine (ptProj G.base.b) := by
    intro r; fin_cases r <;>
      exact hmem (G.lB _) (G.lB_linear_ne_zero _) G.base.b
        (by rw [G.lB_def, lineFunctional_apply]; exact signedArea_self_outer _ _)
  have hne := pairwise_ne_of_not_isConcurrent G.base.not_isConcurrent_dualInnerLines
  have huv : Projectivization.mk ℝ (affineLineVec G.base.u)
        (affineLineVec_ne_zero G.base.u_linear_ne_zero) ≠
      Projectivization.mk ℝ (affineLineVec G.base.v)
        (affineLineVec_ne_zero G.base.v_linear_ne_zero) := by
    simpa [MorganScottConfig.dualInnerLines_def, affineLineProj_def] using hne.1
  have hvw : Projectivization.mk ℝ (affineLineVec G.base.v)
        (affineLineVec_ne_zero G.base.v_linear_ne_zero) ≠
      Projectivization.mk ℝ (affineLineVec G.base.w)
        (affineLineVec_ne_zero G.base.w_linear_ne_zero) := by
    simpa [MorganScottConfig.dualInnerLines_def, affineLineProj_def] using hne.2.1
  have hwu : Projectivization.mk ℝ (affineLineVec G.base.w)
        (affineLineVec_ne_zero G.base.w_linear_ne_zero) ≠
      Projectivization.mk ℝ (affineLineVec G.base.u)
        (affineLineVec_ne_zero G.base.u_linear_ne_zero) := by
    simpa [MorganScottConfig.dualInnerLines_def, affineLineProj_def] using hne.2.2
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
  have hC : ∀ i : Fin 3,
      Projectivization.mk ℝ (G.dualRayVec ⟨i.1, by omega⟩) (G.dualRayVec_ne_zero _) ≠
        Projectivization.mk ℝ (affineLineVec G.base.u)
          (affineLineVec_ne_zero G.base.u_linear_ne_zero) ∧
      Projectivization.mk ℝ (G.dualRayVec ⟨i.1, by omega⟩) (G.dualRayVec_ne_zero _) ≠
        Projectivization.mk ℝ (affineLineVec G.base.v)
          (affineLineVec_ne_zero G.base.v_linear_ne_zero) := by
    intro i; fin_cases i
    · exact hoff _ _ huv (G.aC_ne_zero 0) (G.bC_ne_zero 0)
        (G.dualRayVec_ne_zero 0) (by simp [dualRayVec, G.lC_eq])
    · exact hoff _ _ huv (G.aC_ne_zero 1) (G.bC_ne_zero 1)
        (G.dualRayVec_ne_zero 1) (by simp [dualRayVec, G.lC_eq])
    · exact hoff _ _ huv (G.aC_ne_zero 2) (G.bC_ne_zero 2)
        (G.dualRayVec_ne_zero 2) (by simp [dualRayVec, G.lC_eq])
  have hA : ∀ j : Fin 3,
      Projectivization.mk ℝ (G.dualRayVec ⟨j.1 + 3, by omega⟩) (G.dualRayVec_ne_zero _) ≠
        Projectivization.mk ℝ (affineLineVec G.base.v)
          (affineLineVec_ne_zero G.base.v_linear_ne_zero) ∧
      Projectivization.mk ℝ (G.dualRayVec ⟨j.1 + 3, by omega⟩) (G.dualRayVec_ne_zero _) ≠
        Projectivization.mk ℝ (affineLineVec G.base.w)
          (affineLineVec_ne_zero G.base.w_linear_ne_zero) := by
    intro j; fin_cases j
    · exact hoff _ _ hvw (G.aA_ne_zero 0) (G.bA_ne_zero 0)
        (G.dualRayVec_ne_zero 3) (by simp [dualRayVec, G.lA_eq])
    · exact hoff _ _ hvw (G.aA_ne_zero 1) (G.bA_ne_zero 1)
        (G.dualRayVec_ne_zero 4) (by simp [dualRayVec, G.lA_eq])
    · exact hoff _ _ hvw (G.aA_ne_zero 2) (G.bA_ne_zero 2)
        (G.dualRayVec_ne_zero 5) (by simp [dualRayVec, G.lA_eq])
  have hB : ∀ r : Fin 3,
      Projectivization.mk ℝ (G.dualRayVec ⟨r.1 + 6, by omega⟩) (G.dualRayVec_ne_zero _) ≠
        Projectivization.mk ℝ (affineLineVec G.base.w)
          (affineLineVec_ne_zero G.base.w_linear_ne_zero) ∧
      Projectivization.mk ℝ (G.dualRayVec ⟨r.1 + 6, by omega⟩) (G.dualRayVec_ne_zero _) ≠
        Projectivization.mk ℝ (affineLineVec G.base.u)
          (affineLineVec_ne_zero G.base.u_linear_ne_zero) := by
    intro r; fin_cases r
    · exact hoff _ _ hwu (G.aB_ne_zero 0) (G.bB_ne_zero 0)
        (G.dualRayVec_ne_zero 6) (by simp [dualRayVec, G.lB_eq])
    · exact hoff _ _ hwu (G.aB_ne_zero 1) (G.bB_ne_zero 1)
        (G.dualRayVec_ne_zero 7) (by simp [dualRayVec, G.lB_eq])
    · exact hoff _ _ hwu (G.aB_ne_zero 2) (G.bB_ne_zero 2)
        (G.dualRayVec_ne_zero 8) (by simp [dualRayVec, G.lB_eq])
  have hm0 := hm.1; have hm1 := hm.2.1; have hm2 := hm.2.2
  simp only [MorganScottConfig.dualInnerLines_def, affineLineProj_def] at hm0 hm1 hm2
  rw [← triangleCharacteristicProduct_eq_of_reps G.base.not_isConcurrent_innerPts
      (affineLineVec_ne_zero G.base.u_linear_ne_zero)
      (affineLineVec_ne_zero G.base.v_linear_ne_zero)
      (affineLineVec_ne_zero G.base.w_linear_ne_zero)
      hu_mem hv_mem hw_mem hincC hincA hincB
      (fun i ↦ by fin_cases i <;> [exact hm0 ▸ (hC 0).1; exact hm0 ▸ (hC 1).1;
        exact hm0 ▸ (hC 2).1])
      (fun i ↦ by fin_cases i <;> [exact hm1 ▸ (hC 0).2; exact hm1 ▸ (hC 1).2;
        exact hm1 ▸ (hC 2).2])
      (fun j ↦ by fin_cases j <;> [exact hm1 ▸ (hA 0).1; exact hm1 ▸ (hA 1).1;
        exact hm1 ▸ (hA 2).1])
      (fun j ↦ by fin_cases j <;> [exact hm2 ▸ (hA 0).2; exact hm2 ▸ (hA 1).2;
        exact hm2 ▸ (hA 2).2])
      (fun r ↦ by fin_cases r <;> [exact hm2 ▸ (hB 0).1; exact hm2 ▸ (hB 1).1;
        exact hm2 ▸ (hB 2).1])
      (fun r ↦ by fin_cases r <;> [exact hm0 ▸ (hB 0).2; exact hm0 ▸ (hB 1).2;
        exact hm0 ▸ (hB 2).2])]
  have hmk {p q : Fin 3 → ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
      (hpq : Projectivization.mk ℝ p hp ≠ Projectivization.mk ℝ q hq)
      {v : Fin 3 → ℝ} (hv : v ≠ 0) {α β : ℝ} (heq : v = α • p + β • q) :
      coordRatio p q (Projectivization.mk ℝ v hv) = β / α := by
    subst heq; exact coordRatio_mk hp hq hpq α β hv
  have hrC : ∀ i : Fin 3,
      coordRatio (affineLineVec G.base.u) (affineLineVec G.base.v)
        (![G.dualRayPoint 0, G.dualRayPoint 1, G.dualRayPoint 2] i) = G.bC i / G.aC i := by
    intro i; fin_cases i <;>
      exact hmk _ _ huv (G.dualRayVec_ne_zero _) (by simp [dualRayVec, G.lC_eq])
  have hrA : ∀ j : Fin 3,
      coordRatio (affineLineVec G.base.v) (affineLineVec G.base.w)
        (![G.dualRayPoint 3, G.dualRayPoint 4, G.dualRayPoint 5] j) = G.bA j / G.aA j := by
    intro j; fin_cases j <;>
      exact hmk _ _ hvw (G.dualRayVec_ne_zero _) (by simp [dualRayVec, G.lA_eq])
  have hrB : ∀ r : Fin 3,
      coordRatio (affineLineVec G.base.w) (affineLineVec G.base.u)
        (![G.dualRayPoint 6, G.dualRayPoint 7, G.dualRayPoint 8] r) = G.bB r / G.aB r := by
    intro r; fin_cases r <;>
      exact hmk _ _ hwu (G.dualRayVec_ne_zero _) (by simp [dualRayVec, G.lB_eq])
  simp only [characteristicRatio_def, hrC, hrA, hrB, Finset.prod_div_distrib]

/-- **Spline-duality cubic invariant on $\Delta_{MS}^2$**: if the nine dual ray points
`G.dualRayPoint` lie on a nonzero cubic `F` differing from `G.innerTriangleCubic`, then
$S_3^2(\Delta_{MS}^2)$ is singular (`finrank = 11`), and hence their triangle characteristic
product equals `-1`. -/
theorem cubic_characteristicNumber_eq_neg_one_via_S32
    (hF : ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.IsHomogeneous 3 ∧
      (∀ c : ℝ, F ≠ MvPolynomial.C c * G.innerTriangleCubic) ∧
      ∀ i : Fin 9, G.dualRayPoint i ∈ curveZeroLocus F) :
    triangleCharacteristicProduct G.base.not_isConcurrent_innerPts
      ![G.dualRayPoint 0, G.dualRayPoint 1, G.dualRayPoint 2]
      ![G.dualRayPoint 3, G.dualRayPoint 4, G.dualRayPoint 5]
      ![G.dualRayPoint 6, G.dualRayPoint 7, G.dualRayPoint 8] = -1 := by
  have h11 : Module.finrank ℝ (bivariateSplineSpace G.triangles 3 2) = 11 :=
    G.finrank_S32_eq_eleven_iff_exists_cubic.mpr hF
  rw [G.triangleCharacteristicProduct_dualRayPoints]
  have hinv := G.finrank_S_eq_choose_add_one_iff_inv
  norm_num only [Nat.choose] at hinv
  simpa using hinv.mp h11

end GeneralizedMorganScottConfig

end GeneralizedMS2Duality

/-! ### 4. General Real Appendix 5.2 Spline-Duality Proof of Theorem 4.1 -/

section GeneralAppendix52

private noncomputable def stdPt (x y : ℝ) : Pt := WithLp.toLp 2 ![x, y]

private noncomputable def uStd : Pt →ᵃ[ℝ] ℝ where
  toFun x := x 0
  linear :=
    { toFun := fun x ↦ x 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_vadd' _ _ := rfl

private noncomputable def vStd : Pt →ᵃ[ℝ] ℝ where
  toFun x := x 1
  linear :=
    { toFun := fun x ↦ x 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_vadd' _ _ := rfl

private noncomputable def wStd : Pt →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ Pt (1 : ℝ) - uStd - vStd

private lemma uStd_apply (x : Pt) : uStd x = x 0 := rfl
private lemma uStd_linear_apply (x : Pt) : uStd.linear x = x 0 := rfl
private lemma vStd_apply (x : Pt) : vStd x = x 1 := rfl
private lemma vStd_linear_apply (x : Pt) : vStd.linear x = x 1 := rfl
private lemma wStd_apply (x : Pt) : wStd x = 1 - x 0 - x 1 := rfl
private lemma wStd_linear_apply (x : Pt) : wStd.linear x = -x 0 - x 1 := by
  simp [wStd, uStd_linear_apply, vStd_linear_apply]

private lemma affineLineVec_uStd : affineLineVec uStd = ![1, 0, 0] := by
  ext i; fin_cases i <;>
    simp [affineLineVec_def, uStd_apply, uStd_linear_apply]

private lemma affineLineVec_vStd : affineLineVec vStd = ![0, 1, 0] := by
  ext i; fin_cases i <;>
    simp [affineLineVec_def, vStd_apply, vStd_linear_apply]

private lemma affineLineVec_wStd : affineLineVec wStd = ![-1, -1, 1] := by
  ext i; fin_cases i <;>
    simp [affineLineVec_def, wStd_apply, wStd_linear_apply]

private lemma ker_veronese_eq_of_basis_change {u₀ v₀ w₀ u₁ v₁ w₁ : Fin 3 → ℝ}
    (hdet0 : (Matrix.of ![u₀, v₀, w₀]).det ≠ 0)
    (hdet1 : (Matrix.of ![u₁, v₁, w₁]).det ≠ 0)
    (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 3 → ℝ) :
    let mk9 (u v w : Fin 3 → ℝ) : Fin 9 → (Fin 3 → ℝ) :=
      ![a₁ 0 • u + b₁ 0 • v, a₁ 1 • u + b₁ 1 • v, a₁ 2 • u + b₁ 2 • v,
        a₂ 0 • v + b₂ 0 • w, a₂ 1 • v + b₂ 1 • w, a₂ 2 • v + b₂ 2 • w,
        a₃ 0 • w + b₃ 0 • u, a₃ 1 • w + b₃ 1 • u, a₃ 2 • w + b₃ 2 • u]
    LinearMap.ker (veroneseCubicMatrix (mk9 u₀ v₀ w₀)).mulVecLin =
      LinearMap.ker (veroneseCubicMatrix (mk9 u₁ v₁ w₁)).mulVecLin := by
  intro mk9
  let L : (Fin 3 → ℝ) → MvPolynomial (Fin 3) ℝ := fun x ↦
    MvPolynomial.C (x 0) * MvPolynomial.X 0 + MvPolynomial.C (x 1) * MvPolynomial.X 1 +
      MvPolynomial.C (x 2) * MvPolynomial.X 2
  have hL_add (x y : Fin 3 → ℝ) : L (x + y) = L x + L y := by
    simp only [L, Pi.add_apply, map_add]; ring
  have hL_smul (r : ℝ) (x : Fin 3 → ℝ) : L (r • x) = MvPolynomial.C r * L x := by
    simp only [L, Pi.smul_apply, smul_eq_mul, map_mul]; ring
  have hker_iff (u v w : Fin 3 → ℝ) (hdet : (Matrix.of ![u, v, w]).det ≠ 0) (Λ : Fin 9 → ℝ) :
      Λ ∈ LinearMap.ker (veroneseCubicMatrix (mk9 u v w)).mulVecLin ↔
        (∑ i : Fin 9, MvPolynomial.C (Λ i) *
          (L (mk9 ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] i)) ^ 3) = 0 := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, veroneseCubicMatrix_mulVec_eq_zero_iff_tri]
    let φ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.aeval ![L u, L v, L w]
    have hφ_L (α β γ : ℝ) :
        φ (L ![α, β, γ]) = L (α • u + β • v + γ • w) := by
      simp only [φ, L, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hφ_mk9 (i : Fin 9) :
        φ (L (mk9 ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] i)) = L (mk9 u v w i) := by
      have h0 : φ (L ![1, 0, 0]) = L u := by simpa using hφ_L 1 0 0
      have h1 : φ (L ![0, 1, 0]) = L v := by simpa using hφ_L 0 1 0
      have h2 : φ (L ![0, 0, 1]) = L w := by simpa using hφ_L 0 0 1
      have hlin (α β : ℝ) (e₁ e₂ x₁ x₂ : Fin 3 → ℝ)
          (he₁ : φ (L e₁) = L x₁) (he₂ : φ (L e₂) = L x₂) :
          φ (L (α • e₁ + β • e₂)) = L (α • x₁ + β • x₂) := by
        simp only [hL_add, hL_smul, map_add, map_mul, ← algebraMap_eq, AlgHom.commutes, he₁, he₂]
      fin_cases i
      · exact hlin _ _ _ _ _ _ h0 h1
      · exact hlin _ _ _ _ _ _ h0 h1
      · exact hlin _ _ _ _ _ _ h0 h1
      · exact hlin _ _ _ _ _ _ h1 h2
      · exact hlin _ _ _ _ _ _ h1 h2
      · exact hlin _ _ _ _ _ _ h1 h2
      · exact hlin _ _ _ _ _ _ h2 h0
      · exact hlin _ _ _ _ _ _ h2 h0
      · exact hlin _ _ _ _ _ _ h2 h0
    have hφ_sum :
        φ (∑ i : Fin 9, MvPolynomial.C (Λ i) * (L (mk9 ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] i)) ^ 3) =
          ∑ i : Fin 9, MvPolynomial.C (Λ i) * (L (mk9 u v w i)) ^ 3 := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, aeval_C, algebraMap_eq, hφ_mk9 i]
    have hφ_inj : Function.Injective φ := by
      let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![u, v, w]
      have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hdet)
      obtain ⟨N, hMN⟩ := isUnit_iff_exists_inv.mp hM_unit
      intro P Q hPQ
      apply MvPolynomial.funext
      intro y
      have hev (R : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
          MvPolynomial.eval x (φ R) = MvPolynomial.eval (M *ᵥ x) R := by
        induction R using MvPolynomial.induction_on with
        | C r => simp [φ]
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p j hp =>
          simp only [map_mul, hp, eval_X]
          congr 1
          fin_cases j <;> simp [φ, M, L, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h1 := congrArg (MvPolynomial.eval (N *ᵥ y)) hPQ
      rw [hev, hev, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec] at h1
      exact h1
    rw [← hφ_sum]
    exact ⟨fun h ↦ hφ_inj (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩
  ext Λ
  rw [hker_iff u₀ v₀ w₀ hdet0 Λ, hker_iff u₁ v₁ w₁ hdet1 Λ]

/-- **General real spline-duality proof of the cubic characteristic invariant**: for any three
non-concurrent real projective lines `a, b, c` and nine points (three pairwise distinct on each
line, off the triangle vertices) lying on a nonzero homogeneous cubic `F` differing from
`linePoly a * linePoly b * linePoly c`, their triangle characteristic product equals `-1`.

The proof proceeds via cubic Veronese duality and conformality: the existence of `F` drops the rank
of the $10 \times 9$ Veronese matrix `veroneseCubicMatrix` to at most `8`, producing a nonzero
vector in its right kernel, hence via `msConformalityToGlobalSyzygyEquiv` a nonzero element of the
dual degree-3 conformality space `msConformalitySpace 2`, which by
`finrank_msConformalitySpace_eq_zero_iff` forces the characteristic product to equal
`(-1) ^ 3 = -1`. -/
theorem cubic_characteristicNumber_eq_neg_one_via_splineDuality
    {a b c : ℙ ℝ (Fin 3 → ℝ)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ ℝ (Fin 3 → ℝ))))
    {p_a p_b p_c : Fin 3 → ℙ ℝ (Fin 3 → ℝ)}
    (hpa : ∀ i, p_a i ∈ dualLine a) (hpb : ∀ i, p_b i ∈ dualLine b)
    (hpc : ∀ i, p_c i ∈ dualLine c)
    (hpa_pair : Pairwise (fun i j ↦ p_a i ≠ p_a j))
    (hpb_pair : Pairwise (fun i j ↦ p_b i ≠ p_b j))
    (hpc_pair : Pairwise (fun i j ↦ p_c i ≠ p_c j))
    (hpa_u : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hpa_v : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_v : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hpb_w : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_w : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hpc_u : ∀ i, p_c i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hF : ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.IsHomogeneous 3 ∧
      (∀ c₀ : ℝ, F ≠ MvPolynomial.C c₀ * (linePoly a * linePoly b * linePoly c)) ∧
      (∀ i, p_a i ∈ curveZeroLocus F) ∧ (∀ j, p_b j ∈ curveZeroLocus F) ∧
      (∀ r, p_c r ∈ curveZeroLocus F)) :
    triangleCharacteristicProduct hnc p_a p_b p_c = -1 := by
  let hne := pairwise_ne_of_not_isConcurrent hnc
  let u := meetPoint hne.2.2
  let v := meetPoint hne.1
  let w := meetPoint hne.2.1
  have hvne := triangle_vertices_pairwise_ne hnc
  have htri := triangle_joinLines_and_not_isCollinear hnc
  have hdet0 : (Matrix.of ![u.rep, v.rep, w.rep]).det ≠ 0 := by
    have hncol : ¬ Projectivization.IsCollinear ({u, v, w} : Set (ℙ ℝ (Fin 3 → ℝ))) :=
      htri.2.2.2.1
    rw [isCollinear_triple_iff_det_eq_zero] at hncol
    exact hncol
  have hdet1 :
      (Matrix.of ![affineLineVec uStd, affineLineVec vStd, affineLineVec wStd]).det ≠ 0 := by
    rw [affineLineVec_uStd, affineLineVec_vStd, affineLineVec_wStd, Matrix.det_fin_three]
    norm_num
  have ha_eq : a = joinLine hvne.1 := htri.1
  have hb_eq : b = joinLine hvne.2.1 := htri.2.1
  have hc_eq : c = joinLine hvne.2.2 := htri.2.2.1
  have hmk_uv : Projectivization.mk ℝ u.rep u.rep_ne_zero ≠
      Projectivization.mk ℝ v.rep v.rep_ne_zero := by simpa [Projectivization.mk_rep] using hvne.1
  have hmk_vw : Projectivization.mk ℝ v.rep v.rep_ne_zero ≠
      Projectivization.mk ℝ w.rep w.rep_ne_zero := by
    simpa [Projectivization.mk_rep] using hvne.2.1
  have hmk_wu : Projectivization.mk ℝ w.rep w.rep_ne_zero ≠
      Projectivization.mk ℝ u.rep u.rep_ne_zero := by
    simpa [Projectivization.mk_rep] using hvne.2.2
  have ha_j : a = joinLine hmk_uv := by
    convert ha_eq using 1; simp [Projectivization.mk_rep]
  have hb_j : b = joinLine hmk_vw := by
    convert hb_eq using 1; simp [Projectivization.mk_rep]
  have hc_j : c = joinLine hmk_wu := by
    convert hc_eq using 1; simp [Projectivization.mk_rep]
  have ex_a : ∀ i : Fin 3, ∃ α β : ℝ, (p_a i).rep = α • u.rep + β • v.rep ∧ α ≠ 0 ∧ β ≠ 0 := by
    intro i
    obtain ⟨α, β, hrep⟩ :=
      exists_rep_eq_smul_add_smul u.rep_ne_zero v.rep_ne_zero hmk_uv (ha_j ▸ hpa i)
    have hα : α ≠ 0 := by
      intro h0; apply hpa_v i
      change p_a i = v
      rw [← (p_a i).mk_rep, ← v.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨β, by rw [← hrep, h0, zero_smul, zero_add]⟩
    have hβ : β ≠ 0 := by
      intro h0; apply hpa_u i
      change p_a i = u
      rw [← (p_a i).mk_rep, ← u.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨α, by rw [← hrep, h0, zero_smul, add_zero]⟩
    exact ⟨α, β, hrep.symm, hα, hβ⟩
  have ex_b : ∀ j : Fin 3, ∃ α β : ℝ, (p_b j).rep = α • v.rep + β • w.rep ∧ α ≠ 0 ∧ β ≠ 0 := by
    intro j
    obtain ⟨α, β, hrep⟩ :=
      exists_rep_eq_smul_add_smul v.rep_ne_zero w.rep_ne_zero hmk_vw (hb_j ▸ hpb j)
    have hα : α ≠ 0 := by
      intro h0; apply hpb_w j
      change p_b j = w
      rw [← (p_b j).mk_rep, ← w.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨β, by rw [← hrep, h0, zero_smul, zero_add]⟩
    have hβ : β ≠ 0 := by
      intro h0; apply hpb_v j
      change p_b j = v
      rw [← (p_b j).mk_rep, ← v.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨α, by rw [← hrep, h0, zero_smul, add_zero]⟩
    exact ⟨α, β, hrep.symm, hα, hβ⟩
  have ex_c : ∀ r : Fin 3, ∃ α β : ℝ, (p_c r).rep = α • w.rep + β • u.rep ∧ α ≠ 0 ∧ β ≠ 0 := by
    intro r
    obtain ⟨α, β, hrep⟩ :=
      exists_rep_eq_smul_add_smul w.rep_ne_zero u.rep_ne_zero hmk_wu (hc_j ▸ hpc r)
    have hα : α ≠ 0 := by
      intro h0; apply hpc_u r
      change p_c r = u
      rw [← (p_c r).mk_rep, ← u.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨β, by rw [← hrep, h0, zero_smul, zero_add]⟩
    have hβ : β ≠ 0 := by
      intro h0; apply hpc_w r
      change p_c r = w
      rw [← (p_c r).mk_rep, ← w.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨α, by rw [← hrep, h0, zero_smul, add_zero]⟩
    exact ⟨α, β, hrep.symm, hα, hβ⟩
  choose a₁ b₁ hr₁ ha₁ hb₁ using ex_a
  choose a₂ b₂ hr₂ ha₂ hb₂ using ex_b
  choose a₃ b₃ hr₃ ha₃ hb₃ using ex_c
  have hd₁ : Pairwise fun i j ↦ b₁ i / a₁ i ≠ b₁ j / a₁ j := fun i j hij heq ↦ by
    apply hpa_pair hij
    rw [← (p_a i).mk_rep, ← (p_a j).mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨a₁ i / a₁ j, ?_⟩
    rw [hr₁ i, hr₁ j, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ (ha₁ j)]
    have hbe : a₁ i / a₁ j * b₁ j = b₁ i := by
      have := congrArg (· * a₁ i) heq
      field_simp [ha₁ i, ha₁ j] at this ⊢; linarith
    rw [hbe]
  have hd₂ : Pairwise fun i j ↦ b₂ i / a₂ i ≠ b₂ j / a₂ j := fun i j hij heq ↦ by
    apply hpb_pair hij
    rw [← (p_b i).mk_rep, ← (p_b j).mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨a₂ i / a₂ j, ?_⟩
    rw [hr₂ i, hr₂ j, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ (ha₂ j)]
    have hbe : a₂ i / a₂ j * b₂ j = b₂ i := by
      have := congrArg (· * a₂ i) heq
      field_simp [ha₂ i, ha₂ j] at this ⊢; linarith
    rw [hbe]
  have hd₃ : Pairwise fun i j ↦ b₃ i / a₃ i ≠ b₃ j / a₃ j := fun i j hij heq ↦ by
    apply hpc_pair hij
    rw [← (p_c i).mk_rep, ← (p_c j).mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨a₃ i / a₃ j, ?_⟩
    rw [hr₃ i, hr₃ j, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ (ha₃ j)]
    have hbe : a₃ i / a₃ j * b₃ j = b₃ i := by
      have := congrArg (· * a₃ i) heq
      field_simp [ha₃ i, ha₃ j] at this ⊢; linarith
    rw [hbe]
  let v_raw : Fin 9 → (Fin 3 → ℝ) :=
    ![a₁ 0 • u.rep + b₁ 0 • v.rep, a₁ 1 • u.rep + b₁ 1 • v.rep, a₁ 2 • u.rep + b₁ 2 • v.rep,
      a₂ 0 • v.rep + b₂ 0 • w.rep, a₂ 1 • v.rep + b₂ 1 • w.rep, a₂ 2 • v.rep + b₂ 2 • w.rep,
      a₃ 0 • w.rep + b₃ 0 • u.rep, a₃ 1 • w.rep + b₃ 1 • u.rep, a₃ 2 • w.rep + b₃ 2 • u.rep]
  have hv_raw_ne : ∀ i : Fin 9, v_raw i ≠ 0 := by
    intro i; fin_cases i
    · change a₁ 0 • u.rep + b₁ 0 • v.rep ≠ 0; rw [← hr₁ 0]; exact (p_a 0).rep_ne_zero
    · change a₁ 1 • u.rep + b₁ 1 • v.rep ≠ 0; rw [← hr₁ 1]; exact (p_a 1).rep_ne_zero
    · change a₁ 2 • u.rep + b₁ 2 • v.rep ≠ 0; rw [← hr₁ 2]; exact (p_a 2).rep_ne_zero
    · change a₂ 0 • v.rep + b₂ 0 • w.rep ≠ 0; rw [← hr₂ 0]; exact (p_b 0).rep_ne_zero
    · change a₂ 1 • v.rep + b₂ 1 • w.rep ≠ 0; rw [← hr₂ 1]; exact (p_b 1).rep_ne_zero
    · change a₂ 2 • v.rep + b₂ 2 • w.rep ≠ 0; rw [← hr₂ 2]; exact (p_b 2).rep_ne_zero
    · change a₃ 0 • w.rep + b₃ 0 • u.rep ≠ 0; rw [← hr₃ 0]; exact (p_c 0).rep_ne_zero
    · change a₃ 1 • w.rep + b₃ 1 • u.rep ≠ 0; rw [← hr₃ 1]; exact (p_c 1).rep_ne_zero
    · change a₃ 2 • w.rep + b₃ 2 • u.rep ≠ 0; rw [← hr₃ 2]; exact (p_c 2).rep_ne_zero
  have hmk_raw : ∀ i : Fin 9, Projectivization.mk ℝ (v_raw i) (hv_raw_ne i) =
      ![p_a 0, p_a 1, p_a 2, p_b 0, p_b 1, p_b 2, p_c 0, p_c 1, p_c 2] i := by
    intro i; fin_cases i <;>
      simp [v_raw, ← hr₁, ← hr₂, ← hr₃, Projectivization.mk_rep]
  let C₃ : MvPolynomial (Fin 3) ℝ := linePoly a * linePoly b * linePoly c
  have hC₃0 : C₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (linePoly_ne_zero a) (linePoly_ne_zero b)) (linePoly_ne_zero c)
  have hC₃h : C₃.IsHomogeneous 3 := by
    simpa [C₃] using ((isHomogeneous_linePoly a).mul (isHomogeneous_linePoly b)).mul
      (isHomogeneous_linePoly c)
  have hC₃v : ∀ i : Fin 9, Projectivization.mk ℝ (v_raw i) (hv_raw_ne i) ∈ curveZeroLocus C₃ := by
    intro i; rw [hmk_raw i]
    have hab : (linePoly a * linePoly b).IsHomogeneous 2 := by
      simpa using (isHomogeneous_linePoly a).mul (isHomogeneous_linePoly b)
    rw [curveZeroLocus_mul hab (isHomogeneous_linePoly c),
      curveZeroLocus_mul (isHomogeneous_linePoly a) (isHomogeneous_linePoly b),
      curveZeroLocus_linePoly, curveZeroLocus_linePoly, curveZeroLocus_linePoly]
    fin_cases i
    · exact Or.inl (Or.inl (hpa 0))
    · exact Or.inl (Or.inl (hpa 1))
    · exact Or.inl (Or.inl (hpa 2))
    · exact Or.inl (Or.inr (hpb 0))
    · exact Or.inl (Or.inr (hpb 1))
    · exact Or.inl (Or.inr (hpb 2))
    · exact Or.inr (hpc 0)
    · exact Or.inr (hpc 1)
    · exact Or.inr (hpc 2)
  obtain ⟨F, _, hFh, hFdiff, hFa, hFb, hFc⟩ := hF
  have hFv : ∀ i : Fin 9, Projectivization.mk ℝ (v_raw i) (hv_raw_ne i) ∈ curveZeroLocus F := by
    intro i; rw [hmk_raw i]
    fin_cases i
    · exact hFa 0
    · exact hFa 1
    · exact hFa 2
    · exact hFb 0
    · exact hFb 1
    · exact hFb 2
    · exact hFc 0
    · exact hFc 1
    · exact hFc 2
  have hrk_le : (veroneseCubicMatrix v_raw).rank ≤ 8 :=
    rank_veronese_le_eight_of_exists_cubic hv_raw_ne hC₃0 hC₃h hC₃v hFh hFdiff hFv
  have hker_pos :
      1 ≤ Module.finrank ℝ (LinearMap.ker (veroneseCubicMatrix v_raw).mulVecLin) := by
    have hsum := rank_veronese_add_finrank_ker v_raw; omega
  let l₁ : Fin 3 → (Pt →ᵃ[ℝ] ℝ) := fun i ↦ a₁ i • uStd + b₁ i • vStd
  let l₂ : Fin 3 → (Pt →ᵃ[ℝ] ℝ) := fun j ↦ a₂ j • vStd + b₂ j • wStd
  let l₃ : Fin 3 → (Pt →ᵃ[ℝ] ℝ) := fun r ↦ a₃ r • wStd + b₃ r • uStd
  let v_std : Fin 9 → (Fin 3 → ℝ) :=
    ![affineLineVec (l₁ 0), affineLineVec (l₁ 1), affineLineVec (l₁ 2),
      affineLineVec (l₂ 0), affineLineVec (l₂ 1), affineLineVec (l₂ 2),
      affineLineVec (l₃ 0), affineLineVec (l₃ 1), affineLineVec (l₃ 2)]
  have hker_eq :
      LinearMap.ker (veroneseCubicMatrix v_raw).mulVecLin =
        LinearMap.ker (veroneseCubicMatrix v_std).mulVecLin := by
    have hv_std_eq : v_std =
        ![a₁ 0 • affineLineVec uStd + b₁ 0 • affineLineVec vStd,
          a₁ 1 • affineLineVec uStd + b₁ 1 • affineLineVec vStd,
          a₁ 2 • affineLineVec uStd + b₁ 2 • affineLineVec vStd,
          a₂ 0 • affineLineVec vStd + b₂ 0 • affineLineVec wStd,
          a₂ 1 • affineLineVec vStd + b₂ 1 • affineLineVec wStd,
          a₂ 2 • affineLineVec vStd + b₂ 2 • affineLineVec wStd,
          a₃ 0 • affineLineVec wStd + b₃ 0 • affineLineVec uStd,
          a₃ 1 • affineLineVec wStd + b₃ 1 • affineLineVec uStd,
          a₃ 2 • affineLineVec wStd + b₃ 2 • affineLineVec uStd] := by
      ext i j; fin_cases i <;> simp [v_std, l₁, l₂, l₃]
    rw [hv_std_eq]
    exact ker_veronese_eq_of_basis_change hdet0 hdet1 a₁ b₁ a₂ b₂ a₃ b₃
  have e_syz :
      msGlobalSyzygySpace 2 l₁ l₂ l₃ ≃ₗ[ℝ]
        LinearMap.ker (veroneseCubicMatrix v_std).mulVecLin :=
    { toFun := fun Λ ↦ ⟨GeneralizedMorganScottConfig.pack9 Λ.1,
        (GeneralizedMorganScottConfig.pack9_mem_ker_veronese_iff l₁ l₂ l₃ Λ.1).mpr Λ.2⟩
      invFun := fun w ↦ ⟨GeneralizedMorganScottConfig.unpack9 w.1, by
        have hmem : GeneralizedMorganScottConfig.pack9 (GeneralizedMorganScottConfig.unpack9 w.1) ∈
            LinearMap.ker (veroneseCubicMatrix v_std).mulVecLin := by
          rw [GeneralizedMorganScottConfig.pack9_unpack9]; exact w.2
        exact (GeneralizedMorganScottConfig.pack9_mem_ker_veronese_iff l₁ l₂ l₃ _).mp hmem⟩
      left_inv := fun Λ ↦ Subtype.ext (GeneralizedMorganScottConfig.unpack9_pack9 Λ.1)
      right_inv := fun w ↦ Subtype.ext (GeneralizedMorganScottConfig.pack9_unpack9 w.1)
      map_add' := fun x y ↦ Subtype.ext (GeneralizedMorganScottConfig.pack9_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (GeneralizedMorganScottConfig.pack9_smul r x.1) }
  have huc : uStd (stdPt 0 0) = 0 := by simp [uStd_apply, stdPt]
  have hvc : vStd (stdPt 0 0) = 0 := by simp [vStd_apply, stdPt]
  have hwc : wStd (stdPt 0 0) ≠ 0 := by simp [wStd_apply, stdPt]
  have hva : vStd (stdPt 1 0) = 0 := by simp [vStd_apply, stdPt]
  have hwa : wStd (stdPt 1 0) = 0 := by simp [wStd_apply, stdPt]
  have hua : uStd (stdPt 1 0) ≠ 0 := by simp [uStd_apply, stdPt]
  have hwb : wStd (stdPt 0 1) = 0 := by simp [wStd_apply, stdPt]
  have hub : uStd (stdPt 0 1) = 0 := by simp [uStd_apply, stdPt]
  have hvb : vStd (stdPt 0 1) ≠ 0 := by simp [vStd_apply, stdPt]
  have e_conf := msConformalityToGlobalSyzygyEquiv 2 huc hvc hwc hva hwa hua hwb hub hvb
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (l₁ := l₁) (l₂ := l₂) (l₃ := l₃)
  have hconf_pos : 1 ≤ Module.finrank ℝ (msConformalitySpace 2 uStd vStd wStd l₁ l₂ l₃) := by
    rw [e_conf.finrank_eq, e_syz.finrank_eq, ← hker_eq]
    exact hker_pos
  have h0 := finrank_msConformalitySpace_eq_zero_iff 2 huc hvc hwc hva hwa hua hwb hub hvb
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) ha₁ hb₁ hd₁ ha₂ hb₂ hd₂ ha₃ hb₃ hd₃
    (l₁ := l₁) (l₂ := l₂) (l₃ := l₃)
  have h1 := finrank_msConformalitySpace_eq_one_iff_inv 2 huc hvc hwc hva hwa hua hwb hub hvb
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) ha₁ hb₁ hd₁ ha₂ hb₂ hd₂ ha₃ hb₃ hd₃
    (l₁ := l₁) (l₂ := l₂) (l₃ := l₃)
  have hprod_eq :
      ((∏ i, a₁ i) / (∏ i, b₁ i)) * ((∏ j, a₂ j) / (∏ j, b₂ j)) *
        ((∏ r, a₃ r) / (∏ r, b₃ r)) = (-1 : ℝ) ^ (2 + 1) := by
    by_contra hne_prod
    have hzero := h0.mpr hne_prod
    rw [hzero] at hconf_pos
    exact Nat.not_succ_le_zero 0 hconf_pos
  have hinv_eq :
      ((∏ i, b₁ i) / (∏ i, a₁ i)) * ((∏ j, b₂ j) / (∏ j, a₂ j)) *
        ((∏ r, b₃ r) / (∏ r, a₃ r)) = -1 := by
    have hconf1 : Module.finrank ℝ (msConformalitySpace 2 uStd vStd wStd l₁ l₂ l₃) = 1 :=
      (finrank_msConformalitySpace_eq_one_iff 2 huc hvc hwc hva hwa hua hwb hub hvb
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) ha₁ hb₁ hd₁ ha₂ hb₂ hd₂ ha₃ hb₃ hd₃
        (l₁ := l₁) (l₂ := l₂) (l₃ := l₃)).mpr hprod_eq
    have hinv' := h1.mp hconf1
    rw [hinv']
    norm_num
  have hr_a : ∀ i : Fin 3, coordRatio u.rep v.rep (p_a i) = b₁ i / a₁ i := fun i ↦ by
    rw [← (p_a i).mk_rep]
    have hne' : a₁ i • u.rep + b₁ i • v.rep ≠ 0 := hr₁ i ▸ (p_a i).rep_ne_zero
    have heq : Projectivization.mk ℝ (p_a i).rep (p_a i).rep_ne_zero =
        Projectivization.mk ℝ (a₁ i • u.rep + b₁ i • v.rep) hne' := by
      simp [hr₁ i]
    rw [heq]; exact coordRatio_mk u.rep_ne_zero v.rep_ne_zero hmk_uv (a₁ i) (b₁ i) hne'
  have hr_b : ∀ j : Fin 3, coordRatio v.rep w.rep (p_b j) = b₂ j / a₂ j := fun j ↦ by
    rw [← (p_b j).mk_rep]
    have hne' : a₂ j • v.rep + b₂ j • w.rep ≠ 0 := hr₂ j ▸ (p_b j).rep_ne_zero
    have heq : Projectivization.mk ℝ (p_b j).rep (p_b j).rep_ne_zero =
        Projectivization.mk ℝ (a₂ j • v.rep + b₂ j • w.rep) hne' := by
      simp [hr₂ j]
    rw [heq]; exact coordRatio_mk v.rep_ne_zero w.rep_ne_zero hmk_vw (a₂ j) (b₂ j) hne'
  have hr_c : ∀ r : Fin 3, coordRatio w.rep u.rep (p_c r) = b₃ r / a₃ r := fun r ↦ by
    rw [← (p_c r).mk_rep]
    have hne' : a₃ r • w.rep + b₃ r • u.rep ≠ 0 := hr₃ r ▸ (p_c r).rep_ne_zero
    have heq : Projectivization.mk ℝ (p_c r).rep (p_c r).rep_ne_zero =
        Projectivization.mk ℝ (a₃ r • w.rep + b₃ r • u.rep) hne' := by
      simp [hr₃ r]
    rw [heq]; exact coordRatio_mk w.rep_ne_zero u.rep_ne_zero hmk_wu (a₃ r) (b₃ r) hne'
  rw [triangleCharacteristicProduct_def]
  simp only [characteristicRatio_def, u, v, w] at hr_a hr_b hr_c ⊢
  simp only [hr_a, hr_b, hr_c, Finset.prod_div_distrib]
  exact hinv_eq

end GeneralAppendix52

/-! ### 5. Concrete Generalized Morgan-Scott $\Delta_{MS}^2$ Witnesses -/

section GeneralizedWitnesses

/-- The $10 \times 9$ cubic Veronese matrix of `symmetricMS2` has rank `8`. -/
theorem symmetricMS2_rank_veronese_eq_eight :
    (veroneseCubicMatrix symmetricMS2.dualRayVec).rank = 8 :=
  symmetricMS2.finrank_S32_eq_eleven_iff_rank_veronese_eq_eight.mp finrank_symmetricMS2_S32

/-- The nine dual ray points of `symmetricMS2` lie on a nonzero cubic in $\bar{\mathbb{P}}_3$
differing from `symmetricMS2.innerTriangleCubic`. -/
theorem symmetricMS2_exists_pBar3_cubic :
    ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ InCubicSubspacePBar3 F ∧
      (∀ c : ℝ, F ≠ MvPolynomial.C c * symmetricMS2.innerTriangleCubic) ∧
      ∀ i : Fin 9, symmetricMS2.dualRayPoint i ∈ curveZeroLocus F :=
  symmetricMS2.finrank_S32_eq_eleven_iff_exists_pBar3_cubic.mp finrank_symmetricMS2_S32

/-- The $10 \times 9$ cubic Veronese matrix of `nonsingularMS2` has full column rank `9`. -/
theorem nonsingularMS2_rank_veronese_eq_nine :
    (veroneseCubicMatrix nonsingularMS2.dualRayVec).rank = 9 :=
  nonsingularMS2.finrank_S32_eq_ten_iff_rank_veronese_eq_nine.mp finrank_nonsingularMS2_S32

/-- The nine dual ray points of `nonsingularMS2` do not lie on any nonzero homogeneous cubic
differing from `nonsingularMS2.innerTriangleCubic`. -/
theorem nonsingularMS2_not_exists_cubic :
    ¬ ∃ F : MvPolynomial (Fin 3) ℝ, F ≠ 0 ∧ F.IsHomogeneous 3 ∧
      (∀ c : ℝ, F ≠ MvPolynomial.C c * nonsingularMS2.innerTriangleCubic) ∧
      ∀ i : Fin 9, nonsingularMS2.dualRayPoint i ∈ curveZeroLocus F := by
  rw [← nonsingularMS2.finrank_S32_eq_eleven_iff_exists_cubic, finrank_nonsingularMS2_S32]
  norm_num

end GeneralizedWitnesses

end Papers.arxiv_1201_1344

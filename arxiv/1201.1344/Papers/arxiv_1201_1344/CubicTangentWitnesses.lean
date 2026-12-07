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

public import Papers.arxiv_1201_1344.CubicTangentTheorems

import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Concrete Smooth Real Cubic Witnesses

This module proves concrete smooth real cubic witness theorems exercising the predicates
`IsCubicFlex`, `IsTangentResidual`, and `AreCurvesTangentAt` as well as Theorems 4.6, 4.7, and 4.8
of Zhongxuan Luo, *"An Invariant of Algebraic Curves from the Pascal Theorem"*, `arXiv:1201.1344v1`.

## Main declarations

- `Papers.arxiv_1201_1344.real_cubic_three_flexes_witness`: smooth Fermat cubic
  `X₀^3 + X₁^3 + X₂^3` with three collinear flexes `[1 : -1 : 0]`, `[0 : 1 : -1]`,
  `[-1 : 0 : 1]` and non-concurrent flex tangents (Theorem 4.7).
- `Papers.arxiv_1201_1344.real_cubic_tangent_residuals_witness`: smooth cubic
  `X₀^3 + X₂^3 - X₁^2 * X₂` with three collinear points `[2 : ±3 : 1]`, `[0 : 1 : 0]` and
  collinear tangent residuals `[0 : ∓1 : 1]`, `[0 : 1 : 0]` (Theorem 4.6).
- `Papers.arxiv_1201_1344.real_cubic_tangent_conic_witness`: smooth cubic
  `2(X₀ + X₁ + X₂)(X₁ X₂ + X₂ X₀ + X₀ X₁) - X₀ X₁ X₂` tangent to the smooth conic
  `X₁ X₂ + X₂ X₀ + X₀ X₁` at the three coordinate points with collinear residuals `[0 : 1 : -1]`,
  `[-1 : 0 : 1]`, `[1 : -1 : 0]` (Theorem 4.8).

## Source correspondence

Citing `Invariant_Luo_Final.tex` (lines 685–726):
- Theorem 4.6 (lines 685–705): `real_cubic_tangent_residuals_witness`.
- Theorem 4.7 (lines 706–718): `real_cubic_three_flexes_witness`.
- Theorem 4.8 (lines 722–726): `real_cubic_tangent_conic_witness`.

## Formalization notes

None.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_1201_1344

section SmoothCubicWitnesses

private lemma isTangentResidual_of_basis {F : MvPolynomial (Fin 3) ℝ}
    {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv)
    (hp : IsNonsingularPoint F (Projectivization.mk ℝ u hu))
    (ht : tangentLine F _ hp = joinLine huv) {c a b : ℝ} (hc : c ≠ 0)
    (hne : a • u + b • v ≠ 0)
    (hres : restrictToLine u v F = MvPolynomial.C c * (MvPolynomial.X 1 ^ 2 *
      (MvPolynomial.C b * MvPolynomial.X 0 - MvPolynomial.C a * MvPolynomial.X 1))) :
    IsTangentResidual F (Projectivization.mk ℝ u hu)
      (Projectivization.mk ℝ (a • u + b • v) hne) := by
  refine ⟨hp, isLineIntersections_iff_exists_basis.mpr ⟨fun i ↦ ?_, u, v, hu, hv, huv, ht, c,
    ![1, 1, a], ![0, 0, b], fun i ↦ by fin_cases i <;> [simpa using hu; simpa using hu; exact hne],
    hc, fun i ↦ by fin_cases i <;> simp, ?_⟩⟩
  · rw [ht]; fin_cases i
    · exact left_mem_dualLine_joinLine huv
    · exact left_mem_dualLine_joinLine huv
    · exact (Projectivization.Subspace.mem_submodule_iff _ hne).mp (by
        rw [submodule_dualLine_joinLine_mk hu hv huv]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  · rw [hres, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_zero, zero_mul, map_one, one_mul, zero_sub]
    ring

private lemma not_isConcurrent_mk3 {u v w : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hdet : (Matrix.of ![u, v, w]).det ≠ 0) :
    ¬ IsConcurrent ({Projectivization.mk ℝ u hu, Projectivization.mk ℝ v hv,
      Projectivization.mk ℝ w hw} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  rw [← isCollinear_triple_iff_isConcurrent_triple, isCollinear_triple_mk_iff hu hv hw]
  exact hdet

private lemma pi_single_one_ne_zero' (i : Fin 3) : (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h i)

private lemma tangentLine_coordPoint' {G : MvPolynomial (Fin 3) ℝ} {n : ℕ}
    (hG : G.IsHomogeneous n) (hn : 1 ≤ n) (i : Fin 3)
    (hpi : IsNonsingularPoint G (coordPoint i)) :
    tangentLine G (coordPoint i) hpi =
      Projectivization.mk ℝ (gradPoly G (Pi.single i 1))
        ((isNonsingularPoint_mk_iff hG hn (pi_single_one_ne_zero' i)).mp
          (coordPoint_def (K := ℝ) i ▸ hpi)).2 := by
  have hpi' :
      IsNonsingularPoint G (Projectivization.mk ℝ (Pi.single i 1) (pi_single_one_ne_zero' i)) :=
    coordPoint_def (K := ℝ) i ▸ hpi
  simpa only [coordPoint_def] using tangentLine_mk hG hn (pi_single_one_ne_zero' i) hpi'

private lemma coordPoint_ne' {i j : Fin 3} (hij : i ≠ j) :
    coordPoint (K := ℝ) i ≠ coordPoint j := fun h ↦ by
  rw [coordPoint_def, coordPoint_def, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have h0 := congrFun hc i; simp [Pi.single_eq_of_ne hij] at h0

/-- Concrete smooth real cubic witness for Theorem 4.7 (`IsCubicFlex`,
`real_three_flexes_collinear`, `existsUnique_third_flex_on_line_joining_two_flexes`) on the Fermat
cubic `X₀^3 + X₁^3 + X₂^3`. -/
theorem real_cubic_three_flexes_witness :
    ∃ (F : MvPolynomial (Fin 3) ℝ) (p₁ p₂ p₃ : ℙ ℝ (Fin 3 → ℝ)),
      F.IsHomogeneous 3 ∧ (∀ p, p ∈ curveZeroLocus F → IsNonsingularPoint F p) ∧
      p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧ IsCubicFlex F p₁ ∧ IsCubicFlex F p₂ ∧ IsCubicFlex F p₃ ∧
      (∀ (h₁ : IsNonsingularPoint F p₁) (h₂ : IsNonsingularPoint F p₂)
         (h₃ : IsNonsingularPoint F p₃),
         ¬ IsConcurrent ({tangentLine F p₁ h₁, tangentLine F p₂ h₂,
           tangentLine F p₃ h₃} : Set (ℙ ℝ (Fin 3 → ℝ)))) ∧
      Projectivization.IsCollinear ({p₁, p₂, p₃} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  let F : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3
  have hF : F.IsHomogeneous 3 :=
    ((MvPolynomial.isHomogeneous_X ℝ 0).pow 3).add ((MvPolynomial.isHomogeneous_X ℝ 1).pow 3)
      |>.add ((MvPolynomial.isHomogeneous_X ℝ 2).pow 3)
  have hsm : ∀ p, p ∈ curveZeroLocus F → IsNonsingularPoint F p := fun p hp ↦
    ⟨hp, fun hg ↦ p.rep_ne_zero <| funext fun i ↦ by
      have h0 : 3 * p.rep 0 ^ 2 = 0 := by
        simpa [gradPoly_apply, F, MvPolynomial.pderiv_X] using congrFun hg 0
      have h1 : 3 * p.rep 1 ^ 2 = 0 := by
        simpa [gradPoly_apply, F, MvPolynomial.pderiv_X] using congrFun hg 1
      have h2 : 3 * p.rep 2 ^ 2 = 0 := by
        simpa [gradPoly_apply, F, MvPolynomial.pderiv_X] using congrFun hg 2
      have hp0 : p.rep 0 = 0 := by nlinarith
      have hp1 : p.rep 1 = 0 := by nlinarith
      have hp2 : p.rep 2 = 0 := by nlinarith
      fin_cases i <;> [exact hp0; exact hp1; exact hp2]⟩
  have hn1 : (![1, -1, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have hn2 : (![0, 1, -1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 1; norm_num at this
  have hn3 : (![-1, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 2; norm_num at this
  have he0 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have he1 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 1; norm_num at this
  have he2 : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 2; norm_num at this
  have hp1 : IsNonsingularPoint F (Projectivization.mk ℝ ![1, -1, 0] hn1) :=
    hsm _ ((mem_curveZeroLocus_mk_iff hF hn1).mpr (by simp [F]; norm_num))
  have hp2 : IsNonsingularPoint F (Projectivization.mk ℝ ![0, 1, -1] hn2) :=
    hsm _ ((mem_curveZeroLocus_mk_iff hF hn2).mpr (by simp [F]; norm_num))
  have hp3 : IsNonsingularPoint F (Projectivization.mk ℝ ![-1, 0, 1] hn3) :=
    hsm _ ((mem_curveZeroLocus_mk_iff hF hn3).mpr (by simp [F]; norm_num))
  have hv1 : Projectivization.mk ℝ ![1, -1, 0] hn1 ≠ Projectivization.mk ℝ ![0, 0, 1] he2 :=
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               simpa using congrFun ht 0
  have hv2 : Projectivization.mk ℝ ![0, 1, -1] hn2 ≠ Projectivization.mk ℝ ![1, 0, 0] he0 :=
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               simpa using congrFun ht 1
  have hv3 : Projectivization.mk ℝ ![-1, 0, 1] hn3 ≠ Projectivization.mk ℝ ![0, 1, 0] he1 :=
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               simpa using congrFun ht 2
  have ht1 : tangentLine F _ hp1 = joinLine hv1 := eq_joinLine_of_mem hv1
    (mem_dualLine_tangentLine hF hp1) (by
      rw [tangentLine_mk hF (by decide), mk_mem_dualLine_mk_iff]
      simp [gradPoly_apply, F, MvPolynomial.pderiv_X, dotProduct, Fin.sum_univ_three])
  have ht2 : tangentLine F _ hp2 = joinLine hv2 := eq_joinLine_of_mem hv2
    (mem_dualLine_tangentLine hF hp2) (by
      rw [tangentLine_mk hF (by decide), mk_mem_dualLine_mk_iff]
      simp [gradPoly_apply, F, MvPolynomial.pderiv_X, dotProduct, Fin.sum_univ_three])
  have ht3 : tangentLine F _ hp3 = joinLine hv3 := eq_joinLine_of_mem hv3
    (mem_dualLine_tangentLine hF hp3) (by
      rw [tangentLine_mk hF (by decide), mk_mem_dualLine_mk_iff]
      simp [gradPoly_apply, F, MvPolynomial.pderiv_X, dotProduct, Fin.sum_univ_three])
  have hf1 : IsCubicFlex F (Projectivization.mk ℝ ![1, -1, 0] hn1) := by
    convert isTangentResidual_of_basis hn1 he2 hv1 hp1 ht1 (c := -1) (a := 1) (b := 0)
      (by norm_num) (by simp) (by rw [restrictToLine_def]; simp [F]; ring) using 1
    simp
  have hf2 : IsCubicFlex F (Projectivization.mk ℝ ![0, 1, -1] hn2) := by
    convert isTangentResidual_of_basis hn2 he0 hv2 hp2 ht2 (c := -1) (a := 1) (b := 0)
      (by norm_num) (by simp) (by rw [restrictToLine_def]; simp [F]; ring) using 1
    simp
  have hf3 : IsCubicFlex F (Projectivization.mk ℝ ![-1, 0, 1] hn3) := by
    convert isTangentResidual_of_basis hn3 he1 hv3 hp3 ht3 (c := -1) (a := 1) (b := 0)
      (by norm_num) (by simp) (by rw [restrictToLine_def]; simp [F]; ring) using 1
    simp
  have hnc :
      ∀ (h₁ : IsNonsingularPoint F (Projectivization.mk ℝ ![1, -1, 0] hn1))
        (h₂ : IsNonsingularPoint F (Projectivization.mk ℝ ![0, 1, -1] hn2))
        (h₃ : IsNonsingularPoint F (Projectivization.mk ℝ ![-1, 0, 1] hn3)),
        ¬ IsConcurrent ({tangentLine F _ h₁, tangentLine F _ h₂,
          tangentLine F _ h₃} : Set (ℙ ℝ (Fin 3 → ℝ))) := fun h₁ h₂ h₃ ↦ by
    rw [tangentLine_mk hF (by decide) hn1 h₁, tangentLine_mk hF (by decide) hn2 h₂,
      tangentLine_mk hF (by decide) hn3 h₃]
    exact not_isConcurrent_mk3 _ _ _ (by
      rw [Matrix.det_fin_three]; simp [gradPoly_apply, F, MvPolynomial.pderiv_X])
  exact ⟨F, _, _, _, hF, hsm,
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               simpa using congrFun ht 0,
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               simpa using congrFun ht 1,
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               have ht0 := congrFun ht 0; have ht2 := congrFun ht 2; simp at ht0 ht2; linarith,
    hf1, hf2, hf3, hnc, real_three_flexes_collinear hF hf1 hf2 hf3 (hnc hp1 hp2 hp3)⟩

/-- Concrete smooth real cubic witness for Theorem 4.6 (`IsTangentResidual`,
`cubic_tangent_residuals_collinear`) on `X₀^3 + X₂^3 - X₁^2 * X₂`. -/
theorem real_cubic_tangent_residuals_witness :
    ∃ (F : MvPolynomial (Fin 3) ℝ) (p₁ p₂ p₃ q₁ q₂ q₃ : ℙ ℝ (Fin 3 → ℝ)),
      F.IsHomogeneous 3 ∧ (∀ p, p ∈ curveZeroLocus F → IsNonsingularPoint F p) ∧
      Projectivization.IsCollinear ({p₁, p₂, p₃} : Set (ℙ ℝ (Fin 3 → ℝ))) ∧
      p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧ q₁ ≠ p₁ ∧ q₂ ≠ p₂ ∧
      IsTangentResidual F p₁ q₁ ∧ IsTangentResidual F p₂ q₂ ∧ IsTangentResidual F p₃ q₃ ∧
      Projectivization.IsCollinear ({q₁, q₂, q₃} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  let F : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 0 ^ 3 + MvPolynomial.X 2 ^ 3 - MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2
  have hF : F.IsHomogeneous 3 :=
    (((MvPolynomial.isHomogeneous_X ℝ 0).pow 3).add ((MvPolynomial.isHomogeneous_X ℝ 2).pow 3)).sub
      (((MvPolynomial.isHomogeneous_X ℝ 1).pow 2).mul (MvPolynomial.isHomogeneous_X ℝ 2))
  have hsm : ∀ p, p ∈ curveZeroLocus F → IsNonsingularPoint F p := fun p hp ↦
    ⟨hp, fun hg ↦ p.rep_ne_zero <| funext fun i ↦ by
      have h0 : 3 * p.rep 0 ^ 2 = 0 := by
        simpa [gradPoly_apply, F, MvPolynomial.pderiv_X] using congrFun hg 0
      have h1 : p.rep 2 = 0 ∨ p.rep 1 = 0 := by
        simpa [gradPoly_apply, F, MvPolynomial.pderiv_X] using congrFun hg 1
      have h2 : 3 * p.rep 2 ^ 2 - p.rep 1 ^ 2 = 0 := by
        simpa [gradPoly_apply, F, MvPolynomial.pderiv_X] using congrFun hg 2
      have hp0 : p.rep 0 = 0 := by nlinarith
      have hp12 : p.rep 1 = 0 ∧ p.rep 2 = 0 := by
        rcases h1 with h | h <;> [exact ⟨by nlinarith, h⟩; exact ⟨h, by nlinarith⟩]
      fin_cases i <;> [exact hp0; exact hp12.1; exact hp12.2]⟩
  have hu1 : (![2, 3, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 2; norm_num at this
  have hu2 : (![2, -3, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 2; norm_num at this
  have hu3 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 1; norm_num at this
  have hv1 : (![0, -1, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 2; norm_num at this
  have hv2 : (![0, 1, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 2; norm_num at this
  have hv3 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have hp1 : IsNonsingularPoint F (Projectivization.mk ℝ ![2, 3, 1] hu1) :=
    hsm _ ((mem_curveZeroLocus_mk_iff hF hu1).mpr (by simp [F]; norm_num))
  have hp2 : IsNonsingularPoint F (Projectivization.mk ℝ ![2, -3, 1] hu2) :=
    hsm _ ((mem_curveZeroLocus_mk_iff hF hu2).mpr (by simp [F]; norm_num))
  have hp3 : IsNonsingularPoint F (Projectivization.mk ℝ ![0, 1, 0] hu3) :=
    hsm _ ((mem_curveZeroLocus_mk_iff hF hu3).mpr (by simp [F]))
  have huv1 : Projectivization.mk ℝ ![2, 3, 1] hu1 ≠ Projectivization.mk ℝ ![0, -1, 1] hv1 :=
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               simpa using congrFun ht 0
  have huv2 : Projectivization.mk ℝ ![2, -3, 1] hu2 ≠ Projectivization.mk ℝ ![0, 1, 1] hv2 :=
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               simpa using congrFun ht 0
  have huv3 : Projectivization.mk ℝ ![0, 1, 0] hu3 ≠ Projectivization.mk ℝ ![1, 0, 0] hv3 :=
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               simpa using congrFun ht 1
  have ht1 : tangentLine F _ hp1 = joinLine huv1 := eq_joinLine_of_mem huv1
    (mem_dualLine_tangentLine hF hp1) (by
      rw [tangentLine_mk hF (by decide), mk_mem_dualLine_mk_iff]
      simp [gradPoly_apply, F, MvPolynomial.pderiv_X, dotProduct, Fin.sum_univ_three]; norm_num)
  have ht2 : tangentLine F _ hp2 = joinLine huv2 := eq_joinLine_of_mem huv2
    (mem_dualLine_tangentLine hF hp2) (by
      rw [tangentLine_mk hF (by decide), mk_mem_dualLine_mk_iff]
      simp [gradPoly_apply, F, MvPolynomial.pderiv_X, dotProduct, Fin.sum_univ_three]; norm_num)
  have ht3 : tangentLine F _ hp3 = joinLine huv3 := eq_joinLine_of_mem huv3
    (mem_dualLine_tangentLine hF hp3) (by
      rw [tangentLine_mk hF (by decide), mk_mem_dualLine_mk_iff]
      simp [gradPoly_apply, F, MvPolynomial.pderiv_X, dotProduct, Fin.sum_univ_three])
  have hres1 : IsTangentResidual F (Projectivization.mk ℝ ![2, 3, 1] hu1)
      (Projectivization.mk ℝ ![0, -1, 1] hv1) := by
    convert isTangentResidual_of_basis hu1 hv1 huv1 hp1 ht1 (c := 8) (a := 0) (b := 1)
      (by norm_num) (by simp) (by rw [restrictToLine_def]; simp [F, map_ofNat]; ring)
      using 1
    simp
  have hres2 : IsTangentResidual F (Projectivization.mk ℝ ![2, -3, 1] hu2)
      (Projectivization.mk ℝ ![0, 1, 1] hv2) := by
    convert isTangentResidual_of_basis hu2 hv2 huv2 hp2 ht2 (c := 8) (a := 0) (b := 1)
      (by norm_num) (by simp) (by rw [restrictToLine_def]; simp [F, map_ofNat]; ring)
      using 1
    simp
  have hres3 : IsTangentResidual F (Projectivization.mk ℝ ![0, 1, 0] hu3)
      (Projectivization.mk ℝ ![0, 1, 0] hu3) := by
    convert isTangentResidual_of_basis hu3 hv3 huv3 hp3 ht3 (c := -1) (a := 1) (b := 0)
      (by norm_num) (by simp) (by rw [restrictToLine_def]; simp [F]; ring) using 1
    simp
  have hcol : Projectivization.IsCollinear ({Projectivization.mk ℝ ![2, 3, 1] hu1,
      Projectivization.mk ℝ ![2, -3, 1] hu2, Projectivization.mk ℝ ![0, 1, 0] hu3} :
      Set (ℙ ℝ (Fin 3 → ℝ))) :=
    (isCollinear_triple_mk_iff hu1 hu2 hu3).mpr (by rw [Matrix.det_fin_three]; norm_num)
  have h12 : Projectivization.mk ℝ ![2, 3, 1] hu1 ≠ Projectivization.mk ℝ ![2, -3, 1] hu2 :=
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               have h1 := congrFun ht 1; have h2 := congrFun ht 2; simp at h1 h2; linarith
  have h23 : Projectivization.mk ℝ ![2, -3, 1] hu2 ≠ Projectivization.mk ℝ ![0, 1, 0] hu3 :=
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               simpa using congrFun ht 0
  have h13 : Projectivization.mk ℝ ![2, 3, 1] hu1 ≠ Projectivization.mk ℝ ![0, 1, 0] hu3 :=
    fun h ↦ by obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h
               simpa using congrFun ht 0
  exact ⟨F, _, _, _, _, _, _, hF, hsm, hcol, h12, h23, h13, huv1.symm, huv2.symm,
    hres1, hres2, hres3, cubic_tangent_residuals_collinear hF hcol h12 h23 h13 hres1 hres2 hres3⟩

/-- Concrete smooth real cubic and conic witness for Theorem 4.8 (`AreCurvesTangentAt`,
`IsTangentResidual`, `cubic_tangent_residuals_collinear_of_tangent_conic`) on
`F = 2(X₀+X₁+X₂)(X₁X₂+X₂X₀+X₀X₁) - X₀X₁X₂` tangent to `Q = X₁X₂+X₂X₀+X₀X₁`. -/
theorem real_cubic_tangent_conic_witness :
    ∃ (F Q : MvPolynomial (Fin 3) ℝ) (p₁ p₂ p₃ q₁ q₂ q₃ : ℙ ℝ (Fin 3 → ℝ)),
      F.IsHomogeneous 3 ∧ Q.IsHomogeneous 2 ∧
      (∀ p, p ∈ curveZeroLocus F → IsNonsingularPoint F p) ∧
      (∀ p, p ∈ curveZeroLocus Q → IsNonsingularPoint Q p) ∧
      ¬ Projectivization.IsCollinear ({p₁, p₂, p₃} : Set (ℙ ℝ (Fin 3 → ℝ))) ∧
      AreCurvesTangentAt F Q p₁ ∧ AreCurvesTangentAt F Q p₂ ∧ AreCurvesTangentAt F Q p₃ ∧
      q₁ ≠ p₁ ∧ q₂ ≠ p₂ ∧ q₃ ≠ p₃ ∧
      IsTangentResidual F p₁ q₁ ∧ IsTangentResidual F p₂ q₂ ∧ IsTangentResidual F p₃ q₃ ∧
      Projectivization.IsCollinear ({q₁, q₂, q₃} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  let Q : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 2 * MvPolynomial.X 0 +
      MvPolynomial.X 0 * MvPolynomial.X 1
  let F : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.C 2 * (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) * Q -
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2
  have hQ : Q.IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X ℝ 1).mul (MvPolynomial.isHomogeneous_X ℝ 2)).add
      ((MvPolynomial.isHomogeneous_X ℝ 2).mul (MvPolynomial.isHomogeneous_X ℝ 0)) |>.add
      ((MvPolynomial.isHomogeneous_X ℝ 0).mul (MvPolynomial.isHomogeneous_X ℝ 1))
  have hF0 : ((MvPolynomial.C (2 : ℝ) *
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) :
      MvPolynomial (Fin 3) ℝ)).IsHomogeneous 1 := by
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin 3) (2 : ℝ)).mul
      (((MvPolynomial.isHomogeneous_X ℝ 0).add (MvPolynomial.isHomogeneous_X ℝ 1)).add
        (MvPolynomial.isHomogeneous_X ℝ 2))
  have hF1 : (MvPolynomial.C (2 : ℝ) *
      (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2) * Q).IsHomogeneous 3 :=
    hF0.mul hQ
  have hF2 : ((MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 :
      MvPolynomial (Fin 3) ℝ)).IsHomogeneous 3 :=
    ((MvPolynomial.isHomogeneous_X ℝ 0).mul (MvPolynomial.isHomogeneous_X ℝ 1)).mul
      (MvPolynomial.isHomogeneous_X ℝ 2)
  have hF : F.IsHomogeneous 3 := hF1.sub hF2
  have hsmQ : ∀ p, p ∈ curveZeroLocus Q → IsNonsingularPoint Q p := fun p hp ↦
    ⟨hp, fun hg ↦ p.rep_ne_zero <| funext fun i ↦ by
      have h0 : p.rep 2 + p.rep 1 = 0 := by
        simpa [gradPoly_apply, Q, MvPolynomial.pderiv_X] using congrFun hg 0
      have h1 : p.rep 2 + p.rep 0 = 0 := by
        simpa [gradPoly_apply, Q, MvPolynomial.pderiv_X] using congrFun hg 1
      have h2 : p.rep 1 + p.rep 0 = 0 := by
        simpa [gradPoly_apply, Q, MvPolynomial.pderiv_X] using congrFun hg 2
      have hp0 : p.rep 0 = 0 := by linarith
      have hp1 : p.rep 1 = 0 := by linarith
      have hp2 : p.rep 2 = 0 := by linarith
      fin_cases i <;> [exact hp0; exact hp1; exact hp2]⟩
  have hsmF : ∀ p, p ∈ curveZeroLocus F → IsNonsingularPoint F p := fun p hp ↦
    ⟨hp, fun hg ↦ p.rep_ne_zero <| funext fun i ↦ by
      set x := p.rep 0; set y := p.rep 1; set z := p.rep 2
      have h0 : 2 * (x + y + z) * (z + y) + (y * z + z * x + x * y) * 2 - z * y = 0 := by
        simpa [gradPoly_apply, F, Q, MvPolynomial.pderiv_X, x, y, z] using congrFun hg 0
      have h1 : 2 * (x + y + z) * (z + x) + (y * z + z * x + x * y) * 2 - z * x = 0 := by
        simpa [gradPoly_apply, F, Q, MvPolynomial.pderiv_X, x, y, z] using congrFun hg 1
      have h2 : 2 * (x + y + z) * (y + x) + (y * z + z * x + x * y) * 2 - x * y = 0 := by
        simpa [gradPoly_apply, F, Q, MvPolynomial.pderiv_X, x, y, z] using congrFun hg 2
      have hd01 : (y - x) * (2 * x + 2 * y + z) = 0 := by linarith
      have hd12 : (z - y) * (2 * y + 2 * z + x) = 0 := by linarith
      have hd20 : (x - z) * (2 * z + 2 * x + y) = 0 := by linarith
      have hxyz : x = 0 ∧ y = 0 ∧ z = 0 := by
        rcases mul_eq_zero.mp hd01 with hxy | h1s <;> rcases mul_eq_zero.mp hd12 with hyz | h2s <;>
          rcases mul_eq_zero.mp hd20 with hzx | h3s
        · have : x = y := by linarith
          have : y = z := by linarith
          constructor <;> [skip; constructor] <;> nlinarith
        · have hx : x = y := by linarith
          have hy : y = z := by linarith
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
        · have hx : x = y := by linarith
          have hz : z = x := by linarith
          exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
        · have hx : x = y := by linarith
          have hz : z = -(3 / 2) * y := by linarith
          have : y = 0 := by nlinarith
          exact ⟨by linarith, this, by linarith⟩
        · have hy : y = z := by linarith
          have hx : x = z := by linarith
          have : z = 0 := by nlinarith
          exact ⟨by linarith, by linarith, this⟩
        · have hy : y = z := by linarith
          have hx : x = -(3 / 2) * z := by linarith
          have : z = 0 := by nlinarith
          exact ⟨by linarith, by linarith, this⟩
        · have hz : z = x := by linarith
          have hy : y = -(3 / 2) * x := by linarith
          have : x = 0 := by nlinarith
          exact ⟨this, by linarith, by linarith⟩
        · exact ⟨by linarith, by linarith, by linarith⟩
      fin_cases i <;> [exact hxyz.1; exact hxyz.2.1; exact hxyz.2.2]⟩
  have hQpt : ∀ i : Fin 3, IsNonsingularPoint Q (coordPoint i) := fun i ↦
    hsmQ _ ((mem_curveZeroLocus_mk_iff hQ (pi_single_one_ne_zero' i)).mpr (by
      fin_cases i <;> simp [Q]))
  have hFpt : ∀ i : Fin 3, IsNonsingularPoint F (coordPoint i) := fun i ↦
    hsmF _ ((mem_curveZeroLocus_mk_iff hF (pi_single_one_ne_zero' i)).mpr (by
      fin_cases i <;> simp [F, Q]))
  have htan : ∀ i : Fin 3, AreCurvesTangentAt F Q (coordPoint i) := fun i ↦ ⟨hFpt i, hQpt i, by
    rw [tangentLine_coordPoint' hF (by decide), tangentLine_coordPoint' hQ (by decide),
      Projectivization.mk_eq_mk_iff']
    refine ⟨Units.mk0 (2 : ℝ) (by norm_num), funext fun j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;>
      simp [gradPoly_apply, F, Q, MvPolynomial.pderiv_X]⟩
  have hv1 : (![0, 1, -1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 1; norm_num at this
  have hv2 : (![-1, 0, 1] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 2; norm_num at this
  have hv3 : (![1, -1, 0] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num at this
  have huv1 : Projectivization.mk ℝ (Pi.single 0 1) (pi_single_one_ne_zero' 0) ≠
      Projectivization.mk ℝ ![0, 1, -1] hv1 := fun h ↦ by
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h; simpa using congrFun ht 0
  have huv2 : Projectivization.mk ℝ (Pi.single 1 1) (pi_single_one_ne_zero' 1) ≠
      Projectivization.mk ℝ ![-1, 0, 1] hv2 := fun h ↦ by
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h; simpa using congrFun ht 1
  have huv3 : Projectivization.mk ℝ (Pi.single 2 1) (pi_single_one_ne_zero' 2) ≠
      Projectivization.mk ℝ ![1, -1, 0] hv3 := fun h ↦ by
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mp h; simpa using congrFun ht 2
  have htl1 : tangentLine F _ (hFpt 0) = joinLine huv1 := eq_joinLine_of_mem huv1
    (mem_dualLine_tangentLine hF (hFpt 0)) (by
      rw [tangentLine_coordPoint' hF (by decide), mk_mem_dualLine_mk_iff]
      simp [gradPoly_apply, F, Q, MvPolynomial.pderiv_X, dotProduct, Fin.sum_univ_three])
  have htl2 : tangentLine F _ (hFpt 1) = joinLine huv2 := eq_joinLine_of_mem huv2
    (mem_dualLine_tangentLine hF (hFpt 1)) (by
      rw [tangentLine_coordPoint' hF (by decide), mk_mem_dualLine_mk_iff]
      simp [gradPoly_apply, F, Q, MvPolynomial.pderiv_X, dotProduct, Fin.sum_univ_three])
  have htl3 : tangentLine F _ (hFpt 2) = joinLine huv3 := eq_joinLine_of_mem huv3
    (mem_dualLine_tangentLine hF (hFpt 2)) (by
      rw [tangentLine_coordPoint' hF (by decide), mk_mem_dualLine_mk_iff]
      simp [gradPoly_apply, F, Q, MvPolynomial.pderiv_X, dotProduct, Fin.sum_univ_three])
  have hres1 : IsTangentResidual F (coordPoint 0) (Projectivization.mk ℝ ![0, 1, -1] hv1) := by
    convert isTangentResidual_of_basis (pi_single_one_ne_zero' 0) hv1 huv1 (hFpt 0) htl1
      (c := -1) (a := 0) (b := 1) (by norm_num) (by simp)
      (by rw [restrictToLine_def]; simp [F, Q, map_ofNat]; ring) using 1
    · exact coordPoint_def 0
    · rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp⟩
  have hres2 : IsTangentResidual F (coordPoint 1) (Projectivization.mk ℝ ![-1, 0, 1] hv2) := by
    convert isTangentResidual_of_basis (pi_single_one_ne_zero' 1) hv2 huv2 (hFpt 1) htl2
      (c := -1) (a := 0) (b := 1) (by norm_num) (by simp)
      (by rw [restrictToLine_def]; simp [F, Q, map_ofNat]; ring) using 1
    · exact coordPoint_def 1
    · rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp⟩
  have hres3 : IsTangentResidual F (coordPoint 2) (Projectivization.mk ℝ ![1, -1, 0] hv3) := by
    convert isTangentResidual_of_basis (pi_single_one_ne_zero' 2) hv3 huv3 (hFpt 2) htl3
      (c := -1) (a := 0) (b := 1) (by norm_num) (by simp)
      (by rw [restrictToLine_def]; simp [F, Q, map_ofNat]; ring) using 1
    · exact coordPoint_def 2
    · rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp⟩
  have hncol : ¬ Projectivization.IsCollinear
      ({coordPoint (K := ℝ) 0, coordPoint 1, coordPoint 2} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
    rw [isCollinear_triple_iff_isConcurrent_triple]; exact not_isConcurrent_coordPoints
  refine ⟨F, Q, coordPoint 0, coordPoint 1, coordPoint 2,
    Projectivization.mk ℝ ![0, 1, -1] hv1, Projectivization.mk ℝ ![-1, 0, 1] hv2,
    Projectivization.mk ℝ ![1, -1, 0] hv3,
    hF, hQ, hsmF, hsmQ, hncol, htan 0, htan 1, htan 2, huv1.symm, huv2.symm, huv3.symm,
    hres1, hres2, hres3, ?_⟩
  exact cubic_tangent_residuals_collinear_of_tangent_conic hF hQ (coordPoint_ne' (by decide))
    (coordPoint_ne' (by decide)) (coordPoint_ne' (by decide))
    (htan 0) (htan 1) (htan 2) hres1 hres2 hres3

end SmoothCubicWitnesses

end Papers.arxiv_1201_1344

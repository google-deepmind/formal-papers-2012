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

public import Papers.arxiv_1201_1344.CubicTangents

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Cubic Tangent Residual, Flex, and Tangent Conic Theorems

This module formalizes under standard Lean axioms the three cubic-tangent theorems from Section 4
of Zhongxuan Luo, *"An Invariant of Algebraic Curves from the Pascal Theorem"*, `arXiv:1201.1344v1`.

## Main declarations

- **Tangent residuals of three collinear cubic points**:
  `Papers.arxiv_1201_1344.cubic_tangent_residuals_collinear_via_characteristicNumber`,
  `not_isLineComponent_of_isTangentResidual`, `cubic_tangent_residuals_collinear`.
- **Flexes of a cubic**:
  `third_intersection_isCubicFlex_of_two_flexes`,
  `existsUnique_third_flex_on_line_joining_two_flexes`, `real_three_flexes_collinear`.
- **Cubic tangent to a conic at three points**:
  `cubic_tangent_residuals_collinear_of_tangent_conic_via_characteristicNumber`,
  `cubic_tangent_residuals_collinear_of_tangent_conic`.

## Source correspondence

Citing `Invariant_Luo_Final.tex` (lines 682–727):
- Theorem 4.6 (lines 685–705): `cubic_tangent_residuals_collinear_via_characteristicNumber` and
  the unconditional algebraic proof `cubic_tangent_residuals_collinear`.
- Theorem 4.7 (lines 706–718): `existsUnique_third_flex_on_line_joining_two_flexes` and
  `third_intersection_isCubicFlex_of_two_flexes` (statement), plus
  `real_three_flexes_collinear` (proof over `ℝ`).
- Theorem 4.8 (lines 722–726):
  `cubic_tangent_residuals_collinear_of_tangent_conic_via_characteristicNumber` and the
  unconditional algebraic proof `cubic_tangent_residuals_collinear_of_tangent_conic`.

## Formalization notes

None in the theorem statements formalized in this module (note: in the proof of Theorem 4.6 at
lines 699 and 703, the ratios for `q_i = c_i v + d_i w` are printed as `c_i / d_i` rather than
`d_i / c_i`; `cubic_tangent_residuals_collinear_via_characteristicNumber` uses the consistent
coordinate ratios `d_i / c_i` matching the definition of `coordRatio`).
-/

public section

open scoped LinearAlgebra.Projectivization Matrix

namespace Papers.arxiv_1201_1344

section CubicTangentResiduals

variable {K : Type*} [Field K]

private lemma triangle_vertices_notMem_curve {a b c : ℙ K (Fin 3 → K)}
    (hnc : ¬ IsConcurrent ({a, b, c} : Set (ℙ K (Fin 3 → K))))
    {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n)
    {p_a p_b : Fin n → ℙ K (Fin 3 → K)}
    (ha : IsLineIntersections a F p_a) (hb : IsLineIntersections b F p_b)
    (hau : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hav : ∀ i, p_a i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hbv : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hbw : ∀ i, p_b i ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1) :
    meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2 ∉ curveZeroLocus F ∧
    meetPoint (pairwise_ne_of_not_isConcurrent hnc).1 ∉ curveZeroLocus F ∧
    meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1 ∉ curveZeroLocus F := by
  have hmem : ∀ p : ℙ K (Fin 3 → K), p.rep ∈ p.submodule := fun p ↦ by
    rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
  obtain ⟨huv, hvw, _, ha', hb', _⟩ := triangle_rep_mk_ne hnc
    (Projectivization.rep_ne_zero _) (Projectivization.rep_ne_zero _)
    (Projectivization.rep_ne_zero _) (hmem _) (hmem _) (hmem _)
  have h1 := notMem_curveZeroLocus_of_isLineIntersections hF
    (Projectivization.rep_ne_zero _) (Projectivization.rep_ne_zero _) huv ha' ha
    (fun i ↦ by simpa [Projectivization.mk_rep] using hau i)
    (fun i ↦ by simpa [Projectivization.mk_rep] using hav i)
  have h2 := notMem_curveZeroLocus_of_isLineIntersections hF
    (Projectivization.rep_ne_zero _) (Projectivization.rep_ne_zero _) hvw hb' hb
    (fun i ↦ by simpa [Projectivization.mk_rep] using hbv i)
    (fun i ↦ by simpa [Projectivization.mk_rep] using hbw i)
  exact ⟨by simpa [Projectivization.mk_rep] using h1.1,
    by simpa [Projectivization.mk_rep] using h1.2,
    by simpa [Projectivization.mk_rep] using h2.2⟩

/-- Characteristic-number proof that the tangent residuals of three collinear points on a cubic
are collinear, assuming the three tangent lines form a non-concurrent triangle whose vertices are
avoided by the three points and their residuals. -/
theorem cubic_tangent_residuals_collinear_via_characteristicNumber
    {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3)
    {p₁ p₂ p₃ q₁ q₂ q₃ : ℙ K (Fin 3 → K)}
    (hcol : Projectivization.IsCollinear ({p₁, p₂, p₃} : Set (ℙ K (Fin 3 → K))))
    (hp₁ : IsNonsingularPoint F p₁) (hp₂ : IsNonsingularPoint F p₂)
    (hp₃ : IsNonsingularPoint F p₃)
    (hres₁ : IsTangentResidual F p₁ q₁) (hres₂ : IsTangentResidual F p₂ q₂)
    (hres₃ : IsTangentResidual F p₃ q₃)
    (hnc : ¬ IsConcurrent ({tangentLine F p₁ hp₁, tangentLine F p₂ hp₂,
      tangentLine F p₃ hp₃} : Set (ℙ K (Fin 3 → K))))
    (hp₁u : p₁ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp₁v : p₁ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hq₁u : q₁ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hq₁v : q₁ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hp₂v : p₂ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hp₂w : p₂ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hq₂v : q₂ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hq₂w : q₂ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hq₃u : q₃ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp₃u : p₃ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2) :
    Projectivization.IsCollinear ({q₁, q₂, q₃} : Set (ℙ K (Fin 3 → K))) := by
  obtain ⟨hu_not, hv_not, hw_not⟩ := triangle_vertices_notMem_curve hnc hF hres₁.2 hres₂.2
    (fun i ↦ by fin_cases i <;> [exact hp₁u; exact hp₁u; exact hq₁u])
    (fun i ↦ by fin_cases i <;> [exact hp₁v; exact hp₁v; exact hq₁v])
    (fun i ↦ by fin_cases i <;> [exact hp₂v; exact hp₂v; exact hq₂v])
    (fun i ↦ by fin_cases i <;> [exact hp₂w; exact hp₂w; exact hq₂w])
  have hchar := cubic_characteristicNumber_eq_neg_one hnc hF hu_not hv_not hw_not
    hres₁.2 hres₂.2 hres₃.2
  rw [characteristicNumber_def, triangleCharacteristicProduct_def] at hchar
  dsimp only at hchar
  simp only [characteristicRatio_def, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hchar
  have hmem : ∀ p : ℙ K (Fin 3 → K), p.rep ∈ p.submodule := fun p ↦ by
    rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
  have hpr := (isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one hnc
    (Projectivization.rep_ne_zero _) (Projectivization.rep_ne_zero _)
    (Projectivization.rep_ne_zero _) (hmem _) (hmem _) (hmem _)
    (mem_dualLine_tangentLine hF hp₁) (mem_dualLine_tangentLine hF hp₂)
    (mem_dualLine_tangentLine hF hp₃) hp₁v hp₂w hp₃u).mp hcol
  have hqr : coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep q₁ *
      coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep q₂ *
      coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep q₃ = -1 := by
    set r₁ := coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep
      (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep p₁
    set r₂ := coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep
      (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep p₂
    set r₃ := coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep
      (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep p₃
    set s₁ := coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep
      (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep q₁
    set s₂ := coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep
      (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep q₂
    set s₃ := coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep
      (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep q₃
    linear_combination hchar - (r₁ * r₂ * r₃ + (-1)) * (s₁ * s₂ * s₃) * hpr
  exact (isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one hnc
    (Projectivization.rep_ne_zero _) (Projectivization.rep_ne_zero _)
    (Projectivization.rep_ne_zero _) (hmem _) (hmem _) (hmem _)
    (hres₁.mem_tangentLine hp₁) (hres₂.mem_tangentLine hp₂) (hres₃.mem_tangentLine hp₃)
    hq₁v hq₂w hq₃u).mpr hqr

private lemma isHomogeneous_of_mul_homog {P Q : MvPolynomial (Fin 3) K} {m n : ℕ}
    (hPQ : (P * Q).IsHomogeneous (m + n)) (hP : P.IsHomogeneous m) (hP0 : P ≠ 0) :
    Q.IsHomogeneous n := by
  have hcz : ∀ d, d ≠ n → MvPolynomial.homogeneousComponent d Q = 0 := fun d hdn ↦ by
    have hm := hP.homogeneousComponent_mul_right Q (d + m)
    rw [mul_comm Q P, ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_left m d)).elim),
      Nat.add_sub_cancel] at hm
    have h0 := MvPolynomial.homogeneousComponent_eq_zero' (d + m) (P * Q) fun s hs ↦ by
      have hd : s.degree = m + n := by
        simpa [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum] using
          hPQ (MvPolynomial.mem_support_iff.mp hs)
      omega
    exact (mul_eq_zero.mp (h0 ▸ hm).symm).resolve_right hP0
  have hQ_eq : Q = MvPolynomial.homogeneousComponent n Q := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent Q]
    by_cases hlt : n ∈ Finset.range (Q.totalDegree + 1)
    · rw [Finset.sum_eq_single n (fun d _ ↦ hcz d) (fun h ↦ (h hlt).elim)]
    · rw [Finset.sum_eq_zero fun d hd ↦ hcz d (fun h ↦ hlt (h ▸ hd))]
      exact (MvPolynomial.homogeneousComponent_eq_zero n Q (by
        simp only [Finset.mem_range, not_lt] at hlt; omega)).symm
  exact hQ_eq ▸ MvPolynomial.homogeneousComponent_isHomogeneous n Q

private lemma isCollinear_of_mem_dualLine {l p₁ p₂ p₃ : ℙ K (Fin 3 → K)}
    (h₁ : p₁ ∈ dualLine l) (h₂ : p₂ ∈ dualLine l) (h₃ : p₃ ∈ dualLine l) :
    Projectivization.IsCollinear ({p₁, p₂, p₃} : Set (ℙ K (Fin 3 → K))) := by
  refine ⟨dualLine l, inferInstance, (finrank_submodule_dualLine l).le, fun q hq ↦ ?_⟩
  rcases hq with rfl | rfl | rfl <;> assumption

private lemma mem_curveZeroLocus_eq_of_isLineIntersections {a : ℙ K (Fin 3 → K)}
    {F : MvPolynomial (Fin 3) K} {n : ℕ} (hF : F.IsHomogeneous n)
    {p : Fin n → ℙ K (Fin 3 → K)} (hi : IsLineIntersections a F p) {r : ℙ K (Fin 3 → K)}
    (hra : r ∈ dualLine a) (hrF : r ∈ curveZeroLocus F) : ∃ i : Fin n, r = p i := by
  obtain ⟨u, v, hu, hv, huv, ha⟩ := exists_joinLine_eq a
  obtain ⟨c, α, β, hne, hc, hpeq, hfac⟩ := hi.2 u v hu hv huv ha
  obtain ⟨s, t, hst⟩ := exists_rep_eq_smul_add_smul hu hv huv (ha ▸ hra)
  have hev : MvPolynomial.eval ![s, t] (restrictToLine u v F) = 0 := by
    rw [eval_restrictToLine, hst]; exact (mem_curveZeroLocus_iff_eval_rep hF).mp hrF
  rw [hfac] at hev
  simp only [map_mul, map_prod, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hev
  obtain ⟨i, _, hbi⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hev).resolve_left hc)
  have hrel : β i * s = α i * t := sub_eq_zero.mp hbi
  have hst_ne : s • u + t • v ≠ 0 := hst ▸ r.rep_ne_zero
  refine ⟨i, ?_⟩
  rw [hpeq i, ← r.mk_rep, Projectivization.mk_eq_mk_iff']
  by_cases hα : α i = 0
  · have hs : s = 0 := (mul_eq_zero.mp (by rwa [hα, zero_mul] at hrel)).resolve_left
      (fun h ↦ hne i (by simp [hα, h]))
    have ht : t ≠ 0 := fun h ↦ hst_ne (by simp [hs, h])
    exact ⟨t / β i, by
      have hβ : β i ≠ 0 := fun h ↦ hne i (by simp [hα, h])
      rw [← hst, hα, hs, zero_smul, zero_add, zero_add, smul_smul, div_mul_cancel₀ _ hβ]⟩
  · have hs : s ≠ 0 := fun hs0 ↦ hst_ne <| by
      rw [hs0, mul_zero] at hrel; simp [hs0, (mul_eq_zero.mp hrel.symm).resolve_left hα]
    refine ⟨s / α i, ?_⟩
    rw [← hst, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hα]
    congr 2; rw [div_mul_eq_mul_div, div_eq_iff hα]
    exact (mul_comm _ _).trans (hrel.trans (mul_comm _ _))

private lemma tangentLine_ne_of_three_distinct_collinear {F : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous 3) {l p₁ p₂ p₃ q₁ : ℙ K (Fin 3 → K)}
    (h₂l : p₂ ∈ dualLine l) (h₃l : p₃ ∈ dualLine l)
    (h₂F : p₂ ∈ curveZeroLocus F) (h₃F : p₃ ∈ curveZeroLocus F)
    (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₁₃ : p₁ ≠ p₃)
    (hres₁ : IsTangentResidual F p₁ q₁) : tangentLine F p₁ hres₁.1 ≠ l := by
  intro heq
  have hi : IsLineIntersections l F ![p₁, p₁, q₁] := heq ▸ hres₁.2
  obtain ⟨i₂, hi₂⟩ := mem_curveZeroLocus_eq_of_isLineIntersections hF hi h₂l h₂F
  obtain ⟨i₃, hi₃⟩ := mem_curveZeroLocus_eq_of_isLineIntersections hF hi h₃l h₃F
  have h2q : p₂ = q₁ := by
    fin_cases i₂
    · exact (h₁₂.symm hi₂).elim
    · exact (h₁₂.symm hi₂).elim
    · exact hi₂
  have h3q : p₃ = q₁ := by
    fin_cases i₃
    · exact (h₁₃.symm hi₃).elim
    · exact (h₁₃.symm hi₃).elim
    · exact hi₃
  exact h₂₃ (h2q.trans h3q.symm)

private lemma curveZeroLocus_homog_one_eq_dualLine {L : MvPolynomial (Fin 3) K}
    (hL : L.IsHomogeneous 1) (hL0 : L ≠ 0) :
    ∃ l : ℙ K (Fin 3 → K), curveZeroLocus L = (dualLine l : Set (ℙ K (Fin 3 → K))) := by
  let w : Fin 3 → K := fun j ↦ L.coeff (Finsupp.single j 1)
  have hLeq : L = ∑ j : Fin 3, MvPolynomial.C (w j) * MvPolynomial.X j := by
    simpa [w, MvPolynomial.smul_eq_C_mul, MvPolynomial.homogeneousComponent_eq_self hL] using
      MvPolynomial.homogeneousComponent_one_eq_sum L
  have hw0 : w ≠ 0 := fun h ↦ hL0 (by simp [hLeq, h])
  refine ⟨Projectivization.mk K w hw0, ?_⟩
  ext q; rw [mem_curveZeroLocus_iff_eval_rep hL, hLeq, SetLike.mem_coe, mem_dualLine_mk_iff hw0]
  simp [dotProduct]

private lemma residual_mem_curveZeroLocus_of_factor {F M_lin : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous 3) (hM : M_lin.IsHomogeneous 1) {p q : ℙ K (Fin 3 → K)}
    (hres : IsTangentResidual F p q) {u v : Fin 3 → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv)
    (hp_eq : p = Projectivization.mk K u hu) (hl : tangentLine F p hres.1 = joinLine huv)
    {c : K} (hc : c ≠ 0)
    (hfac : restrictToLine u v F =
      MvPolynomial.C c * MvPolynomial.X 1 ^ 2 * restrictToLine u v M_lin) :
    M_lin ≠ 0 ∧ q ∈ curveZeroLocus M_lin := by
  have hP0 : restrictToLine u v F ≠ 0 := fun h0 ↦
    hres.not_isLineComponent hres.1
      (hl ▸ (restrictToLine_eq_zero_iff_isLineComponent hu hv huv F).mp h0)
  set R := restrictToLine u v M_lin
  have hR0 : R ≠ 0 := fun h0 ↦ hP0 (by rw [hfac, h0, mul_zero])
  have hM0 : M_lin ≠ 0 := fun h0 ↦ hR0 (by simp [R, h0, restrictToLine_def])
  have hRhom : R.IsHomogeneous 1 := isHomogeneous_restrictToLine hM
  set a := R.coeff (Finsupp.single 0 1)
  set b := R.coeff (Finsupp.single 1 1)
  have hReq : R = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b * MvPolynomial.X 1 := by
    have h1 := MvPolynomial.homogeneousComponent_one_eq_sum R
    rw [MvPolynomial.homogeneousComponent_eq_self hRhom, Fin.sum_univ_two] at h1
    simpa [a, b, MvPolynomial.smul_eq_C_mul] using h1
  have hab : a ≠ 0 ∨ b ≠ 0 := by by_contra! h; exact hR0 (by rw [hReq, h.1, h.2]; simp)
  have hli : LinearIndependent K ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]
    intro t ht; apply huv; rw [eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨t, ht⟩
  have hq0_ne : (-b) • u + a • v ≠ 0 := fun h0 ↦ by
    have hcoef := Fintype.linearIndependent_iff.mp hli ![-b, a]
      (by simpa [Fin.sum_univ_two] using h0)
    rcases hab with ha | hb
    · exact ha (hcoef 1)
    · exact hb (neg_eq_zero.mp (hcoef 0))
  let q₀ := Projectivization.mk K ((-b) • u + a • v) hq0_ne
  have hpl : p ∈ dualLine (tangentLine F p hres.1) := mem_dualLine_tangentLine hF hres.1
  have hq0_mem : q₀ ∈ dualLine (tangentLine F p hres.1) := by
    have hu_sub : u ∈ (dualLine (tangentLine F p hres.1)).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ hu).mpr
        (hl ▸ left_mem_dualLine_joinLine huv)
    have hv_sub : v ∈ (dualLine (tangentLine F p hres.1)).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ hv).mpr
        (hl ▸ right_mem_dualLine_joinLine huv)
    exact (Projectivization.Subspace.mem_submodule_iff _ hq0_ne).mp
      ((dualLine _).submodule.add_mem ((dualLine _).submodule.smul_mem _ hu_sub)
        ((dualLine _).submodule.smul_mem _ hv_sub))
  have hres0 : IsTangentResidual F p q₀ := by
    refine ⟨hres.1, isLineIntersections_iff_exists_basis.mpr
      ⟨fun i ↦ by fin_cases i <;> [exact hpl; exact hpl; exact hq0_mem],
        u, v, hu, hv, huv, hl, c, ![1, 1, -b], ![0, 0, a],
        fun i ↦ by fin_cases i <;> [simpa using hu; simpa using hu; exact hq0_ne],
        hc, fun i ↦ by fin_cases i <;> simp [hp_eq, q₀], ?_⟩⟩
    rw [hfac, hReq, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul,
      map_one, one_mul, zero_sub, map_neg]; ring
  have hqq : q = q₀ := hres.unique hF hres0
  refine ⟨hM0, ?_⟩
  rw [hqq, mem_curveZeroLocus_mk_iff hM hq0_ne, ← eval_restrictToLine]
  change MvPolynomial.eval ![-b, a] R = 0
  rw [hReq]; simp; ring

/-- If a cubic `F` has a tangent residual at a point `p` lying on a line `l`, then `l` cannot be a
line component of `F`. -/
theorem not_isLineComponent_of_isTangentResidual {F : MvPolynomial (Fin 3) K}
    {p q l : ℙ K (Fin 3 → K)} (hpl : p ∈ dualLine l) (hres : IsTangentResidual F p q) :
    ¬ IsLineComponent l F := by
  rintro ⟨C₂, hFC⟩
  have hevL : MvPolynomial.eval p.rep (linePoly l) = 0 := by
    rw [eval_linePoly, ← mem_dualLine_iff]; exact hpl
  have hgrad : gradPoly F p.rep = MvPolynomial.eval p.rep C₂ • l.rep := by
    rw [hFC, gradPoly_mul, gradPoly_linePoly, hevL, zero_smul, add_zero]
  have htl : tangentLine F p hres.1 = l := by
    rw [tangentLine_def]; conv_rhs => rw [← l.mk_rep]
    rw [Projectivization.mk_eq_mk_iff']
    exact ⟨MvPolynomial.eval p.rep C₂, hgrad.symm⟩
  exact hres.not_isLineComponent hres.1 (htl ▸ ⟨C₂, hFC⟩)

/-- Unconditional algebraic proof over any field `K` that if a line cuts a cubic `F` in three
distinct points `p₁, p₂, p₃`, then the tangent residuals `q₁, q₂, q₃` at `p₁, p₂, p₃` are
collinear. -/
theorem cubic_tangent_residuals_collinear {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3)
    {p₁ p₂ p₃ q₁ q₂ q₃ : ℙ K (Fin 3 → K)}
    (hcol : Projectivization.IsCollinear ({p₁, p₂, p₃} : Set (ℙ K (Fin 3 → K))))
    (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₁₃ : p₁ ≠ p₃)
    (hres₁ : IsTangentResidual F p₁ q₁) (hres₂ : IsTangentResidual F p₂ q₂)
    (hres₃ : IsTangentResidual F p₃ q₃) :
    Projectivization.IsCollinear ({q₁, q₂, q₃} : Set (ℙ K (Fin 3 → K))) := by
  let l := joinLine h₁₂
  have hp₁l : p₁ ∈ dualLine l := left_mem_dualLine_joinLine h₁₂
  have hp₂l : p₂ ∈ dualLine l := right_mem_dualLine_joinLine h₁₂
  have hp₃l : p₃ ∈ dualLine l := (mem_dualLine_joinLine_iff_isCollinear h₁₂).mpr hcol
  have hnl : ¬ IsLineComponent l F := not_isLineComponent_of_isTangentResidual hp₁l hres₁
  let l₁ := tangentLine F p₁ hres₁.1
  let l₂ := tangentLine F p₂ hres₂.1
  let l₃ := tangentLine F p₃ hres₃.1
  have hl₁_ne : l₁ ≠ l := tangentLine_ne_of_three_distinct_collinear hF hp₂l hp₃l
    hres₂.1.1 hres₃.1.1 h₁₂ h₂₃ h₁₃ hres₁
  have hl₂_ne : l₂ ≠ l := tangentLine_ne_of_three_distinct_collinear hF hp₁l hp₃l
    hres₁.1.1 hres₃.1.1 h₁₂.symm h₁₃ h₂₃ hres₂
  have hl₃_ne : l₃ ≠ l := tangentLine_ne_of_three_distinct_collinear hF hp₁l hp₂l
    hres₁.1.1 hres₂.1.1 h₁₃.symm h₁₂ h₂₃.symm hres₃
  let L₁ := linePoly l₁; let L₂ := linePoly l₂; let L₃ := linePoly l₃; let Z := linePoly l
  obtain ⟨u₀, v₀, hu₀, hv₀, huv₀, hl₀⟩ := exists_joinLine_eq l
  have hnot_comp_line : ∀ {a : ℙ K (Fin 3 → K)}, a ≠ l → restrictToLine u₀ v₀ (linePoly a) ≠ 0 :=
    fun {a} hne h0 ↦ hne <| by
      obtain ⟨R, hR⟩ := hl₀ ▸ (restrictToLine_eq_zero_iff_isLineComponent hu₀ hv₀ huv₀ _).mp h0
      have hRhom := isHomogeneous_of_mul_homog (m := 1) (n := 0)
        (hR ▸ isHomogeneous_linePoly a) (isHomogeneous_linePoly l) (linePoly_ne_zero l)
      have hRc : R = MvPolynomial.C (R.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hRhom.totalDegree_le)
      have hrep : a.rep = R.coeff 0 • l.rep := by
        have hg := congrArg (fun P ↦ gradPoly P 0) hR
        rw [gradPoly_linePoly, hRc, mul_comm, gradPoly_C_mul, gradPoly_linePoly] at hg; exact hg
      rw [← a.mk_rep, ← l.mk_rep, Projectivization.mk_eq_mk_iff']
      exact ⟨R.coeff 0, hrep.symm⟩
  have hL_ncomp : ¬ IsLineComponent l (L₁ * L₂ * L₃) := fun h ↦ by
    have h0 := (restrictToLine_eq_zero_iff_isLineComponent hu₀ hv₀ huv₀ _).mpr (hl₀ ▸ h)
    rw [restrictToLine_mul, restrictToLine_mul] at h0
    rcases mul_eq_zero.mp h0 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact hnot_comp_line hl₁_ne h1
      · exact hnot_comp_line hl₂_ne h2
    · exact hnot_comp_line hl₃_ne h3
  have hL_hom : (L₁ * L₂ * L₃).IsHomogeneous 3 :=
    ((isHomogeneous_linePoly l₁).mul (isHomogeneous_linePoly l₂)).mul (isHomogeneous_linePoly l₃)
  have hpair : Pairwise (fun i j : Fin 3 ↦ ![p₁, p₂, p₃] i ≠ ![p₁, p₂, p₃] j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [h₁₂.symm, h₂₃.symm, h₁₃.symm]
  have hiF := isLineIntersections_of_pairwise_ne hF hnl
    (fun i : Fin 3 ↦ by fin_cases i <;> [exact hp₁l; exact hp₂l; exact hp₃l])
    (fun i : Fin 3 ↦ by fin_cases i <;> [exact hres₁.1.1; exact hres₂.1.1; exact hres₃.1.1]) hpair
  have hiL := isLineIntersections_of_pairwise_ne hL_hom hL_ncomp
    (fun i : Fin 3 ↦ by fin_cases i <;> [exact hp₁l; exact hp₂l; exact hp₃l])
    (fun i : Fin 3 ↦ by
      rw [curveZeroLocus_mul ((isHomogeneous_linePoly l₁).mul (isHomogeneous_linePoly l₂))
          (isHomogeneous_linePoly l₃),
        curveZeroLocus_mul (isHomogeneous_linePoly l₁) (isHomogeneous_linePoly l₂),
        curveZeroLocus_linePoly, curveZeroLocus_linePoly, curveZeroLocus_linePoly]
      fin_cases i
      · exact Or.inl (Or.inl (mem_dualLine_tangentLine hF hres₁.1))
      · exact Or.inl (Or.inr (mem_dualLine_tangentLine hF hres₂.1))
      · exact Or.inr (mem_dualLine_tangentLine hF hres₃.1)) hpair
  obtain ⟨cF, αF, βF, hneF, _, hpF, hfacF⟩ := hiF.2 u₀ v₀ hu₀ hv₀ huv₀ hl₀
  obtain ⟨cL, αL, βL, hneL, hcL, hpL, hfacL⟩ := hiL.2 u₀ v₀ hu₀ hv₀ huv₀ hl₀
  have hli0 : LinearIndependent K ![u₀, v₀] := by
    rw [LinearIndependent.pair_iff' hu₀]
    intro t ht; apply huv₀; rw [eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨t, ht⟩
  have hscale : ∀ i : Fin 3, ∃ t : K, αF i = t * αL i ∧ βF i = t * βL i := fun i ↦ by
    have heq := (hpF i).symm.trans (hpL i)
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
    have h0 : (t * αL i - αF i) • u₀ + (t * βL i - βF i) • v₀ = 0 := by
      have ht' : t • (αL i • u₀ + βL i • v₀) = αF i • u₀ + βF i • v₀ := ht
      rw [smul_add, smul_smul, smul_smul] at ht'
      rw [sub_smul, sub_smul]; linear_combination ht'
    have hcf := Fintype.linearIndependent_iff.mp hli0 ![t * αL i - αF i, t * βL i - βF i]
      (by simpa [Fin.sum_univ_two] using h0)
    exact ⟨t, (sub_eq_zero.mp (hcf 0)).symm, (sub_eq_zero.mp (hcf 1)).symm⟩
  choose t htα htβ using hscale
  let c : K := cF * (∏ i : Fin 3, t i) / cL
  have hrest_sub : restrictToLine u₀ v₀ (F - MvPolynomial.C c * (L₁ * L₂ * L₃)) = 0 := by
    rw [restrictToLine_def, map_sub, ← restrictToLine_def, ← restrictToLine_def,
      restrictToLine_mul, restrictToLine_C, hfacF, hfacL]
    have hprod : (∏ i : Fin 3, (MvPolynomial.C (βF i) * MvPolynomial.X (0 : Fin 2) -
        MvPolynomial.C (αF i) * MvPolynomial.X 1)) =
        MvPolynomial.C (∏ i : Fin 3, t i) * ∏ i : Fin 3, (MvPolynomial.C (βL i) * MvPolynomial.X 0 -
          MvPolynomial.C (αL i) * MvPolynomial.X 1) := by
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [htα i, htβ i, map_mul, map_mul]; ring
    rw [hprod, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      show c * cL = cF * ∏ i : Fin 3, t i by simp only [c]; exact div_mul_cancel₀ _ hcL, sub_self]
  obtain ⟨Q, hFQ'⟩ := hl₀ ▸ (restrictToLine_eq_zero_iff_isLineComponent hu₀ hv₀ huv₀ _).mp hrest_sub
  have hFQ : F = MvPolynomial.C c * (L₁ * L₂ * L₃) + Z * Q := eq_add_of_sub_eq' hFQ'
  have hQ_hom : Q.IsHomogeneous 2 := by
    have hsub_hom : (F - MvPolynomial.C c * (L₁ * L₂ * L₃)).IsHomogeneous 3 :=
      hF.sub (by simpa using (MvPolynomial.isHomogeneous_C (Fin 3) c).mul hL_hom)
    exact isHomogeneous_of_mul_homog (m := 1) (n := 2) (hFQ' ▸ hsub_hom)
      (isHomogeneous_linePoly l) (linePoly_ne_zero l)
  have hQ_zero : ∀ {p : ℙ K (Fin 3 → K)} (hp : IsNonsingularPoint F p) (hpl : p ∈ dualLine l)
      (hlp : tangentLine F p hp ≠ l) (G : MvPolynomial (Fin 3) K),
      L₁ * L₂ * L₃ = linePoly (tangentLine F p hp) * G → p ∈ curveZeroLocus Q := by
    intro p hp hpl hlp G hG
    rw [mem_curveZeroLocus_iff_eval_rep hQ_hom]
    have hZp : MvPolynomial.eval p.rep Z = 0 := by rw [eval_linePoly, ← mem_dualLine_iff]; exact hpl
    have hLp : MvPolynomial.eval p.rep (linePoly (tangentLine F p hp)) = 0 := by
      rw [eval_linePoly, ← mem_dualLine_iff]; exact mem_dualLine_tangentLine hF hp
    have hgrad : gradPoly F p.rep =
        (c * MvPolynomial.eval p.rep G) • (tangentLine F p hp).rep +
          MvPolynomial.eval p.rep Q • l.rep := by
      conv_lhs => rw [hFQ]
      rw [hG, gradPoly_add, gradPoly_C_mul, gradPoly_mul, gradPoly_mul, gradPoly_linePoly,
        gradPoly_linePoly, hLp, hZp, zero_smul, zero_smul, add_zero, add_zero, smul_smul]
    obtain ⟨s, hs⟩ := Projectivization.exists_smul_eq_mk_rep K (gradPoly F p.rep) hp.2
    have htg_rep : (tangentLine F p hp).rep = (s : K) • gradPoly F p.rep := by
      simpa only [tangentLine_def, Units.smul_def] using hs.symm
    have hs_inv : (s : K)⁻¹ • (tangentLine F p hp).rep = gradPoly F p.rep := by
      rw [htg_rep, smul_smul, inv_mul_cancel₀ s.ne_zero, one_smul]
    have hlin : (c * MvPolynomial.eval p.rep G - (s : K)⁻¹) • (tangentLine F p hp).rep +
        MvPolynomial.eval p.rep Q • l.rep = 0 := by
      rw [sub_smul, hs_inv, hgrad]; abel
    have hli_tl := Projectivization.linearIndependent_pair_iff_ne.mpr hlp
    exact Fintype.linearIndependent_iff.mp hli_tl
      ![c * MvPolynomial.eval p.rep G - (s : K)⁻¹, MvPolynomial.eval p.rep Q]
      (by simpa [Fin.sum_univ_two] using hlin) 1
  obtain ⟨M_lin, hQM⟩ := isLineComponent_of_vanishes_on_more_than_deg (d := 2) hQ_hom
    (fun i : Fin 3 ↦ by fin_cases i <;> [exact hp₁l; exact hp₂l; exact hp₃l])
    (fun i : Fin 3 ↦ by
      fin_cases i
      · change p₁ ∈ curveZeroLocus Q; exact hQ_zero hres₁.1 hp₁l hl₁_ne (L₂ * L₃) (by ring)
      · change p₂ ∈ curveZeroLocus Q; exact hQ_zero hres₂.1 hp₂l hl₂_ne (L₁ * L₃) (by ring)
      · change p₃ ∈ curveZeroLocus Q; exact hQ_zero hres₃.1 hp₃l hl₃_ne (L₁ * L₂) (by ring)) hpair
  have hM_hom : M_lin.IsHomogeneous 1 := isHomogeneous_of_mul_homog (m := 1) (n := 1)
    (hQM ▸ hQ_hom) (isHomogeneous_linePoly l) (linePoly_ne_zero l)
  have hF_final : F = MvPolynomial.C c * (L₁ * L₂ * L₃) + Z ^ 2 * M_lin := by
    rw [hFQ, hQM]; ring
  have hq_mem : ∀ {p q : ℙ K (Fin 3 → K)} (hres : IsTangentResidual F p q) (hpl : p ∈ dualLine l)
      (G : MvPolynomial (Fin 3) K), L₁ * L₂ * L₃ = linePoly (tangentLine F p hres.1) * G →
      M_lin ≠ 0 ∧ q ∈ curveZeroLocus M_lin := by
    intro p q hres hpl G hG
    obtain ⟨v, hv, hpv, hl_eq⟩ := exists_basis_with_point (mem_dualLine_tangentLine hF hres.1)
    have hrestL : restrictToLine p.rep v (linePoly (tangentLine F p hres.1)) = 0 :=
      (restrictToLine_eq_zero_iff_isLineComponent p.rep_ne_zero hv hpv _).mpr
        (hl_eq ▸ dvd_refl _)
    have hrestZ : restrictToLine p.rep v Z =
        MvPolynomial.C (MvPolynomial.eval v Z) * MvPolynomial.X 1 := by
      have hZp : MvPolynomial.eval p.rep Z = 0 := by
        rw [eval_linePoly, ← mem_dualLine_iff]; exact hpl
      have h1 := MvPolynomial.homogeneousComponent_one_eq_sum (restrictToLine p.rep v Z)
      rw [MvPolynomial.homogeneousComponent_eq_self
          (isHomogeneous_restrictToLine (isHomogeneous_linePoly l)), Fin.sum_univ_two,
        show (restrictToLine p.rep v Z).coeff (Finsupp.single 0 1) = MvPolynomial.eval p.rep Z from
          coeff_X0_pow_restrictToLine (isHomogeneous_linePoly l),
        show (restrictToLine p.rep v Z).coeff (Finsupp.single 1 1) = MvPolynomial.eval v Z from
          coeff_X1_pow_restrictToLine (isHomogeneous_linePoly l), hZp] at h1
      simpa [MvPolynomial.smul_eq_C_mul] using h1
    have hrestF : restrictToLine p.rep v F =
        MvPolynomial.C (MvPolynomial.eval v Z ^ 2) * MvPolynomial.X 1 ^ 2 *
          restrictToLine p.rep v M_lin := by
      rw [hF_final, hG, restrictToLine_def, map_add, ← restrictToLine_def, ← restrictToLine_def,
        restrictToLine_mul, restrictToLine_mul, hrestL, zero_mul, mul_zero, zero_add,
        restrictToLine_mul, show Z ^ 2 = Z * Z by ring, restrictToLine_mul, hrestZ, map_pow]; ring
    have hvZ_ne : MvPolynomial.eval v Z ^ 2 ≠ 0 := fun h0 ↦
      hres.not_isLineComponent hres.1 (hl_eq ▸
        (restrictToLine_eq_zero_iff_isLineComponent p.rep_ne_zero hv hpv F).mp
          (by rw [hrestF, h0, map_zero, zero_mul, zero_mul]))
    exact residual_mem_curveZeroLocus_of_factor hF hM_hom hres p.rep_ne_zero hv hpv
      p.mk_rep.symm hl_eq hvZ_ne hrestF
  obtain ⟨hM0, hq₁M⟩ := hq_mem hres₁ hp₁l (L₂ * L₃) (by ring)
  obtain ⟨_, hq₂M⟩ := hq_mem hres₂ hp₂l (L₁ * L₃) (by ring)
  obtain ⟨_, hq₃M⟩ := hq_mem hres₃ hp₃l (L₁ * L₂) (by ring)
  obtain ⟨m, hm⟩ := curveZeroLocus_homog_one_eq_dualLine hM_hom hM0
  exact isCollinear_of_mem_dualLine (SetLike.mem_coe.mp (hm ▸ hq₁M))
    (SetLike.mem_coe.mp (hm ▸ hq₂M)) (SetLike.mem_coe.mp (hm ▸ hq₃M))

end CubicTangentResiduals

section CubicFlexes

variable {K : Type*} [Field K]

private lemma not_isLineComponent_of_isCubicFlex {F : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous 3) {p : ℙ K (Fin 3 → K)} (hf : IsCubicFlex F p)
    (l : ℙ K (Fin 3 → K)) : ¬ IsLineComponent l F := by
  intro hcomp
  have hne : tangentLine F p hf.1 ≠ l := fun h ↦ hf.not_isLineComponent hf.1 (h ▸ hcomp)
  let r := meetPoint hne
  have hr_tl : r ∈ dualLine (tangentLine F p hf.1) := meetPoint_mem_left hne
  have hr_l : r ∈ dualLine l := meetPoint_mem_right hne
  have hr_F : r ∈ curveZeroLocus F := by
    obtain ⟨Q, hQ⟩ := hcomp
    rw [mem_curveZeroLocus_iff_eval_rep hF, hQ, map_mul, eval_linePoly,
      mem_dualLine_iff.mp hr_l, zero_mul]
  obtain ⟨i, hi⟩ := mem_curveZeroLocus_eq_of_isLineIntersections hF hf.2 hr_tl hr_F
  have hpr : r = p := by fin_cases i <;> exact hi
  exact not_isLineComponent_of_isTangentResidual (hpr ▸ hr_l) hf hcomp

private lemma finTwo_homog_deg' {P : MvPolynomial (Fin 2) K} {n : ℕ}
    (hP : P.IsHomogeneous n) {s : Fin 2 →₀ ℕ} (hs : s ∈ P.support) : s 0 + s 1 = n := by
  have hd := hP (MvPolynomial.mem_support_iff.mp hs)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hd
  simpa using hd

private lemma finTwo_deg3_of_vanish_ends {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous 3)
    (h30 : P.coeff (Finsupp.single 0 3) = 0) (h03 : P.coeff (Finsupp.single 1 3) = 0) :
    P = MvPolynomial.X 0 * MvPolynomial.X 1 *
      (MvPolynomial.C (P.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) * MvPolynomial.X 0 +
        MvPolynomial.C (P.coeff (Finsupp.single 0 1 + Finsupp.single 1 2)) * MvPolynomial.X 1) := by
  classical
  let s21 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let s12 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2
  have hsub : P.support ⊆ {s21, s12} := fun s hs ↦ by
    have hdeg := finTwo_homog_deg' hP hs
    have h0 : s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 ∨ s 0 = 3 := by omega
    rcases h0 with h | h | h | h
    · have hseq : s = Finsupp.single 1 3 := by ext i; fin_cases i <;> simp [h]; omega
      exact (MvPolynomial.mem_support_iff.mp hs (hseq ▸ h03)).elim
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
        (by ext i; fin_cases i <;> simp [s12, h]; omega))
    · exact Finset.mem_insert.mpr (Or.inl (by ext i; fin_cases i <;> simp [s21, h]; omega))
    · have hseq : s = Finsupp.single 0 3 := by ext i; fin_cases i <;> simp [h]; omega
      exact (MvPolynomial.mem_support_iff.mp hs (hseq ▸ h30)).elim
  have hne : s21 ≠ s12 := fun h ↦ by have := DFunLike.congr_fun h 0; simp [s21, s12] at this
  have hmon : ∀ (c : K) (a b : ℕ),
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b) c =
        MvPolynomial.C c * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) := fun c a b ↦ by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_one]
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_subset hsub (fun s _ hns ↦ by simp [MvPolynomial.notMem_support_iff.mp hns]),
    Finset.sum_pair hne, hmon, hmon]; ring

private lemma exists_third_intersection_of_two_flexes {F : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous 3) {p₁ p₂ : ℙ K (Fin 3 → K)} (hp₁₂ : p₁ ≠ p₂)
    (hf₁ : IsCubicFlex F p₁) (hf₂ : IsCubicFlex F p₂) :
    ∃ q : ℙ K (Fin 3 → K), q ≠ p₁ ∧ q ≠ p₂ ∧
      IsLineIntersections (joinLine hp₁₂) F ![p₁, p₂, q] ∧
      ∀ q' : ℙ K (Fin 3 → K), IsLineIntersections (joinLine hp₁₂) F ![p₁, p₂, q'] → q' = q := by
  let u := p₁.rep; let v := p₂.rep
  have hu : u ≠ 0 := p₁.rep_ne_zero; have hv : v ≠ 0 := p₂.rep_ne_zero
  have huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv := by
    simpa [u, v, Projectivization.mk_rep] using hp₁₂
  have hl : joinLine hp₁₂ = joinLine huv := eq_joinLine_of_mem huv
    (by simpa [u, Projectivization.mk_rep] using left_mem_dualLine_joinLine hp₁₂)
    (by simpa [v, Projectivization.mk_rep] using right_mem_dualLine_joinLine hp₁₂)
  have h30 : (restrictToLine u v F).coeff (Finsupp.single 0 3) = 0 := by
    rw [coeff_X0_pow_restrictToLine hF, (mem_curveZeroLocus_iff_eval_rep hF).mp hf₁.1.1]
  have h03 : (restrictToLine u v F).coeff (Finsupp.single 1 3) = 0 := by
    rw [coeff_X1_pow_restrictToLine hF, (mem_curveZeroLocus_iff_eval_rep hF).mp hf₂.1.1]
  have hPeq := finTwo_deg3_of_vanish_ends (isHomogeneous_restrictToLine (u := u) (v := v) hF)
    h30 h03
  set a := (restrictToLine u v F).coeff (Finsupp.single 0 2 + Finsupp.single 1 1)
  set b := (restrictToLine u v F).coeff (Finsupp.single 0 1 + Finsupp.single 1 2)
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    have hdot : dotProduct v (gradPoly F u) = 0 := by
      rwa [← coeff_restrictToLine_pred_one hF (by decide : 1 ≤ 3) u v]
    have hp₂t : p₂ ∈ dualLine (tangentLine F p₁ hf₁.1) := by
      rw [tangentLine_def, mem_dualLine_mk_iff, dotProduct_comm]; exact hdot
    obtain ⟨i, hi⟩ := mem_curveZeroLocus_eq_of_isLineIntersections hF hf₁.2 hp₂t hf₂.1.1
    exact hp₁₂ (by fin_cases i <;> exact hi.symm)
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    have hdot : dotProduct u (gradPoly F v) = 0 := by
      rwa [← coeff_restrictToLine_one_pred hF (by decide : 1 ≤ 3) u v]
    have hp₁t : p₁ ∈ dualLine (tangentLine F p₂ hf₂.1) := by
      rw [tangentLine_def, mem_dualLine_mk_iff, dotProduct_comm]; exact hdot
    obtain ⟨i, hi⟩ := mem_curveZeroLocus_eq_of_isLineIntersections hF hf₂.2 hp₁t hf₁.1.1
    exact hp₁₂ (by fin_cases i <;> exact hi)
  have hli : LinearIndependent K ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]
    intro t ht; apply huv; rw [eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨t, ht⟩
  have hqne : (-b) • u + a • v ≠ 0 := fun h0 ↦
    ha_ne (Fintype.linearIndependent_iff.mp hli ![-b, a] (by simpa [Fin.sum_univ_two] using h0) 1)
  let q := Projectivization.mk K ((-b) • u + a • v) hqne
  have hq1 : q ≠ p₁ := fun h ↦ by
    conv_rhs at h => rw [← p₁.mk_rep]
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
    have h0 : (-b - t) • u + a • v = 0 := by
      have ht' : (-b) • u + a • v = t • u := ht.symm
      rw [sub_smul, sub_add_eq_add_sub, ht', sub_self]
    exact ha_ne (Fintype.linearIndependent_iff.mp hli ![-b - t, a]
      (by simpa [Fin.sum_univ_two] using h0) 1)
  have hq2 : q ≠ p₂ := fun h ↦ by
    conv_rhs at h => rw [← p₂.mk_rep]
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
    have h0 : (-b) • u + (a - t) • v = 0 := by
      have ht' : (-b) • u + a • v = t • v := ht.symm
      rw [sub_smul, ← add_sub_assoc, ht', sub_self]
    exact hb_ne (neg_eq_zero.mp (Fintype.linearIndependent_iff.mp hli ![-b, a - t]
      (by simpa [Fin.sum_univ_two] using h0) 0))
  have hql : q ∈ dualLine (joinLine hp₁₂) := by
    have hu_sub : u ∈ (dualLine (joinLine hp₁₂)).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ hu).mpr
        (by simpa [u, Projectivization.mk_rep] using left_mem_dualLine_joinLine hp₁₂)
    have hv_sub : v ∈ (dualLine (joinLine hp₁₂)).submodule :=
      (Projectivization.Subspace.mem_submodule_iff _ hv).mpr
        (by simpa [v, Projectivization.mk_rep] using right_mem_dualLine_joinLine hp₁₂)
    exact (Projectivization.Subspace.mem_submodule_iff _ hqne).mp
      ((dualLine _).submodule.add_mem ((dualLine _).submodule.smul_mem _ hu_sub)
        ((dualLine _).submodule.smul_mem _ hv_sub))
  refine ⟨q, hq1, hq2, ?_, ?_⟩
  · refine isLineIntersections_iff_exists_basis.mpr
      ⟨fun i ↦ by fin_cases i <;>
          [exact left_mem_dualLine_joinLine hp₁₂; exact right_mem_dualLine_joinLine hp₁₂;
            exact hql],
        u, v, hu, hv, huv, hl, -1, ![1, 0, -b], ![0, 1, a],
        fun i ↦ by fin_cases i <;> [simpa using hu; simpa using hv; exact hqne],
        neg_ne_zero.mpr one_ne_zero,
        fun i ↦ by fin_cases i <;> simp [u, v, Projectivization.mk_rep, q], ?_⟩
    rw [hPeq, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_zero, zero_mul,
      map_one, one_mul, zero_sub, sub_zero, map_neg]; ring
  · intro q' hq'
    obtain ⟨c', α', β', hne', _, hpeq', hfac'⟩ := hq'.2 u v hu hv huv hl
    have hβ0 : β' 0 = 0 := by
      have heq : p₁ = Projectivization.mk K (α' 0 • u + β' 0 • v) (hne' 0) := hpeq' 0
      conv_lhs at heq => rw [← p₁.mk_rep]
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
      have ht' : t • (α' 0 • u + β' 0 • v) = u := ht
      have ht_ne : t ≠ 0 := fun h0 ↦ hu (by rw [← ht', h0, zero_smul])
      have h0 : (t * α' 0 - 1) • u + (t * β' 0) • v = 0 := by
        rw [smul_add, smul_smul, smul_smul] at ht'
        rw [sub_smul, one_smul, sub_add_eq_add_sub, ht', sub_self]
      have hcf := Fintype.linearIndependent_iff.mp hli ![t * α' 0 - 1, t * β' 0]
        (by simpa [Fin.sum_univ_two] using h0) 1
      exact (mul_eq_zero.mp hcf).resolve_left ht_ne
    have hα1 : α' 1 = 0 := by
      have heq : p₂ = Projectivization.mk K (α' 1 • u + β' 1 • v) (hne' 1) := hpeq' 1
      conv_lhs at heq => rw [← p₂.mk_rep]
      obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
      have ht' : t • (α' 1 • u + β' 1 • v) = v := ht
      have ht_ne : t ≠ 0 := fun h0 ↦ hv (by rw [← ht', h0, zero_smul])
      have h0 : (t * α' 1) • u + (t * β' 1 - 1) • v = 0 := by
        rw [smul_add, smul_smul, smul_smul] at ht'
        rw [sub_smul, one_smul, ← add_sub_assoc, ht', sub_self]
      have hcf := Fintype.linearIndependent_iff.mp hli ![t * α' 1, t * β' 1 - 1]
        (by simpa [Fin.sum_univ_two] using h0) 0
      exact (mul_eq_zero.mp hcf).resolve_left ht_ne
    have hlin : MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C b * MvPolynomial.X 1
        = MvPolynomial.C (-(c' * α' 0 * β' 1)) * (MvPolynomial.C (β' 2) * MvPolynomial.X 0 -
            MvPolynomial.C (α' 2) * MvPolynomial.X 1) := by
      refine mul_left_cancel₀
        (mul_ne_zero (MvPolynomial.X_ne_zero (0 : Fin 2)) (MvPolynomial.X_ne_zero (1 : Fin 2))) ?_
      rw [← hPeq, hfac', Fin.prod_univ_three]
      simp only [hβ0, hα1, map_zero, zero_mul, zero_sub, sub_zero, map_mul, map_neg]; ring
    have ha_eq : a = -(c' * α' 0 * β' 1) * β' 2 := by
      simpa using congrArg (MvPolynomial.eval ![1, 0]) hlin
    have hb_eq : b = -(-(c' * α' 0 * β' 1) * α' 2) := by
      simpa [mul_neg] using congrArg (MvPolynomial.eval ![0, 1]) hlin
    have hq'_eq : q' = Projectivization.mk K (α' 2 • u + β' 2 • v) (hne' 2) := hpeq' 2
    rw [hq'_eq, eq_comm, Projectivization.mk_eq_mk_iff']
    exact ⟨-(c' * α' 0 * β' 1), by
      rw [smul_add, smul_smul, smul_smul, ha_eq, hb_eq, neg_neg]⟩

private lemma isNonsingularPoint_third_of_isLineIntersections {F : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous 3) {p₁ p₂ p₃ : ℙ K (Fin 3 → K)} (hp₁₂ : p₁ ≠ p₂)
    (hi : IsLineIntersections (joinLine hp₁₂) F ![p₁, p₂, p₃])
    (hp₃₁ : p₃ ≠ p₁) (hp₃₂ : p₃ ≠ p₂) : IsNonsingularPoint F p₃ := by
  refine ⟨hi.mem_curveZeroLocus hF 2, fun hgrad0 ↦ ?_⟩
  let u := p₃.rep; let v := p₁.rep
  have hu : u ≠ 0 := p₃.rep_ne_zero; have hv : v ≠ 0 := p₁.rep_ne_zero
  have huv : Projectivization.mk K u hu ≠ Projectivization.mk K v hv := by
    simpa [u, v, Projectivization.mk_rep] using hp₃₁
  have hl : joinLine hp₁₂ = joinLine huv := eq_joinLine_of_mem huv
    (by simpa [u, Projectivization.mk_rep] using hi.1 2)
    (by simpa [v, Projectivization.mk_rep] using left_mem_dualLine_joinLine hp₁₂)
  have h30 : (restrictToLine u v F).coeff (Finsupp.single 0 3) = 0 := by
    rw [coeff_X0_pow_restrictToLine hF]
    exact (mem_curveZeroLocus_iff_eval_rep hF).mp (hi.mem_curveZeroLocus hF 2)
  have h21 : (restrictToLine u v F).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = 0 := by
    rw [coeff_restrictToLine_pred_one hF (by decide : 1 ≤ 3) u v, hgrad0, dotProduct_zero]
  have hvan := finTwo_deg3_of_vanish (isHomogeneous_restrictToLine (u := u) (v := v) hF) h30 h21
  obtain ⟨c, α, β, hne, hc, hpeq, hfac⟩ := hi.2 u v hu hv huv hl
  have hli : LinearIndependent K ![u, v] := by
    rw [LinearIndependent.pair_iff' hu]
    intro t ht; apply huv; rw [eq_comm, Projectivization.mk_eq_mk_iff']; exact ⟨t, ht⟩
  have hβ2 : β 2 = 0 := by
    have heq : p₃ = Projectivization.mk K (α 2 • u + β 2 • v) (hne 2) := hpeq 2
    conv_lhs at heq => rw [← p₃.mk_rep]
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp heq
    have ht' : t • (α 2 • u + β 2 • v) = u := ht
    have ht_ne : t ≠ 0 := fun h0 ↦ hu (by rw [← ht', h0, zero_smul])
    have h0 : (t * α 2 - 1) • u + (t * β 2) • v = 0 := by
      rw [smul_add, smul_smul, smul_smul] at ht'
      rw [sub_smul, one_smul, sub_add_eq_add_sub, ht', sub_self]
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hli ![t * α 2 - 1, t * β 2]
      (by simpa [Fin.sum_univ_two] using h0) 1)).resolve_left ht_ne
  have hα2 : α 2 ≠ 0 := fun h0 ↦ hne 2 (by simp [h0, hβ2])
  have hβ0 : β 0 ≠ 0 := fun h0 ↦ hp₃₁.symm <| by
    have heq : p₁ = Projectivization.mk K (α 0 • u + β 0 • v) (hne 0) := hpeq 0
    rw [heq, ← p₃.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨α 0, by simp [u, h0]⟩
  have hβ1 : β 1 ≠ 0 := fun h0 ↦ hp₃₂.symm <| by
    have heq : p₂ = Projectivization.mk K (α 1 • u + β 1 • v) (hne 1) := hpeq 1
    rw [heq, ← p₃.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨α 1, by simp [u, h0]⟩
  have heval := congrArg (fun P ↦ MvPolynomial.eval ![1, 0] (MvPolynomial.pderiv (1 : Fin 2) P))
    (hvan.symm.trans hfac)
  rw [Fin.prod_univ_three] at heval
  simp only [hβ2, map_zero, map_one, zero_mul, zero_sub, map_add, map_mul, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, map_sub, map_neg,
    map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
    Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] at heval
  have hprod0 : c * β 0 * β 1 * α 2 = 0 := by linear_combination heval
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc hβ0) hβ1) hα2 hprod0

/-- Unconditional third-flex theorem over any field `K`: if the line joining two distinct flexes
`p₁, p₂` of a cubic `F` meets `F` at `![p₁, p₂, p₃]`, then `p₃` is also a flex of `F`. -/
theorem third_intersection_isCubicFlex_of_two_flexes {F : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous 3) {p₁ p₂ p₃ : ℙ K (Fin 3 → K)} (hp₁₂ : p₁ ≠ p₂)
    (hf₁ : IsCubicFlex F p₁) (hf₂ : IsCubicFlex F p₂)
    (hi : IsLineIntersections (joinLine hp₁₂) F ![p₁, p₂, p₃]) :
    IsCubicFlex F p₃ := by
  obtain ⟨q, hq1, hq2, _, huniq⟩ := exists_third_intersection_of_two_flexes hF hp₁₂ hf₁ hf₂
  have hp₃_eq : p₃ = q := huniq p₃ hi
  have hp₃₁ : p₃ ≠ p₁ := hp₃_eq ▸ hq1
  have hp₃₂ : p₃ ≠ p₂ := hp₃_eq ▸ hq2
  have hp₃ : IsNonsingularPoint F p₃ :=
    isNonsingularPoint_third_of_isLineIntersections hF hp₁₂ hi hp₃₁ hp₃₂
  have hnl₃ : ¬ IsLineComponent (tangentLine F p₃ hp₃) F :=
    not_isLineComponent_of_isCubicFlex hF hf₁ (tangentLine F p₃ hp₃)
  obtain ⟨q₃, hq₃_int, _⟩ := existsUnique_cubic_tangent_intersections hF hp₃ hnl₃
  have hres₃ : IsTangentResidual F p₃ q₃ := ⟨hp₃, hq₃_int⟩
  have hcol123 : Projectivization.IsCollinear ({p₁, p₂, p₃} : Set (ℙ K (Fin 3 → K))) :=
    (mem_dualLine_joinLine_iff_isCollinear hp₁₂).mp (hi.1 2)
  have hcolq : Projectivization.IsCollinear ({p₁, p₂, q₃} : Set (ℙ K (Fin 3 → K))) :=
    cubic_tangent_residuals_collinear hF hcol123 hp₁₂ hp₃₂.symm hp₃₁.symm hf₁ hf₂ hres₃
  have hq₃l : q₃ ∈ dualLine (joinLine hp₁₂) :=
    (mem_dualLine_joinLine_iff_isCollinear hp₁₂).mpr hcolq
  have htl_ne : tangentLine F p₃ hp₃ ≠ joinLine hp₁₂ :=
    tangentLine_ne_of_three_distinct_collinear hF (hi.1 0) (hi.1 1)
      hf₁.1.1 hf₂.1.1 hp₃₁ hp₁₂ hp₃₂ hres₃
  have hq₃_eq : q₃ = p₃ :=
    (eq_meetPoint_of_mem htl_ne (hres₃.mem_tangentLine hp₃) hq₃l).trans
      (eq_meetPoint_of_mem htl_ne (mem_dualLine_tangentLine hF hp₃) (hi.1 2)).symm
  rw [isCubicFlex_iff]; exact hq₃_eq ▸ hres₃

/-- Over any field `K`, the line joining two distinct flexes `p₁, p₂` of a cubic `F` passes
through a unique third distinct flex `p₃` of `F`. -/
theorem existsUnique_third_flex_on_line_joining_two_flexes {F : MvPolynomial (Fin 3) K}
    (hF : F.IsHomogeneous 3) {p₁ p₂ : ℙ K (Fin 3 → K)} (hp₁₂ : p₁ ≠ p₂)
    (hf₁ : IsCubicFlex F p₁) (hf₂ : IsCubicFlex F p₂) :
    ∃! p₃ : ℙ K (Fin 3 → K),
      p₃ ≠ p₁ ∧ p₃ ≠ p₂ ∧ IsLineIntersections (joinLine hp₁₂) F ![p₁, p₂, p₃] ∧
        IsCubicFlex F p₃ := by
  obtain ⟨p₃, hp₃₁, hp₃₂, hi, huniq⟩ := exists_third_intersection_of_two_flexes hF hp₁₂ hf₁ hf₂
  exact ⟨p₃, ⟨hp₃₁, hp₃₂, hi, third_intersection_isCubicFlex_of_two_flexes hF hp₁₂ hf₁ hf₂ hi⟩,
    fun q ⟨_, _, hqi, _⟩ ↦ huniq q hqi⟩

private lemma flex_ne_tangent_meet {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3)
    {p q : ℙ K (Fin 3 → K)} (hp : IsCubicFlex F p) (hq : IsCubicFlex F q)
    {a b : ℙ K (Fin 3 → K)} (hab : a ≠ b)
    (htne : tangentLine F p hp.1 ≠ tangentLine F q hq.1)
    (hside : a = tangentLine F q hq.1 ∨ b = tangentLine F q hq.1) :
    p ≠ meetPoint hab := by
  intro heq
  have hp_mem : p ∈ dualLine (tangentLine F q hq.1) := by
    rcases hside with rfl | rfl
    · exact heq ▸ meetPoint_mem_left hab
    · exact heq ▸ meetPoint_mem_right hab
  obtain ⟨i, hi⟩ := mem_curveZeroLocus_eq_of_isLineIntersections hF hq.2 hp_mem hp.1.1
  have hpq : p = q := by fin_cases i <;> exact hi
  subst hpq
  exact htne rfl

/-- Over `ℝ`, any three flexes of a cubic whose flex tangents form a non-concurrent triangle are
collinear. -/
theorem real_three_flexes_collinear {F : MvPolynomial (Fin 3) ℝ} (hF : F.IsHomogeneous 3)
    {p₁ p₂ p₃ : ℙ ℝ (Fin 3 → ℝ)} (hf₁ : IsCubicFlex F p₁) (hf₂ : IsCubicFlex F p₂)
    (hf₃ : IsCubicFlex F p₃)
    (hnc : ¬ IsConcurrent ({tangentLine F p₁ hf₁.1, tangentLine F p₂ hf₂.1,
      tangentLine F p₃ hf₃.1} : Set (ℙ ℝ (Fin 3 → ℝ)))) :
    Projectivization.IsCollinear ({p₁, p₂, p₃} : Set (ℙ ℝ (Fin 3 → ℝ))) := by
  have hne := pairwise_ne_of_not_isConcurrent hnc
  have hp₁u : p₁ ≠ meetPoint hne.2.2 :=
    flex_ne_tangent_meet hF hf₁ hf₃ hne.2.2 hne.2.2.symm (Or.inl rfl)
  have hp₁v : p₁ ≠ meetPoint hne.1 :=
    flex_ne_tangent_meet hF hf₁ hf₂ hne.1 hne.1 (Or.inr rfl)
  have hp₂v : p₂ ≠ meetPoint hne.1 :=
    flex_ne_tangent_meet hF hf₂ hf₁ hne.1 hne.1.symm (Or.inl rfl)
  have hp₂w : p₂ ≠ meetPoint hne.2.1 :=
    flex_ne_tangent_meet hF hf₂ hf₃ hne.2.1 hne.2.1 (Or.inr rfl)
  have hp₃u : p₃ ≠ meetPoint hne.2.2 :=
    flex_ne_tangent_meet hF hf₃ hf₁ hne.2.2 hne.2.2 (Or.inr rfl)
  obtain ⟨hu_not, hv_not, hw_not⟩ := triangle_vertices_notMem_curve hnc hF hf₁.2 hf₂.2
    (fun i ↦ by fin_cases i <;> exact hp₁u) (fun i ↦ by fin_cases i <;> exact hp₁v)
    (fun i ↦ by fin_cases i <;> exact hp₂v) (fun i ↦ by fin_cases i <;> exact hp₂w)
  have hchar := cubic_characteristicNumber_eq_neg_one hnc hF hu_not hv_not hw_not hf₁.2 hf₂.2 hf₃.2
  rw [characteristicNumber_def, triangleCharacteristicProduct_def] at hchar
  dsimp only at hchar
  simp only [characteristicRatio_def, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hchar
  have hmem : ∀ p : ℙ ℝ (Fin 3 → ℝ), p.rep ∈ p.submodule := fun p ↦ by
    rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
  have hprod : coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep p₁ *
      coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep p₂ *
      coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep p₃ = -1 := by
    set x : ℝ := coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep p₁ *
      coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep p₂ *
      coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep p₃
    have hfac : (x + 1) * (x ^ 2 - x + 1) = 0 := by linear_combination hchar
    have hpos : 0 < x ^ 2 - x + 1 := by nlinarith [sq_nonneg (x - 1 / 2)]
    linarith [(mul_eq_zero.mp hfac).resolve_right hpos.ne']
  exact (isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one hnc
    (Projectivization.rep_ne_zero _) (Projectivization.rep_ne_zero _)
    (Projectivization.rep_ne_zero _) (hmem _) (hmem _) (hmem _)
    (mem_dualLine_tangentLine hF hf₁.1) (mem_dualLine_tangentLine hF hf₂.1)
    (mem_dualLine_tangentLine hF hf₃.1) hp₁v hp₂w hp₃u).mpr hprod

end CubicFlexes

section CubicTangentConic

variable {K : Type*} [Field K]

/-- Characteristic-number proof that if a conic `Q` is tangent to a cubic `F` at three points whose
common tangents are non-concurrent, not components of `Q`, and whose triangle vertices are avoided
by the tangency points and tangent residuals, then the three residuals are collinear. -/
theorem cubic_tangent_residuals_collinear_of_tangent_conic_via_characteristicNumber
    {F Q : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3) (hQ : Q.IsHomogeneous 2)
    {p₁ p₂ p₃ q₁ q₂ q₃ : ℙ K (Fin 3 → K)}
    (hp₁ : IsNonsingularPoint F p₁) (hp₂ : IsNonsingularPoint F p₂)
    (hp₃ : IsNonsingularPoint F p₃)
    (htan₁ : AreCurvesTangentAt F Q p₁) (htan₂ : AreCurvesTangentAt F Q p₂)
    (htan₃ : AreCurvesTangentAt F Q p₃)
    (hres₁ : IsTangentResidual F p₁ q₁) (hres₂ : IsTangentResidual F p₂ q₂)
    (hres₃ : IsTangentResidual F p₃ q₃)
    (hnc : ¬ IsConcurrent ({tangentLine F p₁ hp₁, tangentLine F p₂ hp₂,
      tangentLine F p₃ hp₃} : Set (ℙ K (Fin 3 → K))))
    (hnl₁ : ¬ IsLineComponent (tangentLine F p₁ hp₁) Q)
    (hnl₂ : ¬ IsLineComponent (tangentLine F p₂ hp₂) Q)
    (hnl₃ : ¬ IsLineComponent (tangentLine F p₃ hp₃) Q)
    (hp₁u : p₁ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hp₁v : p₁ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hq₁u : q₁ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2)
    (hq₁v : q₁ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hp₂v : p₂ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hp₂w : p₂ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hq₂v : q₂ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).1)
    (hq₂w : q₂ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1)
    (hq₃u : q₃ ≠ meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2) :
    Projectivization.IsCollinear ({q₁, q₂, q₃} : Set (ℙ K (Fin 3 → K))) := by
  obtain ⟨_, hQ₁, ht₁⟩ := htan₁; obtain ⟨_, hQ₂, ht₂⟩ := htan₂; obtain ⟨_, hQ₃, ht₃⟩ := htan₃
  have hiQ₁ : IsLineIntersections (tangentLine F p₁ hp₁) Q ![p₁, p₁] :=
    ht₁.symm ▸ conic_tangent_isLineIntersections hQ hQ₁ (ht₁ ▸ hnl₁)
  have hiQ₂ : IsLineIntersections (tangentLine F p₂ hp₂) Q ![p₂, p₂] :=
    ht₂.symm ▸ conic_tangent_isLineIntersections hQ hQ₂ (ht₂ ▸ hnl₂)
  have hiQ₃ : IsLineIntersections (tangentLine F p₃ hp₃) Q ![p₃, p₃] :=
    ht₃.symm ▸ conic_tangent_isLineIntersections hQ hQ₃ (ht₃ ▸ hnl₃)
  obtain ⟨huQ, hvQ, hwQ⟩ := triangle_vertices_notMem_curve hnc hQ hiQ₁ hiQ₂
    (fun i ↦ by fin_cases i <;> exact hp₁u) (fun i ↦ by fin_cases i <;> exact hp₁v)
    (fun i ↦ by fin_cases i <;> exact hp₂v) (fun i ↦ by fin_cases i <;> exact hp₂w)
  obtain ⟨huF, hvF, hwF⟩ := triangle_vertices_notMem_curve hnc hF hres₁.2 hres₂.2
    (fun i ↦ by fin_cases i <;> [exact hp₁u; exact hp₁u; exact hq₁u])
    (fun i ↦ by fin_cases i <;> [exact hp₁v; exact hp₁v; exact hq₁v])
    (fun i ↦ by fin_cases i <;> [exact hp₂v; exact hp₂v; exact hq₂v])
    (fun i ↦ by fin_cases i <;> [exact hp₂w; exact hp₂w; exact hq₂w])
  have hconic := conic_characteristicNumber_eq_one hnc hQ huQ hvQ hwQ hiQ₁ hiQ₂ hiQ₃
  have hcubic := cubic_characteristicNumber_eq_neg_one hnc hF huF hvF hwF hres₁.2 hres₂.2 hres₃.2
  rw [characteristicNumber_def, triangleCharacteristicProduct_def] at hconic hcubic
  dsimp only at hconic hcubic
  simp only [characteristicRatio_def, Fin.prod_univ_two, Fin.prod_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hconic hcubic
  have hmem : ∀ p : ℙ K (Fin 3 → K), p.rep ∈ p.submodule := fun p ↦ by
    rw [Projectivization.submodule_eq]; exact Submodule.mem_span_singleton_self _
  have hqr : coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep q₁ *
      coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep q₂ *
      coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep
        (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep q₃ = -1 := by
    set s₁ := coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep
      (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep q₁
    set s₂ := coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).1).rep
      (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep q₂
    set s₃ := coordRatio (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.1).rep
      (meetPoint (pairwise_ne_of_not_isConcurrent hnc).2.2).rep q₃
    linear_combination hcubic - (s₁ * s₂ * s₃) * hconic
  exact (isCollinear_on_triangle_iff_coordRatio_mul_eq_neg_one hnc
    (Projectivization.rep_ne_zero _) (Projectivization.rep_ne_zero _)
    (Projectivization.rep_ne_zero _) (hmem _) (hmem _) (hmem _)
    (hres₁.mem_tangentLine hp₁) (hres₂.mem_tangentLine hp₂) (hres₃.mem_tangentLine hp₃)
    hq₁v hq₂w hq₃u).mpr hqr

private lemma finThree_homog_deg {P : MvPolynomial (Fin 3) K} {n : ℕ}
    (hP : P.IsHomogeneous n) {s : Fin 3 →₀ ℕ} (hs : s ∈ P.support) : s 0 + s 1 + s 2 = n := by
  have hd := hP (MvPolynomial.mem_support_iff.mp hs)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three] at hd
  simpa using hd

private lemma finThree_monomial_mul {a b : Fin 3} (c : K) :
    MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) c =
      MvPolynomial.C c * (MvPolynomial.X a * MvPolynomial.X b) := by
  rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.C_mul_monomial, mul_one, mul_one]

private lemma homog_deg2_vanish_coord {Q : MvPolynomial (Fin 3) K} (hQ : Q.IsHomogeneous 2)
    (h0 : MvPolynomial.eval (Pi.single 0 1) Q = 0) (h1 : MvPolynomial.eval (Pi.single 1 1) Q = 0)
    (h2 : MvPolynomial.eval (Pi.single 2 1) Q = 0) :
    ∃ α β γ : K, Q = MvPolynomial.C α * (MvPolynomial.X 1 * MvPolynomial.X 2) +
      MvPolynomial.C β * (MvPolynomial.X 2 * MvPolynomial.X 0) +
      MvPolynomial.C γ * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
  classical
  let s12 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
  let s20 : Fin 3 →₀ ℕ := Finsupp.single 2 1 + Finsupp.single 0 1
  let s01 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hsub : Q.support ⊆ {s12, s20, s01} := fun s hs ↦ by
    have hdeg := finThree_homog_deg hQ hs
    have hc : ∀ i : Fin 3, s ≠ Finsupp.single i 2 := fun i heq ↦ by
      have hv := MvPolynomial.mem_support_iff.mp hs
      rw [heq, hQ.coeff_single_eq_eval i] at hv
      fin_cases i <;> exact hv (by assumption)
    have hlt : ∀ i : Fin 3, s i ≤ 1 := fun i ↦ by
      by_contra h; push Not at h
      fin_cases i
      · change 1 < s 0 at h; exact hc 0 (by ext j; fin_cases j <;> simp <;> omega)
      · change 1 < s 1 at h; exact hc 1 (by ext j; fin_cases j <;> simp <;> omega)
      · change 1 < s 2 at h; exact hc 2 (by ext j; fin_cases j <;> simp <;> omega)
    have h0' := hlt 0; have h1' := hlt 1; have h2' := hlt 2
    by_cases hs0 : s 0 = 0
    · exact Finset.mem_insert.mpr (Or.inl (by
        ext j; fin_cases j <;> simp [s12, hs0] <;> omega))
    · by_cases hs1 : s 1 = 0
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (by
          ext j; fin_cases j <;> simp [s20, hs1] <;> omega)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (by
          ext j; fin_cases j <;> simp [s01] <;> omega)))
  have h12_20 : s12 ≠ s20 := fun h ↦ by have := DFunLike.congr_fun h 0; simp [s12, s20] at this
  have h12_01 : s12 ≠ s01 := fun h ↦ by have := DFunLike.congr_fun h 0; simp [s12, s01] at this
  have h20_01 : s20 ≠ s01 := fun h ↦ by have := DFunLike.congr_fun h 1; simp [s20, s01] at this
  refine ⟨Q.coeff s12, Q.coeff s20, Q.coeff s01, ?_⟩
  conv_lhs => rw [Q.as_sum]
  rw [Finset.sum_subset hsub (fun s _ hns ↦ by simp [MvPolynomial.notMem_support_iff.mp hns]),
    Finset.sum_insert (by simp [h12_20, h12_01]), Finset.sum_pair h20_01,
    finThree_monomial_mul, finThree_monomial_mul, finThree_monomial_mul]; ring

private lemma cubic_not_bitangent_pair {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3)
    {p q : ℙ K (Fin 3 → K)} (hpq : p ≠ q) {r : ℙ K (Fin 3 → K)}
    (hres : IsTangentResidual F p r) (hq : IsNonsingularPoint F q)
    (htp : tangentLine F p hres.1 = joinLine hpq) (htq : tangentLine F q hq = joinLine hpq) :
    False := by
  have h30 : (restrictToLine p.rep q.rep F).coeff (Finsupp.single 0 3) = 0 := by
    rw [coeff_X0_pow_restrictToLine hF, (mem_curveZeroLocus_iff_eval_rep hF).mp hres.1.1]
  have h03 : (restrictToLine p.rep q.rep F).coeff (Finsupp.single 1 3) = 0 := by
    rw [coeff_X1_pow_restrictToLine hF, (mem_curveZeroLocus_iff_eval_rep hF).mp hq.1]
  have h21 :
      (restrictToLine p.rep q.rep F).coeff (Finsupp.single 0 2 + Finsupp.single 1 1) = 0 := by
    rw [coeff_restrictToLine_pred_one hF (by decide : 1 ≤ 3), dotProduct_comm]
    have hqm : q ∈ dualLine (tangentLine F p hres.1) := htp.symm ▸ right_mem_dualLine_joinLine hpq
    rw [tangentLine_def, mem_dualLine_mk_iff] at hqm; exact hqm
  have h12 :
      (restrictToLine p.rep q.rep F).coeff (Finsupp.single 0 1 + Finsupp.single 1 2) = 0 := by
    rw [coeff_restrictToLine_one_pred hF (by decide : 1 ≤ 3), dotProduct_comm]
    have hpm : p ∈ dualLine (tangentLine F q hq) := htq.symm ▸ left_mem_dualLine_joinLine hpq
    rw [tangentLine_def, mem_dualLine_mk_iff] at hpm; exact hpm
  have hP0 : restrictToLine p.rep q.rep F = 0 := by
    rw [finTwo_deg3_of_vanish (isHomogeneous_restrictToLine hF) h30 h21, h12, h03]; simp
  have hpq' : Projectivization.mk K p.rep p.rep_ne_zero ≠
      Projectivization.mk K q.rep q.rep_ne_zero := by simpa [Projectivization.mk_rep] using hpq
  have hjl : joinLine hpq' = joinLine hpq := eq_joinLine_of_mem hpq
    (by simpa [Projectivization.mk_rep] using left_mem_dualLine_joinLine hpq')
    (by simpa [Projectivization.mk_rep] using right_mem_dualLine_joinLine hpq')
  exact hres.not_isLineComponent hres.1
    (htp.trans hjl.symm ▸ (restrictToLine_eq_zero_iff_isLineComponent p.rep_ne_zero q.rep_ne_zero
      hpq' F).mp hP0)

private lemma det_inv_ne_zero {M : Matrix (Fin 3) (Fin 3) K} (hM : M.det ≠ 0) : M⁻¹.det ≠ 0 := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hM

private lemma pi_single_one_ne_zero (i : Fin 3) :
    (Pi.single i (1 : K) : Fin 3 → K) ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h i)

private lemma coordPoint_ne {i j : Fin 3} (hij : i ≠ j) :
    coordPoint (K := K) i ≠ coordPoint j := fun h ↦ by
  rw [coordPoint_def, coordPoint_def, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have h0 := congrFun hc i; simp [Pi.single_eq_of_ne hij] at h0

private lemma joinLine_coordPoints {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    joinLine (coordPoint_ne (K := K) hij) = coordPoint k :=
  (eq_joinLine_of_mem (coordPoint_ne hij)
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [hik.symm]))
    ((mk_mem_dualLine_mk_iff _ _).mpr (by simp [hjk.symm]))).symm

private lemma tangentLine_coordPoint {G : MvPolynomial (Fin 3) K} {n : ℕ}
    (hG : G.IsHomogeneous n) (hn : 1 ≤ n) (i : Fin 3)
    (hpi : IsNonsingularPoint G (coordPoint i)) :
    tangentLine G (coordPoint i) hpi =
      Projectivization.mk K (gradPoly G (Pi.single i 1))
        ((isNonsingularPoint_mk_iff hG hn (pi_single_one_ne_zero (K := K) i)).mp
          (coordPoint_def (K := K) i ▸ hpi)).2 := by
  have hpi' : IsNonsingularPoint G
      (Projectivization.mk K (Pi.single i 1) (pi_single_one_ne_zero (K := K) i)) :=
    coordPoint_def (K := K) i ▸ hpi
  simpa only [coordPoint_def] using tangentLine_mk hG hn (pi_single_one_ne_zero (K := K) i) hpi'

private lemma homog_deg3_coord_tangent {F : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3)
    (h0 : MvPolynomial.eval (Pi.single 0 1) F = 0) (h1 : MvPolynomial.eval (Pi.single 1 1) F = 0)
    (h2 : MvPolynomial.eval (Pi.single 2 1) F = 0)
    (hg0 : gradPoly F (Pi.single 0 1) 1 = gradPoly F (Pi.single 0 1) 2)
    (hg1 : gradPoly F (Pi.single 1 1) 2 = gradPoly F (Pi.single 1 1) 0)
    (hg2 : gradPoly F (Pi.single 2 1) 0 = gradPoly F (Pi.single 2 1) 1) :
    ∃ a b c d : K,
      F = MvPolynomial.C a * (MvPolynomial.X 0 ^ 2 * (MvPolynomial.X 1 + MvPolynomial.X 2)) +
        MvPolynomial.C b * (MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 2 + MvPolynomial.X 0)) +
        MvPolynomial.C c * (MvPolynomial.X 2 ^ 2 * (MvPolynomial.X 0 + MvPolynomial.X 1)) +
        MvPolynomial.C d * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := by
  classical
  let s210 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  let s201 : Fin 3 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 2 1
  let s120 : Fin 3 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 0 1
  let s021 : Fin 3 →₀ ℕ := Finsupp.single 1 2 + Finsupp.single 2 1
  let s102 : Fin 3 →₀ ℕ := Finsupp.single 2 2 + Finsupp.single 0 1
  let s012 : Fin 3 →₀ ℕ := Finsupp.single 2 2 + Finsupp.single 1 1
  let s111 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1
  let S : Finset (Fin 3 →₀ ℕ) := {s210, s201, s120, s021, s102, s012, s111}
  have hsub : F.support ⊆ S := fun s hs ↦ by
    have hdeg := finThree_homog_deg hF hs
    have hc : ∀ i : Fin 3, s ≠ Finsupp.single i 3 := fun i heq ↦ by
      have hv := MvPolynomial.mem_support_iff.mp hs
      rw [heq, hF.coeff_single_eq_eval i] at hv
      fin_cases i <;> exact hv (by assumption)
    have hlt : ∀ i : Fin 3, s i ≤ 2 := fun i ↦ by
      by_contra h; push Not at h
      fin_cases i
      · change 2 < s 0 at h; exact hc 0 (by ext j; fin_cases j <;> simp <;> omega)
      · change 2 < s 1 at h; exact hc 1 (by ext j; fin_cases j <;> simp <;> omega)
      · change 2 < s 2 at h; exact hc 2 (by ext j; fin_cases j <;> simp <;> omega)
    have h0' := hlt 0; have h1' := hlt 1; have h2' := hlt 2
    have hcase : s = s210 ∨ s = s201 ∨ s = s120 ∨ s = s021 ∨ s = s102 ∨ s = s012 ∨ s = s111 := by
      have hs0 : s 0 = 0 ∨ s 0 = 1 ∨ s 0 = 2 := by omega
      have hs1 : s 1 = 0 ∨ s 1 = 1 ∨ s 1 = 2 := by omega
      rcases hs0 with a0 | a0 | a0 <;> rcases hs1 with a1 | a1 | a1
      · omega
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
          ext j; fin_cases j <;> simp [s012, a0, a1]; omega))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by
          ext j; fin_cases j <;> simp [s021, a0, a1]; omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
          ext j; fin_cases j <;> simp [s102, a0, a1]; omega)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          ext j; fin_cases j <;> simp [s111, a0, a1]; omega))))))
      · exact Or.inr (Or.inr (Or.inl (by
          ext j; fin_cases j <;> simp [s120, a0, a1]; omega)))
      · exact Or.inr (Or.inl (by
          ext j; fin_cases j <;> simp [s201, a0, a1]; omega))
      · exact Or.inl (by ext j; fin_cases j <;> simp [s210, a0, a1]; omega)
      · omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S]
  have hsum : F = MvPolynomial.C (F.coeff s210) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) +
      MvPolynomial.C (F.coeff s201) * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2) +
      MvPolynomial.C (F.coeff s120) * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 0) +
      MvPolynomial.C (F.coeff s021) * (MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) +
      MvPolynomial.C (F.coeff s102) * (MvPolynomial.X 2 ^ 2 * MvPolynomial.X 0) +
      MvPolynomial.C (F.coeff s012) * (MvPolynomial.X 2 ^ 2 * MvPolynomial.X 1) +
      MvPolynomial.C (F.coeff s111) * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := by
    have hm2 : ∀ (i j : Fin 3) (r : K),
        MvPolynomial.monomial (Finsupp.single i 2 + Finsupp.single j 1) r =
          MvPolynomial.C r * (MvPolynomial.X i ^ 2 * MvPolynomial.X j) := fun i j r ↦ by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.C_mul_monomial, mul_one, mul_one]
    have hm3 : ∀ (r : K), MvPolynomial.monomial s111 r =
        MvPolynomial.C r * (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) := fun r ↦ by
      simp only [s111, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.C_mul_monomial, mul_one]
    have hnd : ∀ x y : Fin 3 →₀ ℕ, (∃ i : Fin 3, x i ≠ y i) → x ≠ y :=
      fun _ _ ⟨i, hi⟩ h ↦ hi (DFunLike.congr_fun h i)
    have hex : ∀ P : Fin 3 → Prop, (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 := fun P ↦
      ⟨fun ⟨i, hi⟩ ↦ by
          fin_cases i
          · exact Or.inl hi
          · exact Or.inr (Or.inl hi)
          · exact Or.inr (Or.inr hi),
        fun h ↦ by
          rcases h with h | h | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩⟩
    conv_lhs => rw [F.as_sum]
    rw [Finset.sum_subset hsub (fun s _ hns ↦ by simp [MvPolynomial.notMem_support_iff.mp hns])]
    have hS : ∑ s ∈ S, MvPolynomial.monomial s (F.coeff s) =
        MvPolynomial.monomial s210 (F.coeff s210) + MvPolynomial.monomial s201 (F.coeff s201) +
        MvPolynomial.monomial s120 (F.coeff s120) + MvPolynomial.monomial s021 (F.coeff s021) +
        MvPolynomial.monomial s102 (F.coeff s102) + MvPolynomial.monomial s012 (F.coeff s012) +
        MvPolynomial.monomial s111 (F.coeff s111) := by
      dsimp only [S]
      rw [Finset.sum_insert (by simp [s210, s201, s120, s021, s102, s012, s111,
            Finsupp.ext_iff, hex]),
        Finset.sum_insert (by simp [s201, s120, s021, s102, s012, s111,
            Finsupp.ext_iff, hex]),
        Finset.sum_insert (by simp [s120, s021, s102, s012, s111,
            Finsupp.ext_iff, hex]),
        Finset.sum_insert (by simp [s021, s102, s012, s111,
            Finsupp.ext_iff, hex]),
        Finset.sum_insert (by simp [s102, s012, s111,
            Finsupp.ext_iff, hex]),
        Finset.sum_pair (hnd _ _ ⟨0, by simp [s012, s111]⟩)]; ring
    rw [hS, hm2, hm2, hm2, hm2, hm2, hm2, hm3]
  have hgp : ∀ (i j : Fin 3), i ≠ j →
      gradPoly F (Pi.single i 1) j = F.coeff (Finsupp.single i 2 + Finsupp.single j 1) := by
    intro i j hij
    have hpd := (isHomogeneous_pderiv hF (by decide : 1 ≤ 3) j).coeff_single_eq_eval i
    rw [gradPoly_apply, ← hpd, MvPolynomial.coeff_pderiv]
    simp [Finsupp.single_eq_of_ne hij.symm]
  have heq0 : F.coeff s210 = F.coeff s201 := by
    rw [← hgp 0 1 (by decide), ← hgp 0 2 (by decide)]; exact hg0
  have heq1 : F.coeff s021 = F.coeff s120 := by
    rw [← hgp 1 2 (by decide), ← hgp 1 0 (by decide)]; exact hg1
  have heq2 : F.coeff s102 = F.coeff s012 := by
    rw [← hgp 2 0 (by decide), ← hgp 2 1 (by decide)]; exact hg2
  refine ⟨F.coeff s210, F.coeff s120, F.coeff s102, F.coeff s111, ?_⟩
  conv_lhs => rw [hsum]
  rw [← heq0, heq1, ← heq2]; ring

/-- Unconditional algebraic proof over every field `K` that if a conic `Q` is tangent to a cubic
`F` at three distinct points `p₁, p₂, p₃`, then the tangent residuals `q₁, q₂, q₃` of `F` at
`p₁, p₂, p₃` are collinear. -/
theorem cubic_tangent_residuals_collinear_of_tangent_conic
    {F Q : MvPolynomial (Fin 3) K} (hF : F.IsHomogeneous 3) (hQ : Q.IsHomogeneous 2)
    {p₁ p₂ p₃ q₁ q₂ q₃ : ℙ K (Fin 3 → K)}
    (h₁₂ : p₁ ≠ p₂) (h₂₃ : p₂ ≠ p₃) (h₁₃ : p₁ ≠ p₃)
    (htan₁ : AreCurvesTangentAt F Q p₁) (htan₂ : AreCurvesTangentAt F Q p₂)
    (htan₃ : AreCurvesTangentAt F Q p₃)
    (hres₁ : IsTangentResidual F p₁ q₁) (hres₂ : IsTangentResidual F p₂ q₂)
    (hres₃ : IsTangentResidual F p₃ q₃) :
    Projectivization.IsCollinear ({q₁, q₂, q₃} : Set (ℙ K (Fin 3 → K))) := by
  by_cases hcol : Projectivization.IsCollinear ({p₁, p₂, p₃} : Set (ℙ K (Fin 3 → K)))
  · exact cubic_tangent_residuals_collinear hF hcol h₁₂ h₂₃ h₁₃ hres₁ hres₂ hres₃
  · let M : Matrix (Fin 3) (Fin 3) K := (Matrix.of ![p₁.rep, p₂.rep, p₃.rep])ᵀ
    have hM : M.det ≠ 0 := by
      rw [Matrix.det_transpose]
      exact fun hd ↦ hcol (isCollinear_triple_iff_det_eq_zero.mpr hd)
    have hMinv := det_inv_ne_zero hM
    have hM_coord : projAction M hM (coordPoint 0) = p₁ ∧ projAction M hM (coordPoint 1) = p₂ ∧
        projAction M hM (coordPoint 2) = p₃ := by
      have hcol_vec : ∀ i : Fin 3, M *ᵥ Pi.single i 1 = ![p₁.rep, p₂.rep, p₃.rep] i := fun i ↦ by
        ext j; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      refine ⟨?_, ?_, ?_⟩
      · rw [coordPoint_def, projAction_mk M hM _ (by rw [hcol_vec 0]; exact p₁.rep_ne_zero)]
        conv_rhs => rw [← p₁.mk_rep]
        exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by rw [one_smul, hcol_vec 0]; rfl⟩
      · rw [coordPoint_def, projAction_mk M hM _ (by rw [hcol_vec 1]; exact p₂.rep_ne_zero)]
        conv_rhs => rw [← p₂.mk_rep]
        exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by rw [one_smul, hcol_vec 1]; rfl⟩
      · rw [coordPoint_def, projAction_mk M hM _ (by rw [hcol_vec 2]; exact p₃.rep_ne_zero)]
        conv_rhs => rw [← p₃.mk_rep]
        exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by rw [one_smul, hcol_vec 2]; rfl⟩
    set F₁ := MvPolynomial.linearSubst M F
    set Q₁ := MvPolynomial.linearSubst M Q
    have hF₁ : F₁.IsHomogeneous 3 := hF.linearSubst M
    have hQ₁ : Q₁.IsHomogeneous 2 := hQ.linearSubst M
    let r₁ := projAction M⁻¹ hMinv q₁
    let r₂ := projAction M⁻¹ hMinv q₂
    let r₃ := projAction M⁻¹ hMinv q₃
    have htan₁' : AreCurvesTangentAt F₁ Q₁ (coordPoint 0) :=
      (areCurvesTangentAt_linearSubst_iff hM hF (by decide) hQ (by decide)).mpr
        (hM_coord.1.symm ▸ htan₁)
    have htan₂' : AreCurvesTangentAt F₁ Q₁ (coordPoint 1) :=
      (areCurvesTangentAt_linearSubst_iff hM hF (by decide) hQ (by decide)).mpr
        (hM_coord.2.1.symm ▸ htan₂)
    have htan₃' : AreCurvesTangentAt F₁ Q₁ (coordPoint 2) :=
      (areCurvesTangentAt_linearSubst_iff hM hF (by decide) hQ (by decide)).mpr
        (hM_coord.2.2.symm ▸ htan₃)
    have hres₁' : IsTangentResidual F₁ (coordPoint 0) r₁ :=
      (isTangentResidual_linearSubst_iff hM hF).mpr
        (by rw [hM_coord.1, projAction_inv_right]; exact hres₁)
    have hres₂' : IsTangentResidual F₁ (coordPoint 1) r₂ :=
      (isTangentResidual_linearSubst_iff hM hF).mpr
        (by rw [hM_coord.2.1, projAction_inv_right]; exact hres₂)
    have hres₃' : IsTangentResidual F₁ (coordPoint 2) r₃ :=
      (isTangentResidual_linearSubst_iff hM hF).mpr
        (by rw [hM_coord.2.2, projAction_inv_right]; exact hres₃)
    have ⟨_, hQ₁0, ht10⟩ := htan₁'; have ⟨_, hQ₁1, ht11⟩ := htan₂'
    have ⟨_, hQ₁2, ht12⟩ := htan₃'
    obtain ⟨α, β, γ, hQ₁eq⟩ := homog_deg2_vanish_coord hQ₁
      ((mem_curveZeroLocus_mk_iff hQ₁ _).mp hQ₁0.1)
      ((mem_curveZeroLocus_mk_iff hQ₁ _).mp hQ₁1.1)
      ((mem_curveZeroLocus_mk_iff hQ₁ _).mp hQ₁2.1)
    have hgradQ₁ : gradPoly Q₁ (Pi.single 0 1) = ![0, γ, β] ∧
        gradPoly Q₁ (Pi.single 1 1) = ![γ, 0, α] ∧
        gradPoly Q₁ (Pi.single 2 1) = ![β, α, 0] := by
      refine ⟨?_, ?_, ?_⟩ <;> (ext j; fin_cases j <;>
        simp [gradPoly_apply, hQ₁eq, MvPolynomial.pderiv_X])
    have hα : α ≠ 0 := fun hα0 ↦ by
      have hγ : γ ≠ 0 := fun hγ0 ↦ ((isNonsingularPoint_mk_iff hQ₁ (by decide) _).mp hQ₁1).2
        (by rw [hgradQ₁.2.1, hα0, hγ0]; ext i; fin_cases i <;> rfl)
      have hβ : β ≠ 0 := fun hβ0 ↦ ((isNonsingularPoint_mk_iff hQ₁ (by decide) _).mp hQ₁2).2
        (by rw [hgradQ₁.2.2, hα0, hβ0]; ext i; fin_cases i <;> rfl)
      have htg1 : tangentLine F₁ (coordPoint 1) hres₂'.1 =
          joinLine (coordPoint_ne (K := K) (by decide : (1 : Fin 3) ≠ 2)) := by
        rw [joinLine_coordPoints (k := 0) (by decide) (by decide) (by decide), ht11,
          tangentLine_coordPoint hQ₁ (by decide), coordPoint_def 0, Projectivization.mk_eq_mk_iff']
        exact ⟨γ, by rw [hgradQ₁.2.1, hα0]; ext i; fin_cases i <;> simp⟩
      have htg2 : tangentLine F₁ (coordPoint 2) hres₃'.1 =
          joinLine (coordPoint_ne (K := K) (by decide : (1 : Fin 3) ≠ 2)) := by
        rw [joinLine_coordPoints (k := 0) (by decide) (by decide) (by decide), ht12,
          tangentLine_coordPoint hQ₁ (by decide), coordPoint_def 0, Projectivization.mk_eq_mk_iff']
        exact ⟨β, by rw [hgradQ₁.2.2, hα0]; ext i; fin_cases i <;> simp⟩
      exact cubic_not_bitangent_pair hF₁ (coordPoint_ne (by decide)) hres₂' hres₃'.1 htg1 htg2
    have hβ : β ≠ 0 := fun hβ0 ↦ by
      have hγ : γ ≠ 0 := fun hγ0 ↦ ((isNonsingularPoint_mk_iff hQ₁ (by decide) _).mp hQ₁0).2
        (by rw [hgradQ₁.1, hβ0, hγ0]; ext i; fin_cases i <;> rfl)
      have htg0 : tangentLine F₁ (coordPoint 0) hres₁'.1 =
          joinLine (coordPoint_ne (K := K) (by decide : (0 : Fin 3) ≠ 2)) := by
        rw [joinLine_coordPoints (k := 1) (by decide) (by decide) (by decide), ht10,
          tangentLine_coordPoint hQ₁ (by decide), coordPoint_def 1, Projectivization.mk_eq_mk_iff']
        exact ⟨γ, by rw [hgradQ₁.1, hβ0]; ext i; fin_cases i <;> simp⟩
      have htg2 : tangentLine F₁ (coordPoint 2) hres₃'.1 =
          joinLine (coordPoint_ne (K := K) (by decide : (0 : Fin 3) ≠ 2)) := by
        rw [joinLine_coordPoints (k := 1) (by decide) (by decide) (by decide), ht12,
          tangentLine_coordPoint hQ₁ (by decide), coordPoint_def 1, Projectivization.mk_eq_mk_iff']
        exact ⟨α, by rw [hgradQ₁.2.2, hβ0]; ext i; fin_cases i <;> simp⟩
      exact cubic_not_bitangent_pair hF₁ (coordPoint_ne (by decide)) hres₁' hres₃'.1 htg0 htg2
    have hγ : γ ≠ 0 := fun hγ0 ↦ by
      have htg0 : tangentLine F₁ (coordPoint 0) hres₁'.1 =
          joinLine (coordPoint_ne (K := K) (by decide : (0 : Fin 3) ≠ 1)) := by
        rw [joinLine_coordPoints (k := 2) (by decide) (by decide) (by decide), ht10,
          tangentLine_coordPoint hQ₁ (by decide), coordPoint_def 2, Projectivization.mk_eq_mk_iff']
        exact ⟨β, by rw [hgradQ₁.1, hγ0]; ext i; fin_cases i <;> simp⟩
      have htg1 : tangentLine F₁ (coordPoint 1) hres₂'.1 =
          joinLine (coordPoint_ne (K := K) (by decide : (0 : Fin 3) ≠ 1)) := by
        rw [joinLine_coordPoints (k := 2) (by decide) (by decide) (by decide), ht11,
          tangentLine_coordPoint hQ₁ (by decide), coordPoint_def 2, Projectivization.mk_eq_mk_iff']
        exact ⟨α, by rw [hgradQ₁.2.1, hγ0]; ext i; fin_cases i <;> simp⟩
      exact cubic_not_bitangent_pair hF₁ (coordPoint_ne (by decide)) hres₁' hres₂'.1 htg0 htg1
    let D : Matrix (Fin 3) (Fin 3) K := Matrix.diagonal ![α, β, γ]
    have hD : D.det ≠ 0 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_three]; exact mul_ne_zero (mul_ne_zero hα hβ) hγ
    have hDinv := det_inv_ne_zero hD
    have hD_fix : ∀ i : Fin 3, projAction D hD (coordPoint i) = coordPoint i := fun i ↦ by
      have hdv : D *ᵥ Pi.single i 1 = ![α, β, γ] i • Pi.single i 1 := by
        ext j; by_cases hij : j = i
        · subst hij; simp [D, Matrix.mulVec_diagonal]
        · simp [D, Matrix.mulVec_diagonal, Pi.single_eq_of_ne hij]
      have hne : ![α, β, γ] i ≠ 0 := by fin_cases i <;> assumption
      have hne_vec : D *ᵥ Pi.single i 1 ≠ 0 := by
        rw [hdv]; exact smul_ne_zero hne (pi_single_one_ne_zero i)
      rw [coordPoint_def, projAction_mk D hD _ hne_vec, Projectivization.mk_eq_mk_iff']
      exact ⟨![α, β, γ] i, hdv.symm⟩
    set F₂ := MvPolynomial.linearSubst D F₁
    set Q₂ := MvPolynomial.linearSubst D Q₁
    have hF₂ : F₂.IsHomogeneous 3 := hF₁.linearSubst D
    have hQ₂ : Q₂.IsHomogeneous 2 := hQ₁.linearSubst D
    let s₁ := projAction D⁻¹ hDinv r₁
    let s₂ := projAction D⁻¹ hDinv r₂
    let s₃ := projAction D⁻¹ hDinv r₃
    have htan₁'' : AreCurvesTangentAt F₂ Q₂ (coordPoint 0) :=
      (areCurvesTangentAt_linearSubst_iff hD hF₁ (by decide) hQ₁ (by decide)).mpr
        (by rw [hD_fix 0]; exact htan₁')
    have htan₂'' : AreCurvesTangentAt F₂ Q₂ (coordPoint 1) :=
      (areCurvesTangentAt_linearSubst_iff hD hF₁ (by decide) hQ₁ (by decide)).mpr
        (by rw [hD_fix 1]; exact htan₂')
    have htan₃'' : AreCurvesTangentAt F₂ Q₂ (coordPoint 2) :=
      (areCurvesTangentAt_linearSubst_iff hD hF₁ (by decide) hQ₁ (by decide)).mpr
        (by rw [hD_fix 2]; exact htan₃')
    have hres₁'' : IsTangentResidual F₂ (coordPoint 0) s₁ :=
      (isTangentResidual_linearSubst_iff hD hF₁).mpr
        (by rw [hD_fix 0, projAction_inv_right]; exact hres₁')
    have hres₂'' : IsTangentResidual F₂ (coordPoint 1) s₂ :=
      (isTangentResidual_linearSubst_iff hD hF₁).mpr
        (by rw [hD_fix 1, projAction_inv_right]; exact hres₂')
    have hres₃'' : IsTangentResidual F₂ (coordPoint 2) s₃ :=
      (isTangentResidual_linearSubst_iff hD hF₁).mpr
        (by rw [hD_fix 2, projAction_inv_right]; exact hres₃')
    have hQ₂eq : Q₂ = MvPolynomial.C (α * β * γ) * (MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 2 * MvPolynomial.X 0 + MvPolynomial.X 0 * MvPolynomial.X 1) := by
      simp only [Q₂, hQ₁eq, map_add, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.linearSubst_X, D, Matrix.diagonal_apply, Fin.sum_univ_three]
      simp only [↓reduceIte, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, map_zero, zero_mul, add_zero, zero_add,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
      ring
    have hgradQ₂ : gradPoly Q₂ (Pi.single 0 1) = (α * β * γ) • ![0, 1, 1] ∧
        gradPoly Q₂ (Pi.single 1 1) = (α * β * γ) • ![1, 0, 1] ∧
        gradPoly Q₂ (Pi.single 2 1) = (α * β * γ) • ![1, 1, 0] := by
      refine ⟨?_, ?_, ?_⟩ <;> (ext j; fin_cases j <;>
        simp [gradPoly_apply, hQ₂eq, MvPolynomial.pderiv_X])
    have ⟨_, hQ₂0, ht20⟩ := htan₁''; have ⟨_, hQ₂1, ht21⟩ := htan₂''
    have ⟨_, hQ₂2, ht22⟩ := htan₃''
    have hg0 : gradPoly F₂ (Pi.single 0 1) 1 = gradPoly F₂ (Pi.single 0 1) 2 := by
      have ht := ht20
      rw [tangentLine_coordPoint hF₂ (by decide), tangentLine_coordPoint hQ₂ (by decide),
        Projectivization.mk_eq_mk_iff'] at ht
      obtain ⟨c, hc⟩ := ht; rw [hgradQ₂.1] at hc
      have h1 := congrFun hc 1; have h2 := congrFun hc 2; simp at h1 h2
      simpa only [gradPoly_apply] using h1.symm.trans h2
    have hg1 : gradPoly F₂ (Pi.single 1 1) 2 = gradPoly F₂ (Pi.single 1 1) 0 := by
      have ht := ht21
      rw [tangentLine_coordPoint hF₂ (by decide), tangentLine_coordPoint hQ₂ (by decide),
        Projectivization.mk_eq_mk_iff'] at ht
      obtain ⟨c, hc⟩ := ht; rw [hgradQ₂.2.1] at hc
      have h0 := congrFun hc 0; have h2 := congrFun hc 2; simp at h0 h2
      simpa only [gradPoly_apply] using h2.symm.trans h0
    have hg2 : gradPoly F₂ (Pi.single 2 1) 0 = gradPoly F₂ (Pi.single 2 1) 1 := by
      have ht := ht22
      rw [tangentLine_coordPoint hF₂ (by decide), tangentLine_coordPoint hQ₂ (by decide),
        Projectivization.mk_eq_mk_iff'] at ht
      obtain ⟨c, hc⟩ := ht; rw [hgradQ₂.2.2] at hc
      have h0 := congrFun hc 0; have h1 := congrFun hc 1; simp at h0 h1
      simpa only [gradPoly_apply] using h0.symm.trans h1
    obtain ⟨a, b, c, d, hF₂eq⟩ := homog_deg3_coord_tangent hF₂
      ((mem_curveZeroLocus_mk_iff hF₂ _).mp hres₁''.1.1)
      ((mem_curveZeroLocus_mk_iff hF₂ _).mp hres₂''.1.1)
      ((mem_curveZeroLocus_mk_iff hF₂ _).mp hres₃''.1.1) hg0 hg1 hg2
    let M_lin : MvPolynomial (Fin 3) K :=
      MvPolynomial.C (d - b - c) * MvPolynomial.X 0 +
      MvPolynomial.C (d - c - a) * MvPolynomial.X 1 +
      MvPolynomial.C (d - a - b) * MvPolynomial.X 2
    have hM_hom : M_lin.IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_C_mul_X _ 0).add
        (MvPolynomial.isHomogeneous_C_mul_X _ 1)).add (MvPolynomial.isHomogeneous_C_mul_X _ 2)
    have hF₂_id : F₂ = MvPolynomial.C (a + b + c - d) *
          ((MvPolynomial.X 1 + MvPolynomial.X 2) * (MvPolynomial.X 2 + MvPolynomial.X 0) *
            (MvPolynomial.X 0 + MvPolynomial.X 1)) +
        (MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 2 * MvPolynomial.X 0 +
          MvPolynomial.X 0 * MvPolynomial.X 1) * M_lin := by
      rw [hF₂eq]; simp only [M_lin, map_add, map_sub]; ring
    have hcol_s : Projectivization.IsCollinear ({s₁, s₂, s₃} : Set (ℙ K (Fin 3 → K))) := by
      have hv1 : (![0, 1, -1] : Fin 3 → K) ≠ 0 :=
        fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h 1)
      have hv2 : (![-1, 0, 1] : Fin 3 → K) ≠ 0 :=
        fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h 2)
      have hv3 : (![1, -1, 0] : Fin 3 → K) ≠ 0 :=
        fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa using congrFun h 0)
      have huv1 : Projectivization.mk K (Pi.single 0 1) (by intro h; simpa using congrFun h 0) ≠
          Projectivization.mk K ![0, 1, -1] hv1 := fun h ↦ by
        obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
        simpa using congrFun ht 0
      have huv2 : Projectivization.mk K (Pi.single 1 1) (by intro h; simpa using congrFun h 1) ≠
          Projectivization.mk K ![-1, 0, 1] hv2 := fun h ↦ by
        obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
        simpa using congrFun ht 1
      have huv3 : Projectivization.mk K (Pi.single 2 1) (by intro h; simpa using congrFun h 2) ≠
          Projectivization.mk K ![1, -1, 0] hv3 := fun h ↦ by
        obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
        simpa using congrFun ht 2
      have htl1 : tangentLine F₂ (coordPoint 0) hres₁''.1 = joinLine huv1 :=
        eq_joinLine_of_mem huv1
          (by rw [← coordPoint_def]; exact mem_dualLine_tangentLine hF₂ hres₁''.1) (by
          rw [ht20, tangentLine_coordPoint hQ₂ (by decide), mk_mem_dualLine_mk_iff,
            hgradQ₂.1, dotProduct, Fin.sum_univ_three]; simp)
      have htl2 : tangentLine F₂ (coordPoint 1) hres₂''.1 = joinLine huv2 :=
        eq_joinLine_of_mem huv2
          (by rw [← coordPoint_def]; exact mem_dualLine_tangentLine hF₂ hres₂''.1) (by
          rw [ht21, tangentLine_coordPoint hQ₂ (by decide), mk_mem_dualLine_mk_iff,
            hgradQ₂.2.1, dotProduct, Fin.sum_univ_three]; simp)
      have htl3 : tangentLine F₂ (coordPoint 2) hres₃''.1 = joinLine huv3 :=
        eq_joinLine_of_mem huv3
          (by rw [← coordPoint_def]; exact mem_dualLine_tangentLine hF₂ hres₃''.1) (by
          rw [ht22, tangentLine_coordPoint hQ₂ (by decide), mk_mem_dualLine_mk_iff,
            hgradQ₂.2.2, dotProduct, Fin.sum_univ_three]; simp)
      have hfac1 : restrictToLine (Pi.single 0 1) ![0, 1, -1] F₂ =
          MvPolynomial.C (-1 : K) * MvPolynomial.X 1 ^ 2 *
            restrictToLine (Pi.single 0 1) ![0, 1, -1] M_lin := by
        rw [hF₂_id, restrictToLine_def]
        simp only [map_add, map_mul, MvPolynomial.aeval_X, ← restrictToLine_def]
        simp; ring
      have hfac2 : restrictToLine (Pi.single 1 1) ![-1, 0, 1] F₂ =
          MvPolynomial.C (-1 : K) * MvPolynomial.X 1 ^ 2 *
            restrictToLine (Pi.single 1 1) ![-1, 0, 1] M_lin := by
        rw [hF₂_id, restrictToLine_def]
        simp only [map_add, map_mul, MvPolynomial.aeval_X, ← restrictToLine_def]
        simp; ring
      have hfac3 : restrictToLine (Pi.single 2 1) ![1, -1, 0] F₂ =
          MvPolynomial.C (-1 : K) * MvPolynomial.X 1 ^ 2 *
            restrictToLine (Pi.single 2 1) ![1, -1, 0] M_lin := by
        rw [hF₂_id, restrictToLine_def]
        simp only [map_add, map_mul, MvPolynomial.aeval_X, ← restrictToLine_def]
        simp; ring
      obtain ⟨hM0, hs₁M⟩ := residual_mem_curveZeroLocus_of_factor hF₂ hM_hom hres₁'' _ hv1 huv1
        (coordPoint_def 0) htl1 (neg_ne_zero.mpr one_ne_zero) hfac1
      obtain ⟨_, hs₂M⟩ := residual_mem_curveZeroLocus_of_factor hF₂ hM_hom hres₂'' _ hv2 huv2
        (coordPoint_def 1) htl2 (neg_ne_zero.mpr one_ne_zero) hfac2
      obtain ⟨_, hs₃M⟩ := residual_mem_curveZeroLocus_of_factor hF₂ hM_hom hres₃'' _ hv3 huv3
        (coordPoint_def 2) htl3 (neg_ne_zero.mpr one_ne_zero) hfac3
      obtain ⟨m, hm⟩ := curveZeroLocus_homog_one_eq_dualLine hM_hom hM0
      exact isCollinear_of_mem_dualLine (SetLike.mem_coe.mp (hm ▸ hs₁M))
        (SetLike.mem_coe.mp (hm ▸ hs₂M)) (SetLike.mem_coe.mp (hm ▸ hs₃M))
    have hcol_r : Projectivization.IsCollinear ({r₁, r₂, r₃} : Set (ℙ K (Fin 3 → K))) := by
      have h1 := (isCollinear_projAction_iff hD).mpr hcol_s
      simpa only [s₁, s₂, s₃, projAction_inv_right] using h1
    have hcol_q := (isCollinear_projAction_iff hM).mpr hcol_r
    simpa only [r₁, r₂, r₃, projAction_inv_right] using hcol_q

end CubicTangentConic

end Papers.arxiv_1201_1344

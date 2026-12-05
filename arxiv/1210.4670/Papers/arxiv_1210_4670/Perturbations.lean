module

/- Source paper attribution (adapted work):
   Creators/Authors: Shanwen Hu and Yifeng Xue.
   Title: Completeness of $n$--tuple of projections in $C^*$--algebras.
   Source: https://arxiv.org/abs/1210.4670 (arXiv:1210.4670v1, 2012-10-17).
   Copyright: Copyright (c) 2012 Shanwen Hu and Yifeng Xue, retained under CC BY 3.0.
   License: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
   https://creativecommons.org/licenses/by/3.0/ and
   https://creativecommons.org/licenses/by/3.0/legalcode.
   Disclaimer of warranties: Distributed without warranties (Sections 5--6 of CC BY 3.0).
   Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
   Non-endorsement: Provided without endorsement by the original authors or arXiv. -/

public import Papers.arxiv_1210_4670.BlockOperators

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Section 3 (Part II): Norm Perturbations, Orthogonalization, and Completeness Criteria

This module formalizes the second half of Section 3 of Shanwen Hu and Yifeng Xue, *Completeness of
$n$--tuple of projections in $C^*$--algebras* (`arXiv:1210.4670v1`,
`main.tex`), covering:

* **Corollary 3.6 & Corollary 3.7** (`\label{coro4a}`,
  `Papers.arxiv_1210_4670.IsProjectionTuple.isComplete_of_norm_sum_sub_one_lt`,
  `Papers.arxiv_1210_4670.directSum_range_of_norm_sum_sub_one_lt`):
  any $(P_1, \dots, P_n) \in \mathbf{P}_n(\mathcal{A})$ satisfying
  $\|\sum_{i=1}^n P_i - 1\| < (n - 1)^{-2}$ is completeSpace in $\mathcal{A}$, and in
  $\mathcal{B}(H)$
  yields $H = \mathrm{Ran}(P_1) \dotplus \cdots \dotplus \mathrm{Ran}(P_n)$.
* **Corollary 3.8** (`\label{coro4c}`,
  `Papers.arxiv_1210_4670.exists_orthogonal_projectionTuple_norm_sub_lt`):
  quantitative Glimm–Lin orthogonalization: for $\varepsilon \in (0, 1)$, if
  $(P_1, \dots, P_n) \in \mathbf{P}_n(\mathcal{A})$ satisfies
  $\|P_i P_j\| < \frac{\varepsilon}{2(n - 1)}$ for $i < j$, there exist mutually orthogonal
  nontrivial projections $(P'_1, \dots, P'_n) \in \mathbf{P}_n(\mathcal{A})$ with
  $\|P_i - P'_i\| < \varepsilon$.
* **Corollary 3.9** (`\label{coro4d}`,
  `Papers.arxiv_1210_4670.exists_pos_isUnit_orthonormal_of_linearIndependent`,
  `Papers.arxiv_1210_4670.exists_orthonormal_norm_sub_lt_of_inner_lt`,
  `Papers.arxiv_1210_4670.counterexample_coro4d_literal_target`):
  Gram-type positive invertible orthogonalization of finite linearly independent unit vectors in
  $H$, quantitative orthonormal approximation for nearly orthogonal unit vectors (proving the
  repaired bound $\|\alpha_i - \beta_i\| < 2\varepsilon$), and a $\mathbb{C}^2$ counterexample to
  the literal subscript $\beta_j$ in `main.tex`.
* **Theorem 3.10** (`\label{th2}`,
  `Papers.arxiv_1210_4670.isComplete_iff_exists_unit_sum_and_norm_mul_inv_mul_lt`):
  $(P_1, \dots, P_n) \in \mathbf{P}_n(\mathcal{A})$ is completeSpace iff $A = \sum_{i=1}^n P_i$ is
  invertible and $\|P_i A^{-1} P_j\| < \big[(n - 1)\|A^{-1}\|\|A\|^2\big]^{-1}$ for all $i \neq j$.
* **Corollary 3.11** (`\label{coro4b}`,
  `Papers.arxiv_1210_4670.IsComplete.isComplete_of_norm_sub_lt`):
  explicit norm-perturbation stability radius for $\mathbf{PC}_n(\mathcal{A})$.

## Main declarations

- `Papers.arxiv_1210_4670.IsProjectionTuple.isComplete_of_norm_sum_sub_one_lt`
- `Papers.arxiv_1210_4670.directSum_range_of_norm_sum_sub_one_lt`
- `Papers.arxiv_1210_4670.exists_orthogonal_projectionTuple_norm_sub_lt`
- `Papers.arxiv_1210_4670.exists_pos_isUnit_orthonormal_of_linearIndependent`,
  `Papers.arxiv_1210_4670.exists_orthonormal_norm_sub_lt_of_inner_lt`,
  `Papers.arxiv_1210_4670.counterexample_coro4d_literal_target`
- `Papers.arxiv_1210_4670.isComplete_iff_exists_unit_sum_and_norm_mul_inv_mul_lt`
- `Papers.arxiv_1210_4670.IsComplete.isComplete_of_norm_sub_lt`

## Source correspondence

- `main.tex`:
  - Corollary 3.6 (`\label{coro4a}`, lines 630–648):
    `Papers.arxiv_1210_4670.IsProjectionTuple.isComplete_of_norm_sum_sub_one_lt`.
  - Unnumbered Corollary 3.7 (lines 651–654):
    `Papers.arxiv_1210_4670.directSum_range_of_norm_sum_sub_one_lt`.
  - Corollary 3.8 (`\label{coro4c}`, lines 666–697):
    `Papers.arxiv_1210_4670.exists_orthogonal_projectionTuple_norm_sub_lt`.
  - Corollary 3.9 (`\label{coro4d}`, lines 701–730):
    `Papers.arxiv_1210_4670.exists_pos_isUnit_orthonormal_of_linearIndependent`,
    `Papers.arxiv_1210_4670.exists_orthonormal_norm_sub_lt_of_inner_lt`,
    `Papers.arxiv_1210_4670.counterexample_coro4d_literal_target`.
  - Theorem 3.10 (`\label{th2}`, lines 734–754):
    `Papers.arxiv_1210_4670.isComplete_iff_exists_unit_sum_and_norm_mul_inv_mul_lt`.
  - Corollary 3.11 (`\label{coro4b}`, lines 756–774):
    `Papers.arxiv_1210_4670.IsComplete.isComplete_of_norm_sub_lt`.

## Formalization Notes

- In Corollary 3.9(2) (`\label{coro4d}`, `main.tex` line 708), the conclusion writes
  `\|\alpha_i - \beta_j\| < 2\ep` in place of `\|\alpha_i - \beta_i\| < 2\ep`; the literal
  crossed-index statement is disproved in
  `Papers.arxiv_1210_4670.counterexample_coro4d_literal_target` on $\mathbb{C}^2$, while
  `Papers.arxiv_1210_4670.exists_orthonormal_norm_sub_lt_of_inner_lt` proves the intended
  `\|\alpha_i - \beta_i\| < 2\varepsilon` bound.
-/

@[expose] public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder DirectSum InnerProductSpace

namespace Papers.arxiv_1210_4670

open CStarAlgebra

/-! ### Helper Lemmas for Projection Norms and Off-Diagonal Estimates -/

section Helpers

private lemma norm_le_one_of_isStarProjection {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ ^ 2 = ‖p‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  nlinarith [norm_nonneg p]

private lemma norm_eq_one_of_isNontrivialProjection {A : Type*} [CStarAlgebra A] {p : A}
    (hp : IsNontrivialProjection p) : ‖p‖ = 1 := by
  have hsq : ‖p‖ ^ 2 = ‖p‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hp.1.isSelfAdjoint.star_eq, hp.1.isIdempotentElem.eq]
  have hne : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp.ne_zero
  exact mul_left_cancel₀ hne (by simpa [sq] using hsq)

private lemma isNontrivialProjection_of_norm_sub_lt_one {A : Type*} [CStarAlgebra A] {p q : A}
    (hp : IsNontrivialProjection p) (hq : IsStarProjection q) (hpq : ‖p - q‖ < 1) :
    IsNontrivialProjection q := by
  refine ⟨hq, fun hq0 ↦ ?_, fun hq1 ↦ ?_⟩
  · have hnorm_p : ‖p‖ = 1 := norm_eq_one_of_isNontrivialProjection hp
    rw [hq0, sub_zero, hnorm_p] at hpq
    exact lt_irrefl 1 hpq
  · have h1p : IsNontrivialProjection (1 - p) := hp.one_sub
    have hnorm_1p : ‖1 - p‖ = 1 := norm_eq_one_of_isNontrivialProjection h1p
    have heq : ‖1 - p‖ = ‖p - q‖ := by
      rw [hq1, norm_sub_rev]
    rw [← heq, hnorm_1p] at hpq
    exact lt_irrefl 1 hpq

private lemma offPairs_nonempty {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).Nonempty := by
  refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  simp [Fin.ext_iff]

private lemma mul_star_proj_norm_sq {A : Type*} [CStarAlgebra A] {p q : A}
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ‖p * q‖ ^ 2 = ‖p * q * p‖ := by
  rw [sq, ← CStarRing.norm_self_mul_star, star_mul, hp.isSelfAdjoint.star_eq,
    hq.isSelfAdjoint.star_eq]
  congr 1
  calc (p * q) * (q * p) = p * (q * q) * p := by simp only [mul_assoc]
    _ = p * q * p := by rw [hq.isIdempotentElem.eq]

end Helpers

/-! ### Section 3.1: Norm-Perturbation Completeness Criteria (Corollaries 3.6 and 3.7) -/

section SumNearOne

/-- **Corollary 3.6**: let $(P_1, \dots, P_n) \in \mathbf{P}_n(\mathcal{A})$
satisfy $\|\sum_{i=1}^n P_i - 1\| < (n - 1)^{-2}$. Then $(P_1, \dots, P_n)$ is completeSpace in
$\mathcal{A}$. -/
theorem IsProjectionTuple.isComplete_of_norm_sum_sub_one_lt {A : Type*} [CStarAlgebra A] {n : ℕ}
    {P : Fin n → A} (hP : IsProjectionTuple P)
    (hnorm : ‖(∑ i, P i) - 1‖ < (((n : ℝ) - 1) ^ 2)⁻¹) : IsComplete P := by
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hn2 : 2 ≤ n := hP.two_le
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hinv_le1 : (((n : ℝ) - 1) ^ 2)⁻¹ ≤ 1 := by
    have hsq_ge1 : 1 ≤ ((n : ℝ) - 1) ^ 2 := by nlinarith
    exact inv_le_one_of_one_le₀ hsq_ge1
  have hlt1 : ‖1 - ∑ i, P i‖ < 1 := by
    rw [norm_sub_rev]
    exact hnorm.trans_le hinv_le1
  let uSum : Aˣ := Units.oneSub (1 - ∑ i, P i) hlt1
  have huSum_coe : (uSum : A) = ∑ i, P i := by
    dsimp only [uSum]
    rw [Units.val_oneSub, sub_sub_cancel]
  have hoff_lt : ∀ i j : Fin n, i ≠ j → ‖P i * P j‖ < ((n : ℝ) - 1)⁻¹ := by
    intro i j hij
    have hpi := hP.isStarProjection i
    have hpj := hP.isStarProjection j
    have hle_sum : P j ≤ ∑ k ∈ Finset.univ.erase i, P k :=
      Finset.single_le_sum (fun k _ ↦ (hP.isStarProjection k).nonneg)
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    have hconj_le : P i * P j * P i ≤ P i * (∑ k ∈ Finset.univ.erase i, P k) * P i := by
      simpa only [hpi.isSelfAdjoint.star_eq] using hpi.isSelfAdjoint.conjugate_le_conjugate hle_sum
    have hconj_nn : 0 ≤ P i * P j * P i := by
      have hid : star (P j * P i) * (P j * P i) = P i * P j * P i := by
        rw [star_mul, hpj.isSelfAdjoint.star_eq, hpi.isSelfAdjoint.star_eq,
          mul_assoc, ← mul_assoc (P j) (P j) (P i), hpj.isIdempotentElem.eq, mul_assoc]
      exact hid ▸ star_mul_self_nonneg (P j * P i)
    have hnorm_le := CStarAlgebra.norm_le_norm_of_le_of_nonneg hconj_le hconj_nn
    have hdiff_eq : P i * (∑ k ∈ Finset.univ.erase i, P k) * P i =
        P i * ((∑ k, P k) - 1) * P i := by
      have herase : ∑ k ∈ Finset.univ.erase i, P k = (∑ k, P k) - P i := by
        have hadd := Finset.add_sum_erase Finset.univ P (Finset.mem_univ i)
        exact eq_sub_of_add_eq' hadd
      rw [herase, mul_sub, sub_mul, mul_sub, sub_mul, mul_one, hpi.isIdempotentElem.eq,
        hpi.isIdempotentElem.eq]
    have hpi_le1 : ‖P i‖ ≤ 1 := norm_le_one_of_isStarProjection hpi
    have hsq_lt : ‖P i * P j‖ ^ 2 < (((n : ℝ) - 1)⁻¹) ^ 2 := by
      calc ‖P i * P j‖ ^ 2 = ‖P i * P j * P i‖ := mul_star_proj_norm_sq hpi hpj
        _ ≤ ‖P i * (∑ k ∈ Finset.univ.erase i, P k) * P i‖ := hnorm_le
        _ = ‖P i * ((∑ k, P k) - 1) * P i‖ := by rw [hdiff_eq]
        _ ≤ ‖P i‖ * ‖(∑ k, P k) - 1‖ * ‖P i‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * ‖(∑ k, P k) - 1‖ * 1 := by
              have h1 := mul_le_mul_of_nonneg_right hpi_le1 (norm_nonneg ((∑ k, P k) - 1))
              have h2 := mul_le_mul_of_nonneg_left h1 zero_le_one
              have h3 := mul_le_mul h2 hpi_le1 (norm_nonneg (P i)) (by positivity)
              simpa [mul_assoc] using h3
        _ = ‖(∑ k, P k) - 1‖ := by ring
        _ < (((n : ℝ) - 1) ^ 2)⁻¹ := hnorm
        _ = (((n : ℝ) - 1)⁻¹) ^ 2 := by rw [inv_pow]
    have hpos_rhs : 0 ≤ ((n : ℝ) - 1)⁻¹ := inv_nonneg.mpr hn1_pos.le
    nlinarith [norm_nonneg (P i * P j)]
  let offPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hoff_ne : offPairs.Nonempty := offPairs_nonempty hn2
  let δ : ℝ := offPairs.sup' hoff_ne fun p ↦ ‖P p.1 * P p.2‖
  have hδ_bound : ∀ i j : Fin n, i ≠ j → ‖P i * P j‖ ≤ δ := fun i j hij ↦
    Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖P p.1 * P p.2‖)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
  have hδ_lt : δ < ((n : ℝ) - 1)⁻¹ * (1 : ℝ) ^ 2 := by
    rw [one_pow, mul_one]
    refine (Finset.sup'_lt_iff hoff_ne).mpr fun p hp ↦ ?_
    exact hoff_lt p.1 p.2 (Finset.mem_filter.mp hp).2
  have hρ_le : ∀ i : Fin n, ENNReal.ofReal 1 ≤ spectralLowerBound (P i) := fun i ↦ by
    have hpi := hP.isStarProjection i
    have hnorm_eq : ‖P i‖ = 1 := norm_eq_one_of_isNontrivialProjection (hP.isNontrivialProjection i)
    have hppp : P i * P i * P i = P i := by rw [hpi.isIdempotentElem.eq, hpi.isIdempotentElem.eq]
    have hle := inv_norm_le_spectralLowerBound_of_mul_mul_eq hpi.nonneg hpi.nonneg (hP.ne_zero i)
      hppp
    simpa [hnorm_eq] using hle
  obtain ⟨-, -, -, -, hindep, hsup_eq⟩ :=
    spectrum_sum_sq_subset_and_directSum_of_offDiag_lt hn2
      (fun i ↦ (hP.isStarProjection i).nonneg) zero_lt_one hρ_le hδ_bound hδ_lt
  have hsup_top : (⨆ i : Fin n, rightIdealSubmodule (P i)) = ⊤ := by
    rw [hsup_eq, eq_top_iff]
    intro x _
    refine ⟨(↑uSum⁻¹ : A) * x, ?_⟩
    rw [← huSum_coe, ← mul_assoc, uSum.mul_inv, one_mul]
  exact ⟨hP, isDirectSumDecomposition_iff.mpr ⟨hindep, hsup_top⟩⟩

end SumNearOne

/-- **Corollary 3.7** (unnumbered corollary after Corollary 3.6, `main.tex` lines 651–654): if
$(P_1, \dots, P_n) \in \mathbf{P}_n(\mathcal{B}(H))$ satisfies
$\|\sum_{i=1}^n P_i - I\| < (n - 1)^{-2}$, then
$H = \mathrm{Ran}(P_1) \dotplus \cdots \dotplus \mathrm{Ran}(P_n)$. -/
theorem directSum_range_of_norm_sum_sub_one_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {P : Fin n → (H →L[ℂ] H)}
    (hP : IsProjectionTuple P)
    (hnorm : ‖(∑ i, P i) - 1‖ < (((n : ℝ) - 1) ^ 2)⁻¹) :
    DirectSum.IsInternal (fun i : Fin n ↦ LinearMap.range (P i : H →ₗ[ℂ] H)) :=
  (isComplete_iff_directSum_range hP).mp (hP.isComplete_of_norm_sum_sub_one_lt hnorm)

/-! ### Section 3.2: Glimm–Lin Orthogonalization of Nearly Orthogonal Projections (Corollary 3.8) -/

section OrthogonalizeNear

private lemma cfc_sqrt_moorePenrose_eq_cfc {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {b : A} (hb : 0 ≤ b)
    (_hf : ContinuousOn (fun t : ℝ ↦ if t = 0 then 0 else t⁻¹) (spectrum ℝ b))
    (hfs : ContinuousOn (fun t : ℝ ↦ if t = 0 then 0 else Real.sqrt t⁻¹) (spectrum ℝ b)) :
    CFC.sqrt (moorePenrose b) = cfc (fun t : ℝ ↦ if t = 0 then 0 else Real.sqrt t⁻¹) b := by
  let f_mp : ℝ → ℝ := fun t ↦ if t = 0 then 0 else t⁻¹
  let f_sq : ℝ → ℝ := fun t ↦ if t = 0 then 0 else Real.sqrt t⁻¹
  have hsq_nn : 0 ≤ cfc f_sq b := cfc_nonneg fun t _ ↦ by
    dsimp only [f_sq]; split_ifs <;> [exact le_rfl; exact Real.sqrt_nonneg _]
  refine (CFC.sqrt_eq_iff (moorePenrose b) (cfc f_sq b) (moorePenrose_nonneg hb) hsq_nn).mpr ?_
  rw [moorePenrose_def, ← cfc_mul f_sq f_sq b hfs hfs]
  refine cfc_congr fun t ht ↦ ?_
  by_cases ht0 : t = 0
  · simp [f_sq, ht0]
  · have ht_nn : 0 ≤ t⁻¹ := inv_nonneg.mpr (spectrum_nonneg_of_nonneg hb ht)
    simp only [f_sq, ht0, ↓reduceIte]
    exact Real.mul_self_sqrt ht_nn

private lemma mul_moorePenrose_eq_cfc {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {b : A} (hb : 0 ≤ b)
    (hf : ContinuousOn (fun t : ℝ ↦ if t = 0 then 0 else t⁻¹) (spectrum ℝ b)) :
    b * moorePenrose b = cfc (fun t : ℝ ↦ if t = 0 then 0 else (1 : ℝ)) b := by
  let f_mp : ℝ → ℝ := fun t ↦ if t = 0 then 0 else t⁻¹
  rw [moorePenrose_def]
  nth_rw 1 [← cfc_id' ℝ b hb.isSelfAdjoint]
  rw [← cfc_mul (fun t : ℝ ↦ t) f_mp b continuousOn_id hf]
  refine cfc_congr fun t _ ↦ ?_
  by_cases ht0 : t = 0
  · simp [f_mp, ht0]
  · simp [f_mp, ht0]

/-- **Corollary 3.8**: let $(P_1, \dots, P_n) \in \mathbf{P}_n(\mathcal{A})$
and $\varepsilon \in (0, 1)$. If $\|P_i P_j\| < \frac{\varepsilon}{2(n - 1)}$ whenever $i < j$,
then there exist mutually orthogonal nontrivial projections
$(P'_1, \dots, P'_n) \in \mathbf{P}_n(\mathcal{A})$ such that $\|P_i - P'_i\| < \varepsilon$ for
all $i$. -/
theorem exists_orthogonal_projectionTuple_norm_sub_lt {A : Type*} [CStarAlgebra A] {n : ℕ}
    {P : Fin n → A} (hP : IsProjectionTuple P) {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hoff : ∀ i j : Fin n, i < j → ‖P i * P j‖ < ε / (2 * ((n : ℝ) - 1))) :
    ∃ P' : Fin n → A,
      IsProjectionTuple P' ∧ (∀ i j : Fin n, i ≠ j → P' i * P' j = 0) ∧
      ∀ i : Fin n, ‖P i - P' i‖ < ε := by
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hn2 : 2 ≤ n := hP.two_le
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hoff_ne_lt : ∀ i j : Fin n, i ≠ j → ‖P i * P j‖ < ε / (2 * ((n : ℝ) - 1)) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hoff i j hlt
    · have hstar : ‖P i * P j‖ = ‖P j * P i‖ := by
        calc ‖P i * P j‖ = ‖star (P i * P j)‖ := (norm_star _).symm
          _ = ‖P j * P i‖ := by
              rw [star_mul, (hP.isStarProjection j).isSelfAdjoint.star_eq,
                (hP.isStarProjection i).isSelfAdjoint.star_eq]
      rw [hstar]
      exact hoff j i hgt
  let offPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  have hoff_ne : offPairs.Nonempty := offPairs_nonempty hn2
  let η : ℝ := offPairs.sup' hoff_ne fun p ↦ ‖P p.1 * P p.2‖
  have hη_nn : 0 ≤ η := by
    obtain ⟨p₀, hp₀⟩ := hoff_ne
    exact (norm_nonneg _).trans (Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖P p.1 * P p.2‖) hp₀)
  have hη_bound : ∀ i j : Fin n, i ≠ j → ‖P i * P j‖ ≤ η := fun i j hij ↦
    Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖P p.1 * P p.2‖)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
  have hη_lt_eps : η < ε / (2 * ((n : ℝ) - 1)) :=
    (Finset.sup'_lt_iff hoff_ne).mpr fun p hp ↦
      hoff_ne_lt p.1 p.2 (Finset.mem_filter.mp hp).2
  have hη_lt : η < ((n : ℝ) - 1)⁻¹ * (1 : ℝ) ^ 2 := by
    rw [one_pow, mul_one]
    have hle : ε / (2 * ((n : ℝ) - 1)) ≤ ((n : ℝ) - 1)⁻¹ := by
      have hhalf : ε * (2 : ℝ)⁻¹ ≤ 1 := by linarith
      calc ε / (2 * ((n : ℝ) - 1))
          = (ε * (2 : ℝ)⁻¹) * ((n : ℝ) - 1)⁻¹ := by
              rw [div_eq_mul_inv, mul_inv]
              ring
        _ ≤ 1 * ((n : ℝ) - 1)⁻¹ := mul_le_mul_of_nonneg_right hhalf (inv_nonneg.mpr hn1_pos.le)
        _ = ((n : ℝ) - 1)⁻¹ := one_mul _
    exact hη_lt_eps.trans_le hle
  have hρ_le : ∀ i : Fin n, ENNReal.ofReal 1 ≤ spectralLowerBound (P i) := fun i ↦ by
    have hpi := hP.isStarProjection i
    have hnorm_eq : ‖P i‖ = 1 := norm_eq_one_of_isNontrivialProjection (hP.isNontrivialProjection i)
    have hppp : P i * P i * P i = P i := by rw [hpi.isIdempotentElem.eq, hpi.isIdempotentElem.eq]
    have hle := inv_norm_le_spectralLowerBound_of_mul_mul_eq hpi.nonneg hpi.nonneg (hP.ne_zero i)
      hppp
    simpa [hnorm_eq] using hle
  obtain ⟨-, -, hspec_Icc, hno_acc, hindep, -⟩ :=
    spectrum_sum_sq_subset_and_directSum_of_offDiag_lt hn2
      (fun i ↦ (hP.isStarProjection i).nonneg) zero_lt_one hρ_le hη_bound hη_lt
  let A_sum : A := ∑ i : Fin n, P i
  have hA_eq_sq : A_sum = ∑ i : Fin n, P i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sq, (hP.isStarProjection i).isIdempotentElem.eq]
  have hA_nn : 0 ≤ A_sum := Finset.sum_nonneg fun i _ ↦ (hP.isStarProjection i).nonneg
  let r : ℝ := ((n : ℝ) - 1) * η
  have hr_nn : 0 ≤ r := mul_nonneg hn1_pos.le hη_nn
  have hr_lt_half : r < ε / 2 := by
    dsimp only [r]
    calc ((n : ℝ) - 1) * η < ((n : ℝ) - 1) * (ε / (2 * ((n : ℝ) - 1))) :=
          mul_lt_mul_of_pos_left hη_lt_eps hn1_pos
      _ = ε / 2 := by field_simp [hn1_pos.ne']
  have hr_lt : r < 1 / 2 := hr_lt_half.trans (by linarith)
  have hspec_sub : spectrum ℝ A_sum \ {0} ⊆ Set.Icc (1 - r) (1 + r) := by
    have hnorm_le : ∀ i : Fin n, ‖P i‖ ≤ 1 := fun i ↦
      norm_le_one_of_isStarProjection (hP.isStarProjection i)
    have hsub := hspec_Icc hnorm_le
    rw [← hA_eq_sq] at hsub
    simpa [r] using hsub
  have hpos_A : 0 < spectralLowerBound A_sum :=
    (spectralLowerBound_pos_iff_not_accPt hA_nn).mpr hno_acc
  let G : A := moorePenrose A_sum
  have hG_nn : 0 ≤ G := moorePenrose_nonneg hA_nn
  let P_tot : A := A_sum * G
  have hPtot_proj : IsStarProjection P_tot := isStarProjection_mul_moorePenrose hA_nn hpos_A
  have hPtot_sum : P_tot * A_sum = A_sum := mul_moorePenrose_mul_self hA_nn hpos_A
  have hPtot_Pi : ∀ i : Fin n, P_tot * P i = P i := fun i ↦ by
    have h1P_sum : (1 - P_tot) * A_sum = 0 := by rw [sub_mul, one_mul, hPtot_sum, sub_self]
    have hle : P i ≤ A_sum := Finset.single_le_sum (fun j _ ↦ (hP.isStarProjection j).nonneg)
      (Finset.mem_univ i)
    have hconj := hPtot_proj.one_sub.isSelfAdjoint.conjugate_le_conjugate hle
    rw [h1P_sum, zero_mul] at hconj
    have hsq : star (P i * (1 - P_tot)) * (P i * (1 - P_tot)) = 0 := by
      have hid : star (P i * (1 - P_tot)) * (P i * (1 - P_tot)) =
          (1 - P_tot) * P i * (1 - P_tot) := by
        rw [star_mul, hPtot_proj.one_sub.isSelfAdjoint.star_eq,
          (hP.isStarProjection i).isSelfAdjoint.star_eq, mul_assoc,
          ← mul_assoc (P i) (P i) (1 - P_tot), (hP.isStarProjection i).isIdempotentElem.eq,
          mul_assoc]
      exact le_antisymm (hid ▸ hconj) (star_mul_self_nonneg _)
    have hn : ‖P i * (1 - P_tot)‖ ^ 2 = 0 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hsq, norm_zero]
    have hPi_1P : P i * (1 - P_tot) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    have hs := congrArg star hPi_1P
    rw [star_mul, hPtot_proj.one_sub.isSelfAdjoint.star_eq,
      (hP.isStarProjection i).isSelfAdjoint.star_eq, star_zero, sub_mul, one_mul] at hs
    exact (sub_eq_zero.mp hs).symm
  have hPi_G_Pj : ∀ i j : Fin n, P i * G * P j = if i = j then P i else 0 := fun i j ↦ by
    let v : Fin n → A := fun k ↦ if k = j then P k * G * P j - P j else P k * G * P j
    have hv_mem : ∀ k ∈ (Finset.univ : Finset (Fin n)), v k ∈ rightIdealSubmodule (P k) := by
      intro k _
      dsimp only [v]
      split_ifs with hkj
      · refine ⟨G * P j - 1, ?_⟩
        rw [mul_sub, mul_one, hkj, mul_assoc]
      · exact ⟨G * P j, (mul_assoc _ _ _).symm⟩
    have hv_sum : ∑ k ∈ (Finset.univ : Finset (Fin n)), v k = 0 := by
      have hsplit : ∑ k : Fin n, v k = (∑ k : Fin n, P k * G * P j) - P j := by
        have h1 : ∀ k : Fin n, v k = P k * G * P j - if k = j then P j else 0 := fun k ↦ by
          dsimp only [v]; split_ifs with h <;> simp [h]
        rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_sub_distrib, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
      rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul]
      change P_tot * P j - P j = 0
      rw [hPtot_Pi j, sub_self]
    have hv0 := ((iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hindep)
      Finset.univ v hv_mem hv_sum i (Finset.mem_univ i)
    dsimp only [v] at hv0
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, sub_eq_zero] at hv0
      simpa only [↓reduceIte] using hv0
    · simp only [hij, ↓reduceIte] at hv0 ⊢
      exact hv0
  let sG : A := CFC.sqrt G
  let P' : Fin n → A := fun i ↦ sG * P i * sG
  have hP'_orth : ∀ i j : Fin n, i ≠ j → P' i * P' j = 0 := fun i j hij ↦ by
    dsimp only [P']
    calc (sG * P i * sG) * (sG * P j * sG)
        = sG * (P i * (sG * sG) * P j) * sG := by simp only [mul_assoc]
      _ = sG * (P i * G * P j) * sG := by rw [CFC.sqrt_mul_sqrt_self G hG_nn]
      _ = 0 := by simp [hPi_G_Pj i j, hij]
  have hP'_proj : ∀ i : Fin n, IsStarProjection (P' i) := fun i ↦ by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      dsimp only [P']
      calc (sG * P i * sG) * (sG * P i * sG)
          = sG * (P i * (sG * sG) * P i) * sG := by simp only [mul_assoc]
        _ = sG * (P i * G * P i) * sG := by rw [CFC.sqrt_mul_sqrt_self G hG_nn]
        _ = sG * P i * sG := by simp [hPi_G_Pj i i]
    · rw [IsSelfAdjoint]
      dsimp only [P']
      rw [star_mul, star_mul, (CFC.sqrt_nonneg G).isSelfAdjoint.star_eq,
        (hP.isStarProjection i).isSelfAdjoint.star_eq, mul_assoc]
  have h1mr_pos : 0 < 1 - r := by linarith
  have h1mr_gt_half : 1 / 2 < 1 - r := by linarith
  let χ : ℝ → ℝ := fun t ↦ min 1 (max 0 (2 * t / (1 - r) - 1))
  have hχ_cont : Continuous χ :=
    continuous_const.min (continuous_const.max
      (((continuous_const.mul continuous_id).div_const (1 - r)).sub continuous_const))
  have hχ_0 : χ 0 = 0 := by simp [χ]
  have hχ_ge : ∀ t : ℝ, 1 - r ≤ t → χ t = 1 := fun t ht ↦ by
    have h1 : 1 ≤ 2 * t / (1 - r) - 1 := by
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ h1mr_pos]; nlinarith
    simp [χ, max_eq_right (zero_le_one.trans h1), min_eq_left h1]
  have hspec_split : ∀ t ∈ spectrum ℝ A_sum, t = 0 ∨ t ∈ Set.Icc (1 - r) (1 + r) := by
    intro t ht
    by_cases ht0 : t = 0
    · exact Or.inl ht0
    · exact Or.inr (hspec_sub ⟨ht, ht0⟩)
  let f_mp : ℝ → ℝ := fun t ↦ if t = 0 then 0 else t⁻¹
  let f_sq : ℝ → ℝ := fun t ↦ if t = 0 then 0 else Real.sqrt t⁻¹
  let f_pr : ℝ → ℝ := fun t ↦ if t = 0 then 0 else 1
  have hmp_cont : ContinuousOn f_mp (spectrum ℝ A_sum) := by
    let g : ℝ → ℝ := fun t ↦ χ t * (max ((1 - r) / 2) t)⁻¹
    have hg_cont : Continuous g := by
      refine hχ_cont.mul (Continuous.inv₀ (continuous_const.max continuous_id) fun t ↦ ?_)
      linarith [le_max_left ((1 - r) / 2) t]
    refine hg_cont.continuousOn.congr fun t ht ↦ ?_
    rcases hspec_split t ht with rfl | htI
    · simp [g, f_mp, hχ_0]
    · have ht0 : t ≠ 0 := (h1mr_pos.trans_le htI.1).ne'
      have ht_half : (1 - r) / 2 ≤ t := by linarith [htI.1]
      simp [g, f_mp, ht0, hχ_ge t htI.1, max_eq_right ht_half]
  have hsq_cont : ContinuousOn f_sq (spectrum ℝ A_sum) := by
    let g : ℝ → ℝ := fun t ↦ χ t * Real.sqrt (max ((1 - r) / 2) t)⁻¹
    have hg_cont : Continuous g :=
      hχ_cont.mul ((Continuous.inv₀
        (continuous_const.max continuous_id : Continuous fun t : ℝ ↦ max ((1 - r) / 2) t)
        fun t ↦ by linarith [le_max_left ((1 - r) / 2) t]).sqrt)
    refine hg_cont.continuousOn.congr fun t ht ↦ ?_
    rcases hspec_split t ht with rfl | htI
    · simp [g, f_sq, hχ_0]
    · have ht0 : t ≠ 0 := (h1mr_pos.trans_le htI.1).ne'
      have ht_half : (1 - r) / 2 ≤ t := by linarith [htI.1]
      simp [g, f_sq, ht0, hχ_ge t htI.1, max_eq_right ht_half]
  have hpr_cont : ContinuousOn f_pr (spectrum ℝ A_sum) := by
    refine hχ_cont.continuousOn.congr fun t ht ↦ ?_
    rcases hspec_split t ht with rfl | htI
    · simp [f_pr, hχ_0]
    · have ht0 : t ≠ 0 := (h1mr_pos.trans_le htI.1).ne'
      simp [f_pr, ht0, hχ_ge t htI.1]
  have hsG_cfc : sG = cfc f_sq A_sum := cfc_sqrt_moorePenrose_eq_cfc hA_nn hmp_cont hsq_cont
  have hPtot_cfc : P_tot = cfc f_pr A_sum := mul_moorePenrose_eq_cfc hA_nn hmp_cont
  let x : ℝ := (Real.sqrt (1 - r))⁻¹
  have hx_ge1 : 1 ≤ x := by
    have hle1 : Real.sqrt (1 - r) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    exact one_le_inv₀ (Real.sqrt_pos.mpr h1mr_pos) |>.mpr hle1
  have hsG_norm : ‖sG‖ ≤ x := by
    rw [hsG_cfc]
    refine norm_cfc_le (zero_le_one.trans hx_ge1) fun t ht ↦ ?_
    rcases hspec_split t ht with rfl | htI
    · simp only [f_sq, ↓reduceIte, norm_zero]
      exact zero_le_one.trans hx_ge1
    · have ht0 : t ≠ 0 := (h1mr_pos.trans_le htI.1).ne'
      simp only [f_sq, ht0, ↓reduceIte, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [Real.sqrt_inv]
      exact inv_anti₀ (Real.sqrt_pos.mpr h1mr_pos) (Real.sqrt_le_sqrt htI.1)
  have hdiff_norm : ‖sG - P_tot‖ ≤ x - 1 := by
    rw [hsG_cfc, hPtot_cfc, ← cfc_sub f_sq f_pr A_sum hsq_cont hpr_cont]
    refine norm_cfc_le (sub_nonneg.mpr hx_ge1) fun t ht ↦ ?_
    rcases hspec_split t ht with rfl | htI
    · simp only [f_sq, f_pr, ↓reduceIte, sub_self, norm_zero]
      exact sub_nonneg.mpr hx_ge1
    · have ht0 : t ≠ 0 := (h1mr_pos.trans_le htI.1).ne'
      simp only [f_sq, f_pr, ht0, ↓reduceIte, Real.norm_eq_abs]
      rw [Real.sqrt_inv]
      rcases le_or_gt t 1 with ht1 | ht1
      · have hle1 : Real.sqrt t ≤ 1 := Real.sqrt_le_one.mpr ht1
        have hge1 : 1 ≤ (Real.sqrt t)⁻¹ :=
          one_le_inv₀ (Real.sqrt_pos.mpr (by linarith [htI.1])) |>.mpr hle1
        rw [abs_of_nonneg (sub_nonneg.mpr hge1)]
        have hinv : (Real.sqrt t)⁻¹ ≤ x :=
          inv_anti₀ (Real.sqrt_pos.mpr h1mr_pos) (Real.sqrt_le_sqrt htI.1)
        linarith
      · have h1le : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht1.le
        have hle1 : (Real.sqrt t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1le
        rw [abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
        have hinv_up : (Real.sqrt (1 + r))⁻¹ ≤ (Real.sqrt t)⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt htI.2)
        have hsym : 1 - (Real.sqrt (1 + r))⁻¹ ≤ x - 1 := by
          let a : ℝ := Real.sqrt (1 - r)
          let b : ℝ := Real.sqrt (1 + r)
          have ha_pos : 0 < a := Real.sqrt_pos.mpr h1mr_pos
          have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
          have ha2 : a ^ 2 = 1 - r := Real.sq_sqrt h1mr_pos.le
          have hb2 : b ^ 2 = 1 + r := Real.sq_sqrt (by linarith)
          have hab_le1 : a * b ≤ 1 := by
            have hab2 : (a * b) ^ 2 ≤ 1 ^ 2 := by
              calc (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
                _ = (1 - r) * (1 + r) := by rw [ha2, hb2]
                _ = 1 - r ^ 2 := by ring
                _ ≤ 1 ^ 2 := by nlinarith [sq_nonneg r]
            nlinarith [mul_pos ha_pos hb_pos]
          have hsum_ge : 2 * (a * b) ≤ a + b := by
            have hsq_ge : (2 * (a * b)) ^ 2 ≤ (a + b) ^ 2 := by
              have h1 : (a + b) ^ 2 = 2 + 2 * (a * b) := by linarith [ha2, hb2]
              have hdiff : 2 + 2 * (a * b) - (2 * (a * b)) ^ 2 =
                  2 * (1 - a * b) * (1 + 2 * (a * b)) := by ring
              have hnn : 0 ≤ 2 * (1 - a * b) * (1 + 2 * (a * b)) := by
                have hpos1 : 0 ≤ 1 - a * b := by linarith
                have hpos2 : 0 ≤ 1 + 2 * (a * b) := by nlinarith [mul_pos ha_pos hb_pos]
                positivity
              linarith
            nlinarith [mul_pos ha_pos hb_pos, add_pos ha_pos hb_pos]
          have hinv_sum : 2 ≤ a⁻¹ + b⁻¹ := by
            rw [inv_eq_one_div, inv_eq_one_div, div_add_div _ _ ha_pos.ne' hb_pos.ne',
              le_div_iff₀ (mul_pos ha_pos hb_pos)]
            linarith
          change 1 - b⁻¹ ≤ a⁻¹ - 1
          linarith
        linarith
  have hP_dist : ∀ i : Fin n, ‖P i - P' i‖ < ε := fun i ↦ by
    have hPi_Ptot : P i * P_tot = P i := by
      have hs := congrArg star (hPtot_Pi i)
      rwa [star_mul, (hP.isStarProjection i).isSelfAdjoint.star_eq,
        hPtot_proj.isSelfAdjoint.star_eq] at hs
    have hdiff_id : P' i - P i = (sG - P_tot) * P i * sG + P i * (sG - P_tot) := by
      have h1 : (sG - P_tot) * P i * sG = sG * P i * sG - P i * sG := by
        rw [sub_mul, sub_mul, hPtot_Pi i]
      have h2 : P i * (sG - P_tot) = P i * sG - P i := by
        rw [mul_sub, hPi_Ptot]
      rw [h1, h2]
      dsimp only [P']
      abel
    have hpi_le1 : ‖P i‖ ≤ 1 := norm_le_one_of_isStarProjection (hP.isStarProjection i)
    have hle_prod : ‖P i - P' i‖ ≤ (x + 1) * (x - 1) := by
      rw [norm_sub_rev, hdiff_id]
      have ht1 : ‖(sG - P_tot) * P i * sG‖ ≤ ‖sG - P_tot‖ * ‖sG‖ := by
        calc ‖(sG - P_tot) * P i * sG‖
            ≤ ‖(sG - P_tot) * P i‖ * ‖sG‖ := norm_mul_le _ _
          _ ≤ (‖sG - P_tot‖ * ‖P i‖) * ‖sG‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (‖sG - P_tot‖ * 1) * ‖sG‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpi_le1 (norm_nonneg _)) (norm_nonneg _)
          _ = ‖sG - P_tot‖ * ‖sG‖ := by ring
      have ht2 : ‖P i * (sG - P_tot)‖ ≤ ‖sG - P_tot‖ := by
        calc ‖P i * (sG - P_tot)‖ ≤ ‖P i‖ * ‖sG - P_tot‖ := norm_mul_le _ _
          _ ≤ 1 * ‖sG - P_tot‖ := mul_le_mul_of_nonneg_right hpi_le1 (norm_nonneg _)
          _ = ‖sG - P_tot‖ := one_mul _
      calc ‖(sG - P_tot) * P i * sG + P i * (sG - P_tot)‖
          ≤ ‖(sG - P_tot) * P i * sG‖ + ‖P i * (sG - P_tot)‖ := norm_add_le _ _
        _ ≤ ‖sG - P_tot‖ * ‖sG‖ + ‖sG - P_tot‖ := add_le_add ht1 ht2
        _ = (‖sG‖ + 1) * ‖sG - P_tot‖ := by ring
        _ ≤ (x + 1) * (x - 1) := by
              refine mul_le_mul (add_le_add hsG_norm le_rfl) hdiff_norm (norm_nonneg _)
                (by linarith)
    have hprod_eq : (x + 1) * (x - 1) = r * (1 - r)⁻¹ := by
      have hx_sq : x ^ 2 = (1 - r)⁻¹ := by
        dsimp only [x]
        rw [inv_pow, Real.sq_sqrt h1mr_pos.le]
      calc (x + 1) * (x - 1) = x ^ 2 - 1 := by ring
        _ = (1 - r)⁻¹ - 1 := by rw [hx_sq]
        _ = r * (1 - r)⁻¹ := by field_simp [h1mr_pos.ne']; ring
    have hinv_le2 : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ h1mr_pos]
      linarith
    have hr_bound : r * (1 - r)⁻¹ ≤ 2 * r := by
      calc r * (1 - r)⁻¹ ≤ r * 2 := mul_le_mul_of_nonneg_left hinv_le2 hr_nn
        _ = 2 * r := by ring
    exact hle_prod.trans_lt ((hprod_eq ▸ hr_bound).trans_lt (by linarith))
  have hP'_tuple : IsProjectionTuple P' :=
    ⟨hn2, fun i ↦ isNontrivialProjection_of_norm_sub_lt_one (hP.isNontrivialProjection i)
      (hP'_proj i) ((hP_dist i).trans hε_lt)⟩
  exact ⟨P', hP'_tuple, hP'_orth, hP_dist⟩

end OrthogonalizeNear

/-! ### Section 3.3: Hilbert-Space Orthonormalization (Corollary 3.9 and Erratum) -/

section HilbertOrthonormalize

open ContinuousLinearMap

private lemma isInternal_span_singleton_of_linearIndependent {H₁ : Type*}
    [AddCommGroup H₁] [Module ℂ H₁] {n : ℕ} {α : Fin n → H₁}
    (hlin : LinearIndependent ℂ α) (hspan : Submodule.span ℂ (Set.range α) = ⊤) :
    DirectSum.IsInternal (fun i : Fin n ↦ Submodule.span ℂ {α i}) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv_mem hv_sum i hi
    have hex_c : ∀ j : Fin n, ∃ c : ℂ, c • α j = if j ∈ s then v j else 0 := fun j ↦ by
      by_cases hjs : j ∈ s
      · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hv_mem j hjs)
        exact ⟨c, by simp [hjs, hc]⟩
      · exact ⟨0, by simp [hjs]⟩
    choose c hc using hex_c
    have hsum_zero : ∑ j : Fin n, c j • α j = 0 := by
      have h1 : ∑ j : Fin n, c j • α j = ∑ j : Fin n, (if j ∈ s then v j else 0) :=
        Finset.sum_congr rfl fun j _ ↦ hc j
      rw [h1, ← Finset.sum_filter, show Finset.filter (· ∈ s) Finset.univ = s by ext j; simp]
      exact hv_sum
    have hc0 : c i = 0 := Fintype.linearIndependent_iff.mp hlin c hsum_zero i
    have hci := hc i
    simp only [hi, ↓reduceIte, hc0, zero_smul] at hci
    exact hci.symm
  · rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range, hspan]

/-- **Corollary 3.9(1)**: if $(\alpha_1, \dots, \alpha_n)$ is an $n$-tuple of
$\mathbb{C}$-linearly independent unit vectors in a complex Hilbert space $H$, there exist an
invertible positive operator $K \in \mathcal{B}(H)$ (`0 ≤ K ∧ IsUnit K`) and an orthonormal
$n$-tuple $\gamma : \mathrm{Fin}\, n \to H$ such that $\gamma_i = K \alpha_i$ for all $i$. -/
theorem exists_pos_isUnit_orthonormal_of_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {α : Fin n → H}
    (hlin : LinearIndependent ℂ α) (hunit : ∀ i : Fin n, ‖α i‖ = 1) :
    ∃ (K : H →L[ℂ] H) (γ : Fin n → H),
      0 ≤ K ∧ IsUnit K ∧ Orthonormal ℂ γ ∧ ∀ i : Fin n, γ i = K (α i) := by
  by_cases hn2 : 2 ≤ n
  · let H₁ : Submodule ℂ H := Submodule.span ℂ (Set.range α)
    have hH₁_fd : FiniteDimensional ℂ H₁ := FiniteDimensional.span_of_finite ℂ (Set.finite_range α)
    have _ : CompleteSpace H₁ := FiniteDimensional.completeSpace ℂ H₁
    let α₁ : Fin n → H₁ := fun i ↦ ⟨α i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hα₁_norm : ∀ i : Fin n, ‖α₁ i‖ = 1 := fun i ↦ hunit i
    have hα₁_ne : ∀ i : Fin n, α₁ i ≠ 0 := fun i h0 ↦ by
      have := hα₁_norm i
      rw [h0, norm_zero] at this
      norm_num at this
    have hα₁_lin : LinearIndependent ℂ α₁ := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcH : ∑ i : Fin n, c i • α i = 0 := by
        simpa [α₁] using congrArg Subtype.val hc
      exact Fintype.linearIndependent_iff.mp hlin c hcH
    have hα₁_span : Submodule.span ℂ (Set.range α₁) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      refine Submodule.span_induction (p := fun y (hy : y ∈ H₁) ↦
          (⟨y, hy⟩ : H₁) ∈ Submodule.span ℂ (Set.range α₁)) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        exact Submodule.subset_span ⟨i, rfl⟩
      · exact Submodule.zero_mem _
      · intro u v hu hv ihu ihv
        exact Submodule.add_mem _ ihu ihv
      · intro c u hu ihu
        exact Submodule.smul_mem _ c ihu
    let Q : Fin n → (H₁ →L[ℂ] H₁) := fun i ↦ InnerProductSpace.rankOne ℂ (α₁ i) (α₁ i)
    have hQ_tuple : IsProjectionTuple Q := by
      refine ⟨hn2, fun i ↦ ⟨InnerProductSpace.isStarProjection_rankOne_self (hα₁_norm i),
        fun h0 ↦ ?_, fun h1 ↦ ?_⟩⟩
      · have hval : Q i (α₁ i) = 0 := by simp [h0]
        have hself : Q i (α₁ i) = α₁ i := by
          simp [Q, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hα₁_norm i]
        exact hα₁_ne i (hself.symm.trans hval)
      · obtain ⟨j, hij⟩ : ∃ j : Fin n, j ≠ i := by
          by_cases hi0 : i.val = 0
          · refine ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
          · refine ⟨⟨0, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; exact hi0 h.symm⟩
        have hval : Q i (α₁ j) = α₁ j := by simp [h1]
        change ⟪α₁ i, α₁ j⟫_ℂ • α₁ i = α₁ j at hval
        have hcomb : ⟪α₁ i, α₁ j⟫_ℂ • α₁ i + (-1 : ℂ) • α₁ j = 0 := by
          rw [hval, neg_one_smul, add_neg_cancel]
        have hsum : (∑ k : Fin n, (if k = i then ⟪α₁ i, α₁ j⟫_ℂ
            else if k = j then -1 else 0) • α₁ k) = 0 := by
          have hterm (k : Fin n) : (if k = i then ⟪α₁ i, α₁ j⟫_ℂ else if k = j then -1 else 0) •
              α₁ k = (if k = i then ⟪α₁ i, α₁ j⟫_ℂ • α₁ i else 0) +
                (if k = j then (-1 : ℂ) • α₁ j else 0) := by
            by_cases hki : k = i
            · subst hki; simp [hij.symm]
            · by_cases hkj : k = j
              · subst hkj; simp [hki]
              · simp [hki, hkj]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact hcomb
        have hc := Fintype.linearIndependent_iff.mp hα₁_lin _ hsum j
        simp [hij] at hc
    have hQ_range : ∀ i : Fin n, LinearMap.range (Q i : H₁ →ₗ[ℂ] H₁) =
        Submodule.span ℂ {α₁ i} := fun i ↦ by
      ext y
      simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
      refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟪α₁ i, x⟫_ℂ, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c • α₁ i, ?_⟩⟩
      · simpa [Q, InnerProductSpace.rankOne_apply] using hx
      · calc Q i (c • α₁ i) = c • Q i (α₁ i) := map_smul _ _ _
          _ = c • α₁ i := by
                simp [Q, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hα₁_norm i]
          _ = y := hc
    have hQ_int : DirectSum.IsInternal (fun i : Fin n ↦ LinearMap.range (Q i : H₁ →ₗ[ℂ] H₁)) := by
      have heq : (fun i : Fin n ↦ LinearMap.range (Q i : H₁ →ₗ[ℂ] H₁)) =
          (fun i : Fin n ↦ Submodule.span ℂ {α₁ i}) := funext hQ_range
      rw [heq]
      exact isInternal_span_singleton_of_linearIndependent hα₁_lin hα₁_span
    have hQ_comp : IsComplete Q :=
      (isComplete_iff_directSum_range hQ_tuple).mpr hQ_int
    let A₀ : H₁ →L[ℂ] H₁ := ∑ i : Fin n, Q i
    have hA₀_nn : 0 ≤ A₀ := Finset.sum_nonneg fun i _ ↦ (hQ_tuple.isStarProjection i).nonneg
    have hA₀_unit : IsUnit A₀ := hQ_comp.hasInvertibleSum.2
    let K₀ : H₁ →L[ℂ] H₁ := A₀ ^ (-(1 / 2 : ℝ))
    let S₀ : H₁ →L[ℂ] H₁ := CFC.sqrt A₀
    have hK₀_nn : 0 ≤ K₀ := CFC.rpow_nonneg
    have hK₀_sa : IsSelfAdjoint K₀ := hK₀_nn.isSelfAdjoint
    have hK₀_sq : K₀ * K₀ = (↑hQ_comp.sumUnit⁻¹ : H₁ →L[ℂ] H₁) := by
      have hA₀_eq : A₀ = (hQ_comp.sumUnit : H₁ →L[ℂ] H₁) := hQ_comp.coe_sumUnit.symm
      dsimp only [K₀]
      rw [← CFC.rpow_add hA₀_unit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, hA₀_eq]
      exact CFC.rpow_neg_one_eq_inv hQ_comp.sumUnit (hA₀_eq ▸ hA₀_nn)
    obtain ⟨hS₀_K₀, hK₀_S₀⟩ := sqrt_mul_rpow_neg_half hA₀_nn hA₀_unit
    have hK₀_ortho : Orthonormal ℂ (fun i : Fin n ↦ K₀ (α₁ i)) := by
      have hinner : ∀ i j : Fin n, ⟪K₀ (α₁ i), K₀ (α₁ j)⟫_ℂ = if i = j then 1 else 0 := fun i j ↦ by
        have hQi_self : Q i (α₁ i) = α₁ i := by
          simp [Q, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hα₁_norm i]
        have hQj_self : Q j (α₁ j) = α₁ j := by
          simp [Q, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hα₁_norm j]
        calc ⟪K₀ (α₁ i), K₀ (α₁ j)⟫_ℂ
            = ⟪α₁ i, K₀.adjoint (K₀ (α₁ j))⟫_ℂ := (K₀.adjoint_inner_right _ _).symm
          _ = ⟪α₁ i, (K₀ * K₀) (α₁ j)⟫_ℂ := by
                rw [← K₀.star_eq_adjoint, hK₀_sa.star_eq]; rfl
          _ = ⟪Q i (α₁ i), ((↑hQ_comp.sumUnit⁻¹ : H₁ →L[ℂ] H₁) * Q j) (α₁ j)⟫_ℂ := by
                rw [hK₀_sq, hQi_self, mul_apply_eq_comp, hQj_self]
          _ = ⟪α₁ i, (Q i * (↑hQ_comp.sumUnit⁻¹ : H₁ →L[ℂ] H₁) * Q j) (α₁ j)⟫_ℂ := by
                rw [← (Q i).adjoint_inner_right, ← (Q i).star_eq_adjoint,
                  (hQ_tuple.isStarProjection i).isSelfAdjoint.star_eq]
                simp only [mul_assoc, mul_apply_eq_comp]
          _ = if i = j then 1 else 0 := by
                by_cases hij : i = j
                · subst hij
                  rw [hQ_comp.mul_inv_sum_mul_self hQ_comp.coe_sumUnit i, hQi_self,
                    inner_self_eq_norm_sq_to_K, hα₁_norm i]
                  simp
                · rw [hQ_comp.mul_inv_sum_mul_of_ne hQ_comp.coe_sumUnit hij, zero_apply,
                    inner_zero_right, ite_eq_right]
                  intro heq; exact absurd heq hij
      refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
      · have hsq_c : ((‖K₀ (α₁ i)‖ ^ 2 : ℝ) : ℂ) = 1 := by
          simpa [inner_self_eq_norm_sq_to_K] using hinner i i
        have hsq : ‖K₀ (α₁ i)‖ ^ 2 = 1 := by exact_mod_cast hsq_c
        nlinarith [norm_nonneg (K₀ (α₁ i))]
      · dsimp only
        rw [hinner i j, ite_eq_right]
        intro heq; exact absurd heq hij
    let K₁ : H →L[ℂ] H := H₁.subtypeL.comp (K₀.comp H₁.orthogonalProjectionOnto)
    let K : H →L[ℂ] H := K₁ + H₁ᗮ.starProjection
    let Kinv : H →L[ℂ] H :=
      H₁.subtypeL.comp (S₀.comp H₁.orthogonalProjectionOnto) + H₁ᗮ.starProjection
    have hK₁_pos : K₁.IsPositive := by
      refine isPositive_def.mpr ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
      · have hK₀_sym : K₀.IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hK₀_sa
        change ⟪(K₀ (H₁.orthogonalProjectionOnto u) : H), v⟫_ℂ =
          ⟪u, (K₀ (H₁.orthogonalProjectionOnto v) : H)⟫_ℂ
        calc ⟪(K₀ (H₁.orthogonalProjectionOnto u) : H), v⟫_ℂ
            = ⟪K₀ (H₁.orthogonalProjectionOnto u), H₁.orthogonalProjectionOnto v⟫_ℂ :=
                (H₁.inner_orthogonalProjectionOnto_eq_of_mem_left _ v).symm
          _ = ⟪H₁.orthogonalProjectionOnto u, K₀ (H₁.orthogonalProjectionOnto v)⟫_ℂ :=
                hK₀_sym _ _
          _ = ⟪u, (K₀ (H₁.orthogonalProjectionOnto v) : H)⟫_ℂ :=
                H₁.inner_orthogonalProjectionOnto_eq_of_mem_right _ u
      · have hK₀_pos : K₀.IsPositive := nonneg_iff_isPositive.mp hK₀_nn
        change 0 ≤ RCLike.re ⟪(K₀ (H₁.orthogonalProjectionOnto u) : H), u⟫_ℂ
        rw [← H₁.inner_orthogonalProjectionOnto_eq_of_mem_left]
        exact hK₀_pos.re_inner_nonneg_left _
    have hK_pos_prop : K.IsPositive :=
      hK₁_pos.add (IsPositive.of_isStarProjection isStarProjection_starProjection)
    have hK_nn : 0 ≤ K := nonneg_iff_isPositive.mpr hK_pos_prop
    have hKKinv : K * Kinv = 1 := by
      ext u
      have hproj_sum : H₁.starProjection u + H₁ᗮ.starProjection u = u :=
        H₁.starProjection_add_starProjection_orthogonal u
      have horth_mem : ∀ w : H₁, H₁.orthogonalProjectionOnto (w : H) = w := fun w ↦
        H₁.orthogonalProjectionOnto_mem_subspace_eq_self w
      have horth_perp : H₁.orthogonalProjectionOnto (H₁ᗮ.starProjection u) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_zero]
        exact H₁.starProjection_apply_eq_zero_iff.mpr (H₁ᗮ.starProjection_apply_mem u)
      have hperp_sub : ∀ w : H₁, H₁ᗮ.starProjection (w : H) = 0 := fun w ↦ by
        rw [Submodule.starProjection_orthogonal_val, H₁.starProjection_eq_self_iff.mpr w.2,
          sub_self]
      have hperp_idem : H₁ᗮ.starProjection (H₁ᗮ.starProjection u) = H₁ᗮ.starProjection u :=
        Submodule.starProjection_eq_self_iff.mpr (H₁ᗮ.starProjection_apply_mem u)
      have hK₀S₀_u : (K₀ * S₀) (H₁.orthogonalProjectionOnto u) =
          H₁.orthogonalProjectionOnto u := by
        rw [hK₀_S₀, one_apply_eq_self]
      change K (Kinv u) = u
      simp only [K, K₁, Kinv, add_apply, comp_apply, Submodule.subtypeL_apply, map_add, horth_perp,
        map_zero, add_zero, horth_mem, hperp_sub, zero_add, hperp_idem]
      change ((K₀ * S₀) (H₁.orthogonalProjectionOnto u) : H) + H₁ᗮ.starProjection u = u
      rw [hK₀S₀_u, Submodule.coe_orthogonalProjectionOnto_apply, hproj_sum]
    have hKinvK : Kinv * K = 1 := by
      ext u
      have hproj_sum : H₁.starProjection u + H₁ᗮ.starProjection u = u :=
        H₁.starProjection_add_starProjection_orthogonal u
      have horth_mem : ∀ w : H₁, H₁.orthogonalProjectionOnto (w : H) = w := fun w ↦
        H₁.orthogonalProjectionOnto_mem_subspace_eq_self w
      have horth_perp : H₁.orthogonalProjectionOnto (H₁ᗮ.starProjection u) = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_zero]
        exact H₁.starProjection_apply_eq_zero_iff.mpr (H₁ᗮ.starProjection_apply_mem u)
      have hperp_sub : ∀ w : H₁, H₁ᗮ.starProjection (w : H) = 0 := fun w ↦ by
        rw [Submodule.starProjection_orthogonal_val, H₁.starProjection_eq_self_iff.mpr w.2,
          sub_self]
      have hperp_idem : H₁ᗮ.starProjection (H₁ᗮ.starProjection u) = H₁ᗮ.starProjection u :=
        Submodule.starProjection_eq_self_iff.mpr (H₁ᗮ.starProjection_apply_mem u)
      have hS₀K₀_u : (S₀ * K₀) (H₁.orthogonalProjectionOnto u) =
          H₁.orthogonalProjectionOnto u := by
        rw [hS₀_K₀, one_apply_eq_self]
      change Kinv (K u) = u
      simp only [K, K₁, Kinv, add_apply, comp_apply, Submodule.subtypeL_apply, map_add, horth_perp,
        map_zero, add_zero, horth_mem, hperp_sub, zero_add, hperp_idem]
      change ((S₀ * K₀) (H₁.orthogonalProjectionOnto u) : H) + H₁ᗮ.starProjection u = u
      rw [hS₀K₀_u, Submodule.coe_orthogonalProjectionOnto_apply, hproj_sum]
    have hK_unit : IsUnit K := isUnit_iff_exists.mpr ⟨Kinv, hKKinv, hKinvK⟩
    let γ : Fin n → H := fun i ↦ K (α i)
    have hγ_eq : ∀ i : Fin n, γ i = (K₀ (α₁ i) : H) := fun i ↦ by
      have horth : H₁.orthogonalProjectionOnto (α i) = α₁ i :=
        H₁.orthogonalProjectionOnto_mem_subspace_eq_self (α₁ i)
      have hstar : H₁.starProjection (α i) = α i := by
        rw [← H₁.coe_orthogonalProjectionOnto_apply, horth]
      have hperp : H₁ᗮ.starProjection (α i) = 0 := by
        rw [Submodule.starProjection_orthogonal_val, hstar, sub_self]
      change (K₀ (H₁.orthogonalProjectionOnto (α i)) : H) + H₁ᗮ.starProjection (α i) =
        (K₀ (α₁ i) : H)
      rw [horth, hperp, add_zero]
    have hγ_ortho : Orthonormal ℂ γ := by
      refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
      · rw [hγ_eq i, Submodule.norm_coe]
        exact hK₀_ortho.1 i
      · dsimp only
        rw [hγ_eq i, hγ_eq j]
        exact hK₀_ortho.2 hij
    exact ⟨K, γ, hK_nn, hK_unit, hγ_ortho, fun _ ↦ rfl⟩
  · refine ⟨1, α, zero_le_one, isUnit_one, ⟨hunit, fun {i j} hij ↦ ?_⟩, fun _ ↦ rfl⟩
    exact absurd (Fin.ext (by omega)) hij

/-- **Corollary 3.9(2)** (`\label{coro4d}`, repaired subscript $\beta_i$): given unit vectors
$\alpha_1, \dots, \alpha_n \in H$ and $\varepsilon \in (0, 1)$ satisfying
$|\langle \alpha_i, \alpha_j \rangle| < \frac{\varepsilon}{2(n - 1)}$ for all $i < j$, there
exists an orthonormal $n$-tuple $(\beta_1, \dots, \beta_n)$ in $H$ such that
$\|\alpha_i - \beta_i\| < 2\varepsilon$ for every $i$. -/
theorem exists_orthonormal_norm_sub_lt_of_inner_lt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {α : Fin n → H}
    (hunit : ∀ i : Fin n, ‖α i‖ = 1) {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hinner : ∀ i j : Fin n, i < j → ‖⟪α i, α j⟫_ℂ‖ < ε / (2 * ((n : ℝ) - 1))) :
    ∃ β : Fin n → H, Orthonormal ℂ β ∧ ∀ i : Fin n, ‖α i - β i‖ < 2 * ε := by
  by_cases hn2 : 2 ≤ n
  · have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    let P : Fin n → (H →L[ℂ] H) := fun i ↦ InnerProductSpace.rankOne ℂ (α i) (α i)
    have hP_proj : ∀ i : Fin n, IsStarProjection (P i) :=
      fun i ↦ InnerProductSpace.isStarProjection_rankOne_self (hunit i)
    have hP_ne0 : ∀ i : Fin n, P i ≠ 0 := fun i h0 ↦ by
      have hself : P i (α i) = α i := by
        simp [P, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hunit i]
      have h0_val : P i (α i) = 0 := by simp [h0]
      have hnorm : ‖α i‖ = 0 := by rw [← hself, h0_val, norm_zero]
      linarith [hunit i]
    have hP_ne1 : ∀ i : Fin n, P i ≠ 1 := fun i h1 ↦ by
      obtain ⟨j, hij⟩ : ∃ j : Fin n, j ≠ i := by
        by_cases hi0 : i.val = 0
        · refine ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
        · refine ⟨⟨0, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; exact hi0 h.symm⟩
      have hval : P i (α j) = α j := by simp [h1]
      change ⟪α i, α j⟫_ℂ • α i = α j at hval
      have hnorm_eq : ‖⟪α i, α j⟫_ℂ‖ = 1 := by
        have h := congrArg norm hval
        rw [norm_smul, hunit i, mul_one, hunit j] at h
        exact h
      have hlt : ‖⟪α i, α j⟫_ℂ‖ < ε / (2 * ((n : ℝ) - 1)) := by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [← Complex.norm_conj, inner_conj_symm]
          exact hinner j i hlt
        · exact hinner i j hgt
      have hle_half : ε / (2 * ((n : ℝ) - 1)) < 1 / 2 := by
        have h2ge : 2 ≤ 2 * ((n : ℝ) - 1) := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
          linarith
        have hdiv_le : ε / (2 * ((n : ℝ) - 1)) ≤ ε / 2 :=
          div_le_div_of_nonneg_left hε_pos.le (by norm_num) h2ge
        linarith
      linarith
    have hP_tuple : IsProjectionTuple P :=
      ⟨hn2, fun i ↦ ⟨hP_proj i, hP_ne0 i, hP_ne1 i⟩⟩
    have hoff : ∀ i j : Fin n, i < j → ‖P i * P j‖ < ε / (2 * ((n : ℝ) - 1)) := fun i j hij ↦ by
      have hle : ‖P i * P j‖ ≤ ‖⟪α i, α j⟫_ℂ‖ := by
        refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
        have hcomp : (P i * P j) x = (⟪α j, x⟫_ℂ * ⟪α i, α j⟫_ℂ) • α i := by
          change P i (P j x) = _
          simp only [P, InnerProductSpace.rankOne_apply, map_smul, smul_smul, mul_comm]
        rw [hcomp, norm_smul, norm_mul, hunit i, mul_one]
        calc ‖⟪α j, x⟫_ℂ‖ * ‖⟪α i, α j⟫_ℂ‖
            ≤ (‖α j‖ * ‖x‖) * ‖⟪α i, α j⟫_ℂ‖ :=
              mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
          _ = ‖⟪α i, α j⟫_ℂ‖ * ‖x‖ := by rw [hunit j, one_mul, mul_comm]
      exact hle.trans_lt (hinner i j hij)
    obtain ⟨P', hP'_tuple, hP'_orth, hP_dist⟩ :=
      exists_orthogonal_projectionTuple_norm_sub_lt hP_tuple hε_pos hε_lt hoff
    let β' : Fin n → H := fun i ↦ P' i (α i)
    have hβ'_dist : ∀ i : Fin n, ‖α i - β' i‖ < ε := fun i ↦ by
      have hself : P i (α i) = α i := by
        simp [P, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hunit i]
      calc ‖α i - β' i‖ = ‖(P i - P' i) (α i)‖ := by rw [sub_apply, hself]
        _ ≤ ‖P i - P' i‖ * ‖α i‖ := (P i - P' i).le_opNorm (α i)
        _ = ‖P i - P' i‖ := by rw [hunit i, mul_one]
        _ < ε := hP_dist i
    have hβ'_pos : ∀ i : Fin n, 0 < ‖β' i‖ := fun i ↦ by
      have htri : ‖α i‖ ≤ ‖α i - β' i‖ + ‖β' i‖ := norm_le_norm_sub_add (α i) (β' i)
      linarith [hunit i, hβ'_dist i]
    have hβ'_orth : ∀ i j : Fin n, i ≠ j → ⟪β' i, β' j⟫_ℂ = 0 := fun i j hij ↦ by
      dsimp only [β']
      calc ⟪P' i (α i), P' j (α j)⟫_ℂ
          = ⟪α i, (P' i).adjoint (P' j (α j))⟫_ℂ := ((P' i).adjoint_inner_right _ _).symm
        _ = ⟪α i, (P' i * P' j) (α j)⟫_ℂ := by
              rw [← (P' i).star_eq_adjoint, (hP'_tuple.isStarProjection i).isSelfAdjoint.star_eq]
              rfl
        _ = 0 := by rw [hP'_orth i j hij, zero_apply, inner_zero_right]
    let β : Fin n → H := fun i ↦ ((‖β' i‖⁻¹ : ℝ) : ℂ) • β' i
    have hβ_ortho : Orthonormal ℂ β := by
      refine ⟨fun i ↦ ?_, fun {i j} hij ↦ ?_⟩
      · dsimp only [β]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hβ'_pos i).le),
          inv_mul_cancel₀ (hβ'_pos i).ne']
      · dsimp only [β]
        rw [inner_smul_left, inner_smul_right, hβ'_orth i j hij, mul_zero, mul_zero]
    have hβ_dist : ∀ i : Fin n, ‖α i - β i‖ < 2 * ε := fun i ↦ by
      have hsub_norm : ‖β' i - β i‖ = |1 - ‖β' i‖| := by
        have hid : β' i - β i = (((1 - ‖β' i‖⁻¹ : ℝ) : ℂ)) • β' i := by
          dsimp only [β]; rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        rw [hid, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        nth_rw 2 [← abs_of_pos (hβ'_pos i)]
        rw [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ (hβ'_pos i).ne', abs_sub_comm]
      have hnorm_diff : |1 - ‖β' i‖| ≤ ‖α i - β' i‖ := by
        rw [← hunit i, abs_sub_comm]
        exact (abs_norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)
      calc ‖α i - β i‖ ≤ ‖α i - β' i‖ + ‖β' i - β i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖α i - β' i‖ + |1 - ‖β' i‖| := by rw [hsub_norm]
        _ ≤ ‖α i - β' i‖ + ‖α i - β' i‖ := add_le_add_right hnorm_diff _
        _ < 2 * ε := by linarith [hβ'_dist i]
    exact ⟨β, hβ_ortho, hβ_dist⟩
  · refine ⟨α, ⟨hunit, fun {i j} hij ↦ absurd (Fin.ext (by omega)) hij⟩, fun i ↦ ?_⟩
    simpa [sub_self, norm_zero] using mul_pos (by norm_num : (0 : ℝ) < 2) hε_pos

/-- **Counterexample to the literal subscript $\beta_j$ in Corollary 3.9(2)** (`\label{coro4d}`,
`main.tex` line 708, `README.md#formalization-notes`): in $\mathbb{C}^2$
(`EuclideanSpace ℂ (Fin 2)`), the standard
orthonormal basis `(e₀, e₁)` with `ε = 1 / 4 ∈ (0, 1)` satisfies all hypotheses of
Corollary 3.9(2), yet there is no orthonormal pair `(β₀, β₁)` satisfying
`∀ i j : Fin 2, ‖α i - β j‖ < 2 * ε` (since `‖α 0 - β 0‖ < 1 / 2` and `‖α 0 - β 1‖ < 1 / 2`
would force `‖β 0 - β 1‖ < 1`, contradicting `‖β 0 - β 1‖ = √2`). -/
theorem counterexample_coro4d_literal_target :
    let H := EuclideanSpace ℂ (Fin 2)
    let α : Fin 2 → H := fun i ↦ EuclideanSpace.single i (1 : ℂ)
    let ε : ℝ := 1 / 4
    LinearIndependent ℂ α ∧
    (∀ i, ‖α i‖ = 1) ∧
    (0 < ε ∧ ε < 1) ∧
    (∀ i j : Fin 2, i < j → ‖⟪α i, α j⟫_ℂ‖ < ε / (2 * ((2 : ℝ) - 1))) ∧
    ¬ ∃ β : Fin 2 → H, Orthonormal ℂ β ∧ ∀ i j : Fin 2, ‖α i - β j‖ < 2 * ε := by
  intro H α ε
  have hunit : ∀ i : Fin 2, ‖α i‖ = 1 := fun i ↦ by
    dsimp only [α, EuclideanSpace.single]
    rw [PiLp.norm_single, norm_one]
  have horth_α : Orthonormal ℂ α := by
    refine ⟨hunit, fun {i j} hij ↦ ?_⟩
    dsimp only [α]
    rw [EuclideanSpace.inner_single_left]
    simp [hij.symm]
  refine ⟨horth_α.linearIndependent, hunit, ⟨by norm_num, by norm_num⟩, fun i j hij ↦ ?_, ?_⟩
  · rw [horth_α.2 hij.ne, norm_zero]
    dsimp only [ε]
    norm_num
  · rintro ⟨β, hβ_ortho, hclose⟩
    have h00 : ‖α 0 - β 0‖ < 1 / 2 := by
      have h := hclose 0 0; dsimp only [ε] at h; linarith
    have h01 : ‖α 0 - β 1‖ < 1 / 2 := by
      have h := hclose 0 1; dsimp only [ε] at h; linarith
    have htri : ‖β 0 - β 1‖ < 1 := by
      have hid : β 0 - β 1 = (β 0 - α 0) + (α 0 - β 1) := by abel
      calc ‖β 0 - β 1‖ ≤ ‖β 0 - α 0‖ + ‖α 0 - β 1‖ := hid ▸ norm_add_le _ _
        _ = ‖α 0 - β 0‖ + ‖α 0 - β 1‖ := by rw [norm_sub_rev]
        _ < 1 / 2 + 1 / 2 := add_lt_add h00 h01
        _ = 1 := by norm_num
    have hsq2 : ‖β 0 - β 1‖ ^ 2 = 2 := by
      have h01_orth : ⟪β 0, β 1⟫_ℂ = 0 := hβ_ortho.2 (by decide)
      have hsq : ‖β 0 - β 1‖ ^ 2 = ‖β 0‖ ^ 2 + ‖β 1‖ ^ 2 := by
        have h0neg : ⟪β 0, -β 1⟫_ℂ = 0 := by simp [h01_orth]
        simpa only [sq, sub_eq_add_neg, norm_neg] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (β 0) (-β 1) h0neg
      rw [hsq, hβ_ortho.1 0, hβ_ortho.1 1]
      norm_num
    nlinarith [norm_nonneg (β 0 - β 1)]

end HilbertOrthonormalize

/-! ### Section 3.4: Quantitative Completeness Criterion and Perturbation Openness
(Theorem 3.10 and Corollary 3.11) -/

section Theorem3_10_Corollary3_11

/-- **Theorem 3.10**: let $(P_1, \dots, P_n) \in \mathbf{P}_n(\mathcal{A})$.
Then $(P_1, \dots, P_n)$ is completeSpace in $\mathcal{A}$ if and only if $A = \sum_{i=1}^n P_i$ is
invertible (`u : Aˣ`, `(u : A) = ∑ i, P i`) and
$\|P_i A^{-1} P_j\| < \big[(n - 1) \|A^{-1}\| \|A\|^2\big]^{-1}$ for all $i \neq j$. -/
theorem isComplete_iff_exists_unit_sum_and_norm_mul_inv_mul_lt {A : Type*} [CStarAlgebra A]
    {n : ℕ} {P : Fin n → A} (hP : IsProjectionTuple P) :
    IsComplete P ↔
      ∃ u : Aˣ, (u : A) = ∑ i, P i ∧ ∀ i j : Fin n, i ≠ j →
        ‖P i * (↑u⁻¹ : A) * P j‖ < (((n : ℝ) - 1) * ‖(↑u⁻¹ : A)‖ * ‖(u : A)‖ ^ 2)⁻¹ := by
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have : Nontrivial A := hP.nontrivial
  have hn2 : 2 ≤ n := hP.two_le
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  constructor
  · intro hcomp
    obtain ⟨u, hu_eq, hmul0⟩ := ((isComplete_tfae hP).out 1 7).mp hcomp
    have hu_pos : 0 < ‖(u : A)‖ := Units.norm_pos u
    have huinv_pos : 0 < ‖(↑u⁻¹ : A)‖ := Units.norm_pos u⁻¹
    refine ⟨u, hu_eq, fun i j hij ↦ ?_⟩
    rw [hmul0 i j hij, norm_zero, inv_pos]
    positivity
  · rintro ⟨u, hu_eq, hbound⟩
    let A_sum : A := ∑ i, P i
    have hA_eq : A_sum = (u : A) := hu_eq.symm
    have hA_nn : 0 ≤ A_sum := Finset.sum_nonneg fun i _ ↦ (hP.isStarProjection i).nonneg
    have hA_unit : IsUnit A_sum := hA_eq ▸ u.isUnit
    have hA_norm_pos : 0 < ‖A_sum‖ := hA_eq ▸ Units.norm_pos u
    have huinv_pos : 0 < ‖(↑u⁻¹ : A)‖ := Units.norm_pos u⁻¹
    let C : A := A_sum ^ (-(1 / 2 : ℝ))
    let S : A := CFC.sqrt A_sum
    have hC_nn : 0 ≤ C := CFC.rpow_nonneg
    have hC_sa : IsSelfAdjoint C := hC_nn.isSelfAdjoint
    have hS_nn : 0 ≤ S := CFC.sqrt_nonneg A_sum
    have hS_sa : IsSelfAdjoint S := hS_nn.isSelfAdjoint
    obtain ⟨hSC, hCS⟩ := sqrt_mul_rpow_neg_half hA_nn hA_unit
    have hS_sq : S * S = A_sum := CFC.sqrt_mul_sqrt_self A_sum hA_nn
    have hC_sq : C * C = (↑u⁻¹ : A) := by
      have hu_nn : 0 ≤ (u : A) := hA_eq ▸ hA_nn
      dsimp only [C]
      rw [hA_eq, ← CFC.rpow_add u.isUnit, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num]
      exact CFC.rpow_neg_one_eq_inv u hu_nn
    have hC_norm_sq : ‖C‖ ^ 2 = ‖(↑u⁻¹ : A)‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hC_sa.star_eq, hC_sq]
    have hS_norm_sq : ‖S‖ ^ 2 = ‖A_sum‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hS_sa.star_eq, hS_sq]
    let T : Fin n → A := fun i ↦ C * P i * C
    have hT_nn : ∀ i : Fin n, 0 ≤ T i := fun i ↦ by
      dsimp only [T]
      nth_rw 2 [← hC_sa.star_eq]
      exact star_right_conjugate_nonneg (hP.isStarProjection i).nonneg C
    let ρ : ℝ := ‖A_sum‖⁻¹
    have hρ_pos : 0 < ρ := inv_pos.mpr hA_norm_pos
    have hρ_le : ∀ i : Fin n, ENNReal.ofReal ρ ≤ spectralLowerBound (T i) := fun i ↦ by
      let B : A := S * P i * S
      have hB_nn : 0 ≤ B := by
        dsimp only [B]
        nth_rw 2 [← hS_sa.star_eq]
        exact star_right_conjugate_nonneg (hP.isStarProjection i).nonneg S
      have hB_ne0 : B ≠ 0 := fun hB0 ↦ hP.ne_zero i <| calc
        P i = (C * S) * P i * (S * C) := by rw [hCS, hSC, one_mul, mul_one]
        _ = C * B * C := by dsimp only [B]; simp only [mul_assoc]
        _ = 0 := by rw [hB0, mul_zero, zero_mul]
      have hTBT : T i * B * T i = T i := by
        dsimp only [T, B]
        calc (C * P i * C) * (S * P i * S) * (C * P i * C)
            = C * P i * (C * S) * P i * (S * C) * P i * C := by simp only [mul_assoc]
          _ = C * (P i * P i * P i) * C := by rw [hCS, hSC, mul_one, mul_one]; simp only [mul_assoc]
          _ = C * P i * C := by
                rw [(hP.isStarProjection i).isIdempotentElem.eq,
                  (hP.isStarProjection i).isIdempotentElem.eq]
      have hB_norm_le : ‖B‖ ≤ ‖A_sum‖ := by
        have hpi_le1 : ‖P i‖ ≤ 1 := norm_le_one_of_isStarProjection (hP.isStarProjection i)
        calc ‖S * P i * S‖ ≤ ‖S * P i‖ * ‖S‖ := norm_mul_le _ _
          _ ≤ (‖S‖ * ‖P i‖) * ‖S‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (‖S‖ * 1) * ‖S‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpi_le1 (norm_nonneg _)) (norm_nonneg _)
          _ = ‖S‖ ^ 2 := by ring
          _ = ‖A_sum‖ := hS_norm_sq
      have hlow := inv_norm_le_spectralLowerBound_of_mul_mul_eq (hT_nn i) hB_nn hB_ne0 hTBT
      have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB_ne0
      have hle_ofReal : ENNReal.ofReal ρ ≤ (ENNReal.ofReal ‖B‖)⁻¹ := by
        rw [← ENNReal.ofReal_inv_of_pos hB_pos]
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ hB_pos hB_norm_le)
      exact hle_ofReal.trans hlow
    have hTiTj_lt : ∀ i j : Fin n, i ≠ j → ‖T i * T j‖ < ((n : ℝ) - 1)⁻¹ * ρ ^ 2 :=
      fun i j hij ↦ by
        have hTiTj_eq : T i * T j = C * (P i * (↑u⁻¹ : A) * P j) * C := by
          dsimp only [T]
          calc (C * P i * C) * (C * P j * C)
              = C * (P i * (C * C) * P j) * C := by simp only [mul_assoc]
            _ = C * (P i * (↑u⁻¹ : A) * P j) * C := by rw [hC_sq]
        have hbound_ij := hbound i j hij
        calc ‖T i * T j‖ = ‖C * (P i * (↑u⁻¹ : A) * P j) * C‖ := by rw [hTiTj_eq]
          _ ≤ ‖C * (P i * (↑u⁻¹ : A) * P j)‖ * ‖C‖ := norm_mul_le _ _
          _ ≤ (‖C‖ * ‖P i * (↑u⁻¹ : A) * P j‖) * ‖C‖ :=
                mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ = ‖C‖ ^ 2 * ‖P i * (↑u⁻¹ : A) * P j‖ := by ring
          _ = ‖(↑u⁻¹ : A)‖ * ‖P i * (↑u⁻¹ : A) * P j‖ := by rw [hC_norm_sq]
          _ < ‖(↑u⁻¹ : A)‖ * (((n : ℝ) - 1) * ‖(↑u⁻¹ : A)‖ * ‖(u : A)‖ ^ 2)⁻¹ :=
                mul_lt_mul_of_pos_left hbound_ij huinv_pos
          _ = ((n : ℝ) - 1)⁻¹ * ρ ^ 2 := by
                rw [← hA_eq]
                dsimp only [ρ]
                field_simp [hn1_pos.ne', huinv_pos.ne', hA_norm_pos.ne']
    let offPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hoff_ne : offPairs.Nonempty := offPairs_nonempty hn2
    let δ : ℝ := offPairs.sup' hoff_ne fun p ↦ ‖T p.1 * T p.2‖
    have hδ_bound : ∀ i j : Fin n, i ≠ j → ‖T i * T j‖ ≤ δ := fun i j hij ↦
      Finset.le_sup' (fun p : Fin n × Fin n ↦ ‖T p.1 * T p.2‖)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)
    have hδ_lt : δ < ((n : ℝ) - 1)⁻¹ * ρ ^ 2 :=
      (Finset.sup'_lt_iff hoff_ne).mpr fun p hp ↦
        hTiTj_lt p.1 p.2 (Finset.mem_filter.mp hp).2
    obtain ⟨-, -, -, -, hindep, hsup_eq⟩ :=
      spectrum_sum_sq_subset_and_directSum_of_offDiag_lt hn2 hT_nn hρ_pos hρ_le hδ_bound hδ_lt
    have hT_sum : ∑ i : Fin n, T i = 1 := by
      calc ∑ i : Fin n, C * P i * C
          = C * (∑ i : Fin n, P i) * C := by rw [Finset.mul_sum, Finset.sum_mul]
        _ = C * (S * S) * C := by rw [hS_sq]
        _ = (C * S) * (S * C) := by simp only [mul_assoc]
        _ = 1 := by rw [hCS, hSC, mul_one]
    have hT_decomp : IsDirectSumDecomposition T := by
      refine isDirectSumDecomposition_iff.mpr ⟨hindep, ?_⟩
      rw [hsup_eq, hT_sum, eq_top_iff]
      intro x _
      exact ⟨x, one_mul x⟩
    let uS : Aˣ := ⟨S, C, hSC, hCS⟩
    have hP_ideal : ∀ i : Fin n, rightIdealSubmodule (P i) =
        (rightIdealSubmodule (T i)).map (LinearMap.mul ℂ A (uS : A)) := fun i ↦ by
      rw [map_mul_rightIdealSubmodule]
      ext x
      simp only [mem_rightIdealSubmodule_iff]
      refine ⟨fun ⟨y, hy⟩ ↦ ⟨S * y, ?_⟩, fun ⟨y, hy⟩ ↦ ⟨C * y, ?_⟩⟩
      · change (S * (C * P i * C)) * (S * y) = x
        calc (S * (C * P i * C)) * (S * y)
            = (S * C) * P i * (C * S) * y := by simp only [mul_assoc]
          _ = P i * y := by rw [hSC, hCS, one_mul, mul_one]
          _ = x := hy
      · calc P i * (C * y)
            = ((S * C) * P i * C) * y := by rw [hSC, one_mul]; simp only [mul_assoc]
          _ = ((uS : A) * T i) * y := by dsimp only [uS, T]; simp only [mul_assoc]
          _ = x := hy
    exact ⟨hP, isDirectSumDecomposition_of_unit_mul hT_decomp uS hP_ideal⟩

/-- **Corollary 3.11**: let $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$
with $A = \sum_{i=1}^n P_i$, and let $(P'_1, \dots, P'_n) \in \mathbf{P}_n(\mathcal{A})$. If
$\|P_i - P'_i\| < \big[4 n^2 (n - 1) \|A^{-1}\|^2 (n \|A^{-1}\| + 1)\big]^{-1}$ for every $i$,
then $(P'_1, \dots, P'_n) \in \mathbf{PC}_n(\mathcal{A})$. -/
theorem IsComplete.isComplete_of_norm_sub_lt {A : Type*} [CStarAlgebra A] {n : ℕ}
    {P P' : Fin n → A} (hP : IsComplete P) (hP' : IsProjectionTuple P')
    (hclose : ∀ i : Fin n, ‖P i - P' i‖ <
      (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ‖(↑hP.sumUnit⁻¹ : A)‖ ^ 2 *
        ((n : ℝ) * ‖(↑hP.sumUnit⁻¹ : A)‖ + 1))⁻¹) :
    IsComplete P' := by
  have : Nontrivial A := hP.1.nontrivial
  let uA : Aˣ := hP.sumUnit
  let A_sum : A := (uA : A)
  let Ainv : A := (↑uA⁻¹ : A)
  let B : A := ∑ i, P' i
  have hn2 : 2 ≤ n := hP.1.two_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn2_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hAinv_pos : 0 < ‖Ainv‖ := Units.norm_pos uA⁻¹
  have hA_le_n : ‖A_sum‖ ≤ (n : ℝ) := calc
    ‖A_sum‖ = ‖∑ i : Fin n, P i‖ := by dsimp only [A_sum, uA]; rw [hP.coe_sumUnit]
    _ ≤ ∑ _i : Fin n, ‖P _i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ norm_le_one_of_isStarProjection (hP.1.isStarProjection i)
    _ = (n : ℝ) := by simp
  have hB_le_n : ‖B‖ ≤ (n : ℝ) := calc
    ‖B‖ = ‖∑ i : Fin n, P' i‖ := rfl
    _ ≤ ∑ _i : Fin n, ‖P' _i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ norm_le_one_of_isStarProjection (hP'.isStarProjection i)
    _ = (n : ℝ) := by simp
  have hnAinv_ge1 : 1 ≤ (n : ℝ) * ‖Ainv‖ := calc
    (1 : ℝ) = ‖(1 : A)‖ := norm_one.symm
    _ = ‖A_sum * Ainv‖ := by rw [uA.mul_inv]
    _ ≤ ‖A_sum‖ * ‖Ainv‖ := norm_mul_le _ _
    _ ≤ (n : ℝ) * ‖Ainv‖ := mul_le_mul_of_nonneg_right hA_le_n hAinv_pos.le
  let δ : ℝ := (4 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ‖Ainv‖ ^ 2 * ((n : ℝ) * ‖Ainv‖ + 1))⁻¹
  have hδ_pos : 0 < δ := by positivity
  have hAB_lt_nδ : ‖A_sum - B‖ < (n : ℝ) * δ := calc
    ‖A_sum - B‖ = ‖∑ i : Fin n, (P i - P' i)‖ := by
          dsimp only [A_sum, uA]; rw [hP.coe_sumUnit, Finset.sum_sub_distrib]
    _ ≤ ∑ i : Fin n, ‖P i - P' i‖ := norm_sum_le _ _
    _ < ∑ _i : Fin n, δ := Finset.sum_lt_sum_of_nonempty
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun i _ ↦ hclose i
    _ = (n : ℝ) * δ := by simp
  have hnδ_le : (n : ℝ) * δ ≤ (2 * ‖Ainv‖)⁻¹ := by
    have hprod_eq : (n : ℝ) * δ =
        (4 * (n : ℝ) * ((n : ℝ) - 1) * ‖Ainv‖ ^ 2 * ((n : ℝ) * ‖Ainv‖ + 1))⁻¹ := by
      dsimp only [δ]
      field_simp [hn_pos.ne', hn1_pos.ne', hAinv_pos.ne']
    rw [hprod_eq]
    refine inv_anti₀ (by positivity) ?_
    calc 2 * ‖Ainv‖
        ≤ 4 * ((n : ℝ) - 1) * ((n : ℝ) * ‖Ainv‖ + 1) * ((n : ℝ) * ‖Ainv‖) * ‖Ainv‖ := by
          have h1 : (2 : ℝ) ≤ 4 * ((n : ℝ) - 1) * ((n : ℝ) * ‖Ainv‖ + 1) := by nlinarith
          have h2 : 2 * ‖Ainv‖ ≤ (4 * ((n : ℝ) - 1) * ((n : ℝ) * ‖Ainv‖ + 1)) * ‖Ainv‖ :=
            mul_le_mul_of_nonneg_right h1 hAinv_pos.le
          have h3 : (4 * ((n : ℝ) - 1) * ((n : ℝ) * ‖Ainv‖ + 1)) * ‖Ainv‖ ≤
              (4 * ((n : ℝ) - 1) * ((n : ℝ) * ‖Ainv‖ + 1)) * ((n : ℝ) * ‖Ainv‖) * ‖Ainv‖ := by
            have hnn : 0 ≤ 4 * ((n : ℝ) - 1) * ((n : ℝ) * ‖Ainv‖ + 1) := by positivity
            nlinarith [mul_nonneg hnn hAinv_pos.le]
          exact h2.trans h3
      _ = 4 * (n : ℝ) * ((n : ℝ) - 1) * ‖Ainv‖ ^ 2 * ((n : ℝ) * ‖Ainv‖ + 1) := by ring
  have hAinvAB_lt_half : ‖Ainv * (A_sum - B)‖ < 1 / 2 := by
    calc ‖Ainv * (A_sum - B)‖ ≤ ‖Ainv‖ * ‖A_sum - B‖ := norm_mul_le _ _
      _ < ‖Ainv‖ * ((2 * ‖Ainv‖)⁻¹) :=
            mul_lt_mul_of_pos_left (hAB_lt_nδ.trans_le hnδ_le) hAinv_pos
      _ = 1 / 2 := by field_simp [hAinv_pos.ne']
  have h1m_lt1 : ‖Ainv * (A_sum - B)‖ < 1 := hAinvAB_lt_half.trans (by norm_num)
  let uZ : Aˣ := Units.oneSub (Ainv * (A_sum - B)) h1m_lt1
  let uB : Aˣ := uA * uZ
  have huB_coe : (uB : A) = B := by
    dsimp only [uB, uZ]
    rw [Units.val_mul, Units.val_oneSub, mul_sub, mul_one, ← mul_assoc, uA.mul_inv, one_mul,
      sub_sub_cancel]
  have hB_pos : 0 < ‖B‖ := huB_coe ▸ Units.norm_pos uB
  let Binv : A := (↑uB⁻¹ : A)
  have hZinv_norm_lt : ‖(↑uZ⁻¹ : A)‖ < 2 := by
    have hnorm_id : (↑uZ⁻¹ : A) = 1 + (Ainv * (A_sum - B)) * (↑uZ⁻¹ : A) := by
      have hid : (uZ : A) * (↑uZ⁻¹ : A) = 1 := uZ.mul_inv
      have h1 : (1 - Ainv * (A_sum - B)) * (↑uZ⁻¹ : A) = 1 := by
        simpa only [uZ, Units.val_oneSub] using hid
      rw [sub_mul, one_mul, sub_eq_iff_eq_add] at h1
      exact h1
    have hle : ‖(↑uZ⁻¹ : A)‖ ≤ 1 + ‖Ainv * (A_sum - B)‖ * ‖(↑uZ⁻¹ : A)‖ := by
      calc ‖(↑uZ⁻¹ : A)‖ = ‖1 + (Ainv * (A_sum - B)) * (↑uZ⁻¹ : A)‖ := by nth_rw 1 [hnorm_id]
        _ ≤ ‖(1 : A)‖ + ‖(Ainv * (A_sum - B)) * (↑uZ⁻¹ : A)‖ := norm_add_le _ _
        _ ≤ 1 + ‖Ainv * (A_sum - B)‖ * ‖(↑uZ⁻¹ : A)‖ := by
              rw [norm_one]; gcongr; exact norm_mul_le _ _
    have hZinv_pos : 0 < ‖(↑uZ⁻¹ : A)‖ := Units.norm_pos uZ⁻¹
    nlinarith [hAinvAB_lt_half]
  have hBinv_lt : ‖Binv‖ < 2 * ‖Ainv‖ := by
    have hBinv_eq : Binv = (↑uZ⁻¹ : A) * Ainv := by
      dsimp only [Binv, uB]; rw [mul_inv_rev, Units.val_mul]
    calc ‖Binv‖ = ‖(↑uZ⁻¹ : A) * Ainv‖ := by rw [hBinv_eq]
      _ ≤ ‖(↑uZ⁻¹ : A)‖ * ‖Ainv‖ := norm_mul_le _ _
      _ < 2 * ‖Ainv‖ := mul_lt_mul_of_pos_right hZinv_norm_lt hAinv_pos
  have hBinv_pos : 0 < ‖Binv‖ := Units.norm_pos uB⁻¹
  have hBinv_sub_le : ‖Binv - Ainv‖ < 2 * ‖Ainv‖ ^ 2 * ((n : ℝ) * δ) := by
    have hid : Binv - Ainv = Binv * (A_sum - B) * Ainv := by
      calc Binv - Ainv = Binv * (A_sum * Ainv) - (Binv * B) * Ainv := by
            rw [uA.mul_inv, mul_one, ← huB_coe, uB.inv_mul, one_mul]
        _ = Binv * (A_sum - B) * Ainv := by noncomm_ring
    calc ‖Binv - Ainv‖ = ‖Binv * (A_sum - B) * Ainv‖ := by rw [hid]
      _ ≤ ‖Binv * (A_sum - B)‖ * ‖Ainv‖ := norm_mul_le _ _
      _ ≤ (‖Binv‖ * ‖A_sum - B‖) * ‖Ainv‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) hAinv_pos.le
      _ < ((2 * ‖Ainv‖) * ((n : ℝ) * δ)) * ‖Ainv‖ := by
            refine mul_lt_mul_of_pos_right ?_ hAinv_pos
            exact mul_lt_mul' hBinv_lt.le hAB_lt_nδ (norm_nonneg _) (by positivity)
      _ = 2 * ‖Ainv‖ ^ 2 * ((n : ℝ) * δ) := by ring
  refine (isComplete_iff_exists_unit_sum_and_norm_mul_inv_mul_lt hP').mpr
    ⟨uB, huB_coe, fun i j hij ↦ ?_⟩
  have hzero_ij : P i * Ainv * P j = 0 := hP.mul_inv_sum_mul_of_ne hP.coe_sumUnit hij
  have hpi_le1 : ‖P i‖ ≤ 1 := norm_le_one_of_isStarProjection (hP.1.isStarProjection i)
  have hp'i_le1 : ‖P' i‖ ≤ 1 := norm_le_one_of_isStarProjection (hP'.isStarProjection i)
  have hp'j_le1 : ‖P' j‖ ≤ 1 := norm_le_one_of_isStarProjection (hP'.isStarProjection j)
  have hsplit : P' i * Binv * P' j =
      P' i * (Binv - Ainv) * P' j + (P' i - P i) * Ainv * P' j + P i * Ainv * (P' j - P j) := by
    calc P' i * Binv * P' j
        = P' i * (Binv - Ainv) * P' j + (P' i - P i) * Ainv * P' j +
            P i * Ainv * (P' j - P j) + P i * Ainv * P j := by noncomm_ring
      _ = P' i * (Binv - Ainv) * P' j + (P' i - P i) * Ainv * P' j +
            P i * Ainv * (P' j - P j) := by rw [hzero_ij, add_zero]
  have ht1 : ‖P' i * (Binv - Ainv) * P' j‖ < 2 * ‖Ainv‖ ^ 2 * ((n : ℝ) * δ) := by
    calc ‖P' i * (Binv - Ainv) * P' j‖
        ≤ ‖P' i * (Binv - Ainv)‖ * ‖P' j‖ := norm_mul_le _ _
      _ ≤ (‖P' i‖ * ‖Binv - Ainv‖) * ‖P' j‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Binv - Ainv‖) * 1 := by gcongr
      _ = ‖Binv - Ainv‖ := by ring
      _ < 2 * ‖Ainv‖ ^ 2 * ((n : ℝ) * δ) := hBinv_sub_le
  have ht2 : ‖(P' i - P i) * Ainv * P' j‖ < ‖Ainv‖ * δ := by
    have hci : ‖P' i - P i‖ < δ := by rw [norm_sub_rev]; exact hclose i
    calc ‖(P' i - P i) * Ainv * P' j‖
        ≤ ‖(P' i - P i) * Ainv‖ * ‖P' j‖ := norm_mul_le _ _
      _ ≤ (‖P' i - P i‖ * ‖Ainv‖) * ‖P' j‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (‖P' i - P i‖ * ‖Ainv‖) * 1 :=
            mul_le_mul_of_nonneg_left hp'j_le1 (mul_nonneg (norm_nonneg _) hAinv_pos.le)
      _ = ‖P' i - P i‖ * ‖Ainv‖ := by ring
      _ < δ * ‖Ainv‖ := mul_lt_mul_of_pos_right hci hAinv_pos
      _ = ‖Ainv‖ * δ := by ring
  have ht3 : ‖P i * Ainv * (P' j - P j)‖ < ‖Ainv‖ * δ := by
    have hcj : ‖P' j - P j‖ < δ := by rw [norm_sub_rev]; exact hclose j
    calc ‖P i * Ainv * (P' j - P j)‖
        ≤ ‖P i * Ainv‖ * ‖P' j - P j‖ := norm_mul_le _ _
      _ ≤ (‖P i‖ * ‖Ainv‖) * ‖P' j - P j‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (1 * ‖Ainv‖) * ‖P' j - P j‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_le1 hAinv_pos.le)
              (norm_nonneg _)
      _ = ‖Ainv‖ * ‖P' j - P j‖ := by ring
      _ < ‖Ainv‖ * δ := mul_lt_mul_of_pos_left hcj hAinv_pos
  have hsum_eq_lhs : 2 * ‖Ainv‖ ^ 2 * ((n : ℝ) * δ) + ‖Ainv‖ * δ + ‖Ainv‖ * δ =
      (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ‖Ainv‖)⁻¹ := by
    dsimp only [δ]
    field_simp [hn_pos.ne', hn1_pos.ne', hAinv_pos.ne']
    ring
  have hinv_lt : (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ‖Ainv‖)⁻¹ <
      (((n : ℝ) - 1) * ‖Binv‖ * ‖(uB : A)‖ ^ 2)⁻¹ := by
    refine inv_strictAnti₀ (by rw [huB_coe]; positivity) ?_
    have hB_sq : ‖(uB : A)‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
      rw [huB_coe]
      exact pow_le_pow_left₀ (norm_nonneg _) hB_le_n 2
    calc ((n : ℝ) - 1) * ‖Binv‖ * ‖(uB : A)‖ ^ 2
        ≤ ((n : ℝ) - 1) * ‖Binv‖ * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hB_sq (mul_nonneg hn1_pos.le hBinv_pos.le)
      _ < ((n : ℝ) - 1) * (2 * ‖Ainv‖) * (n : ℝ) ^ 2 := by
            refine mul_lt_mul_of_pos_right ?_ (sq_pos_of_pos hn_pos)
            exact mul_lt_mul_of_pos_left hBinv_lt hn1_pos
      _ = 2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ‖Ainv‖ := by ring
  calc ‖P' i * (↑uB⁻¹ : A) * P' j‖
      = ‖P' i * (Binv - Ainv) * P' j + (P' i - P i) * Ainv * P' j +
          P i * Ainv * (P' j - P j)‖ := by rw [hsplit]
    _ ≤ ‖P' i * (Binv - Ainv) * P' j + (P' i - P i) * Ainv * P' j‖ +
          ‖P i * Ainv * (P' j - P j)‖ := norm_add_le _ _
    _ ≤ (‖P' i * (Binv - Ainv) * P' j‖ + ‖(P' i - P i) * Ainv * P' j‖) +
          ‖P i * Ainv * (P' j - P j)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < 2 * ‖Ainv‖ ^ 2 * ((n : ℝ) * δ) + ‖Ainv‖ * δ + ‖Ainv‖ * δ := by linarith
    _ = (2 * (n : ℝ) ^ 2 * ((n : ℝ) - 1) * ‖Ainv‖)⁻¹ := hsum_eq_lhs
    _ < (((n : ℝ) - 1) * ‖(↑uB⁻¹ : A)‖ * ‖(uB : A)‖ ^ 2)⁻¹ := hinv_lt

end Theorem3_10_Corollary3_11

end Papers.arxiv_1210_4670

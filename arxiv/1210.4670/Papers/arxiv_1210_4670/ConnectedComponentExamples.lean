module

-- Source paper attribution (adapted work):
-- Creators/Authors: Shanwen Hu and Yifeng Xue.
-- Title: Completeness of $n$--tuple of projections in $C^*$--algebras.
-- Source: https://arxiv.org/abs/1210.4670 (arXiv:1210.4670v1, 2012-10-17).
-- Copyright: Copyright (c) 2012 Shanwen Hu and Yifeng Xue, retained under CC BY 3.0.
-- License: Creative Commons Attribution 3.0 Unported (CC BY 3.0),
-- https://creativecommons.org/licenses/by/3.0/ and
-- https://creativecommons.org/licenses/by/3.0/legalcode.
-- Disclaimer of warranties: Distributed without warranties (Sections 5--6 of CC BY 3.0).
-- Modifications: This Lean 4 module is an AI-generated formalization adapted from the source.
-- Non-endorsement: Provided without endorsement by the original authors or arXiv.

public import PaperLib.Analysis.CStarAlgebra.ProjectionLift
public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import Papers.arxiv_1210_4670.TopologicalProperties

import PaperLib.Analysis.CStarAlgebra.UnitaryComponent
import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Section 4 (Part III): Connected Components of $\mathbf{PC}_n(\mathrm{M}_k(\mathbb{C}))$ and
# $\mathbf{PC}_n(\mathcal{Q}(H))$

This module formalizes Examples 4.6 and 4.7 from Section 4 of Shanwen Hu and
Yifeng Xue, *Completeness of $n$--tuple of projections in $C^*$--algebras* (`arXiv:1210.4670v1`,
`main.tex`):

1. **Example 4.6** (`Papers.arxiv_1210_4670.matrixTraceTupleInvariant`,
   `Papers.arxiv_1210_4670.coe_matrixTraceTupleInvariant_eq_trace`,
   `Papers.arxiv_1210_4670.connectedComponent_cstarMatrix_eq_iff`,
   `Papers.arxiv_1210_4670.connectedSpace_completeProjectionSet_cstarMatrix_self`,
   `Papers.arxiv_1210_4670.not_connectedSpace_completeProjectionSet_cstarMatrix`):
   for $\mathcal{A} = \mathrm{M}_k(\mathbb{C})$ (`CStarMatrix (Fin k) (Fin k) ℂ`) with
   $2 \le n \le k$, $\mathcal{U}(\mathrm{M}_k(\mathbb{C}))$ is path-connected, the canonical
   orthogonalization satisfies $\mathrm{Tr}(P_i) = \mathrm{Tr}(Q_i)$, $\mathrm{Tr}(A) = k$, and
   $\mathrm{Tr}(P_n) = k - \sum_{i=1}^{n-1} \mathrm{Tr}(P_i)$, the trace invariant
   $\rho : \mathbf{PC}_n(\mathrm{M}_k(\mathbb{C})) \to \mathbb{N}^{n-1}$ classifies connected
   components of $\mathbf{PC}_n(\mathrm{M}_k(\mathbb{C}))$,
   $\mathbf{PC}_k(\mathrm{M}_k(\mathbb{C}))$ is path-connected (hence connected), and
   $\mathbf{PC}_n(\mathrm{M}_k(\mathbb{C}))$ is disconnected whenever $k \ge 3$ and
   $2 \le n \le k - 1$ (instantiated concretely on $\mathrm{M}_3(\mathbb{C})$ for $n = 2$ and
   $n = 3$).
2. **Example 4.7** (`\label{exa4a}`,
   `Papers.arxiv_1210_4670.pathConnectedSpace_completeProjectionSet_calkinAlgebra`,
   `Papers.arxiv_1210_4670.witness_calkin_lp_nat_two_path_complete`):
   for a separable infinite-dimensional complex Hilbert space $H$, $\mathbf{PC}_n(\mathcal{Q}(H))$
   ($n \ge 2$) in the Calkin algebra $\mathcal{Q}(H) = \mathcal{B}(H)/\mathcal{K}(H)$ is
   path-connected (via orthogonal projection lifting, Murray--von Neumann equivalence of non-compact
   projections by partial isometries, unitary intertwining in $\mathcal{U}(\mathcal{B}(H))$,
   path-connectedness of $\mathcal{U}(\mathcal{B}(H))$, and Corollary 4.3), instantiated on
   $\ell^2(\mathbb{N}, \mathbb{C})$.

## Main declarations

- `Papers.arxiv_1210_4670.pathConnectedSpace_unitary_cstarMatrix`
- `Papers.arxiv_1210_4670.matrixTraceTupleInvariant`,
  `Papers.arxiv_1210_4670.coe_matrixTraceTupleInvariant_eq_trace`,
  `Papers.arxiv_1210_4670.matrixCompleteTuple_trace_properties`,
  `Papers.arxiv_1210_4670.connectedComponent_cstarMatrix_eq_iff`,
  `Papers.arxiv_1210_4670.pathConnectedSpace_completeProjectionSet_cstarMatrix_self`,
  `Papers.arxiv_1210_4670.connectedSpace_completeProjectionSet_cstarMatrix_self`,
  `Papers.arxiv_1210_4670.not_connectedSpace_completeProjectionSet_cstarMatrix`,
  `Papers.arxiv_1210_4670.witness_cstarMatrix_finThree_connectedness`
- `Papers.arxiv_1210_4670.pathConnectedSpace_completeProjectionSet_calkinAlgebra`,
  `Papers.arxiv_1210_4670.witness_calkin_lp_nat_two_path_complete`

## Source correspondence

- `main.tex`:
  - Example 4.6 (lines 961–977): `Papers.arxiv_1210_4670.pathConnectedSpace_unitary_cstarMatrix`,
    `Papers.arxiv_1210_4670.matrixTraceTupleInvariant`,
    `Papers.arxiv_1210_4670.coe_matrixTraceTupleInvariant_eq_trace`,
    `Papers.arxiv_1210_4670.matrixCompleteTuple_trace_properties`,
    `Papers.arxiv_1210_4670.connectedComponent_cstarMatrix_eq_iff`,
    `Papers.arxiv_1210_4670.pathConnectedSpace_completeProjectionSet_cstarMatrix_self`,
    `Papers.arxiv_1210_4670.connectedSpace_completeProjectionSet_cstarMatrix_self`,
    `Papers.arxiv_1210_4670.not_connectedSpace_completeProjectionSet_cstarMatrix`,
    `Papers.arxiv_1210_4670.witness_cstarMatrix_finThree_connectedness`.
  - Example 4.7 (`\label{exa4a}`, lines 979–999):
    `Papers.arxiv_1210_4670.pathConnectedSpace_completeProjectionSet_calkinAlgebra`,
    `Papers.arxiv_1210_4670.witness_calkin_lp_nat_two_path_complete`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1210_4670

open CStarAlgebra Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder Matrix InnerProductSpace ENNReal

/-! ### Section 4.1: Example 4.6 — Connected Components of $\mathbf{PC}_n(\mathrm{M}_k(\mathbb{C}))$
-/

section CStarMatrixExamples

/-- Path-connectedness of the unitary group $\mathcal{U}(\mathrm{M}_k(\mathbb{C}))$ transferred
from `Matrix.UnitaryGroup.instPathConnectedSpace`. -/
theorem pathConnectedSpace_unitary_cstarMatrix {k : ℕ} :
    PathConnectedSpace (unitary (CStarMatrix (Fin k) (Fin k) ℂ)) := by
  let e : Matrix.unitaryGroup (Fin k) ℂ ≃ₜ unitary (CStarMatrix (Fin k) (Fin k) ℂ) :=
    { toFun u := ⟨CStarMatrix.ofMatrix (u : Matrix (Fin k) (Fin k) ℂ),
        Unitary.mem_iff.mpr ⟨by
          apply CStarMatrix.ofMatrix.symm.injective
          rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
          exact (Matrix.mem_unitaryGroup_iff'.mp u.2),
        by
          apply CStarMatrix.ofMatrix.symm.injective
          rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
          exact (Matrix.mem_unitaryGroup_iff.mp u.2)⟩⟩
      invFun u := ⟨CStarMatrix.ofMatrix.symm (u : CStarMatrix (Fin k) (Fin k) ℂ),
        Matrix.mem_unitaryGroup_iff'.mpr <| by
          have h := congrArg CStarMatrix.ofMatrix.symm (Unitary.coe_star_mul_self u)
          rwa [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star,
            show CStarMatrix.ofMatrix.symm (1 : CStarMatrix (Fin k) (Fin k) ℂ) = 1 from rfl] at h⟩
      left_inv u := Subtype.ext rfl
      right_inv u := Subtype.ext rfl
      continuous_toFun := continuous_induced_rng.mpr
        (CStarMatrix.ofMatrixL.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr
        (CStarMatrix.ofMatrixL.symm.continuous.comp continuous_subtype_val) }
  exact e.pathConnectedSpace

local instance instPathConnectedSpaceUnitaryCStarMatrix {k : ℕ} :
    PathConnectedSpace (unitary (CStarMatrix (Fin k) (Fin k) ℂ)) :=
  pathConnectedSpace_unitary_cstarMatrix

private lemma isStarProjection_ofMatrix_symm {k : ℕ} {P : CStarMatrix (Fin k) (Fin k) ℂ}
    (hP : IsStarProjection P) : IsStarProjection (CStarMatrix.ofMatrix.symm P) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    simpa using congrArg CStarMatrix.ofMatrix.symm hP.isIdempotentElem.eq
  · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, ← CStarMatrix.ofMatrix_symm_star]
    exact congrArg CStarMatrix.ofMatrix.symm hP.isSelfAdjoint.star_eq

private lemma isStarProjection_ofMatrix {k : ℕ} {P : Matrix (Fin k) (Fin k) ℂ}
    (hP : IsStarProjection P) : IsStarProjection (CStarMatrix.ofMatrix P) := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    apply CStarMatrix.ofMatrix.symm.injective
    simpa using hP.isIdempotentElem.eq
  · rw [IsSelfAdjoint]
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_star]
    exact hP.isSelfAdjoint.star_eq

private lemma trace_eq_nat_rank {k : ℕ} {P : CStarMatrix (Fin k) (Fin k) ℂ}
    (hP : IsStarProjection P) :
    (CStarMatrix.ofMatrix.symm P).trace = ((CStarMatrix.ofMatrix.symm P).rank : ℂ) :=
  Matrix.isStarProjection_trace_eq_rank (isStarProjection_ofMatrix_symm hP)

private lemma rank_pos_of_isNontrivialProjection {k : ℕ} {P : CStarMatrix (Fin k) (Fin k) ℂ}
    (hP : IsNontrivialProjection P) : 1 ≤ (CStarMatrix.ofMatrix.symm P).rank := by
  by_contra! hlt
  have hr0 : (CStarMatrix.ofMatrix.symm P).rank = 0 := by omega
  have htr0 : (CStarMatrix.ofMatrix.symm P).trace = 0 := by
    rw [trace_eq_nat_rank hP.isStarProjection, hr0, Nat.cast_zero]
  have hP0 : CStarMatrix.ofMatrix.symm P = 0 := by
    have hMP := isStarProjection_ofMatrix_symm hP.isStarProjection
    have hmul : ((CStarMatrix.ofMatrix.symm P)ᴴ * (CStarMatrix.ofMatrix.symm P)).trace = 0 := by
      rwa [hMP.isHermitian.eq, hMP.isIdempotentElem.eq]
    open scoped Matrix.Norms.Frobenius in
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_zero] at hmul
    exact hmul
  exact hP.ne_zero (CStarMatrix.ofMatrix.symm.injective hP0)

private lemma trace_eq_of_star_mul_eq {k : ℕ} {P P' U : CStarMatrix (Fin k) (Fin k) ℂ}
    (h1 : P = star U * U) (h2 : P' = U * star U) :
    (CStarMatrix.ofMatrix.symm P).trace = (CStarMatrix.ofMatrix.symm P').trace := by
  have h1' : CStarMatrix.ofMatrix.symm P =
      (CStarMatrix.ofMatrix.symm U)ᴴ * CStarMatrix.ofMatrix.symm U := by
    simpa using congrArg CStarMatrix.ofMatrix.symm h1
  have h2' : CStarMatrix.ofMatrix.symm P' =
      CStarMatrix.ofMatrix.symm U * (CStarMatrix.ofMatrix.symm U)ᴴ := by
    simpa using congrArg CStarMatrix.ofMatrix.symm h2
  rw [h1', h2', Matrix.trace_mul_comm]

private lemma sum_ofMatrix_symm_eq_one {k n : ℕ} {Q : Fin n → CStarMatrix (Fin k) (Fin k) ℂ}
    (hsum : ∑ i : Fin n, Q i = 1) :
    ∑ i : Fin n, CStarMatrix.ofMatrix.symm (Q i) = (1 : Matrix (Fin k) (Fin k) ℂ) := by
  have h := congrArg CStarMatrix.ofMatrix.symm hsum
  exact h

private lemma sum_trace_orthogonalResolution {k n : ℕ}
    {Q : Fin n → CStarMatrix (Fin k) (Fin k) ℂ} (hQ : IsOrthogonalResolution Q) :
    ∑ i : Fin n, (CStarMatrix.ofMatrix.symm (Q i)).trace = (k : ℂ) := by
  have hsum_mat := sum_ofMatrix_symm_eq_one hQ.2.1
  calc ∑ i : Fin n, (CStarMatrix.ofMatrix.symm (Q i)).trace
      = (∑ i : Fin n, CStarMatrix.ofMatrix.symm (Q i)).trace := (Matrix.trace_sum _ _).symm
    _ = (1 : Matrix (Fin k) (Fin k) ℂ).trace := by rw [hsum_mat]
    _ = (k : ℂ) := by simp

/-- The rank/trace tuple invariant
$\rho(P_1, \dots, P_n) = (\mathrm{Tr}(P_1), \dots, \mathrm{Tr}(P_{n-1})) \in \mathbb{N}^{n-1}$
for $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathrm{M}_k(\mathbb{C}))$, returning the integer trace
`Matrix.rank (CStarMatrix.ofMatrix.symm (P i))` (which equals `Matrix.trace`). -/
noncomputable def matrixTraceTupleInvariant {k n : ℕ}
    (P : completeProjectionSet n (CStarMatrix (Fin k) (Fin k) ℂ)) : Fin (n - 1) → ℕ :=
  fun i ↦ (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ)
    ⟨i.1, by omega⟩)).rank

/-- Definitional unfolding of `matrixTraceTupleInvariant`. -/
theorem matrixTraceTupleInvariant_def {k n : ℕ}
    (P : completeProjectionSet n (CStarMatrix (Fin k) (Fin k) ℂ)) (i : Fin (n - 1)) :
    matrixTraceTupleInvariant P i = (CStarMatrix.ofMatrix.symm
      ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) ⟨i.1, by omega⟩)).rank := rfl

/-- In `ℂ`, the integer-valued invariant `matrixTraceTupleInvariant P i` equals the matrix trace
$\mathrm{Tr}(P_i)$. -/
theorem coe_matrixTraceTupleInvariant_eq_trace {k n : ℕ}
    (P : completeProjectionSet n (CStarMatrix (Fin k) (Fin k) ℂ)) (i : Fin (n - 1)) :
    (matrixTraceTupleInvariant P i : ℂ) =
      (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ)
        ⟨i.1, by omega⟩)).trace :=
  (trace_eq_nat_rank (P.2.1.isStarProjection ⟨i.1, by omega⟩)).symm

/-- Basic trace/rank identities in **Example 4.6** (`main.tex` lines 966–969):
for $P \in \mathbf{PC}_n(\mathrm{M}_k(\mathbb{C}))$ ($n \ge 2$) with $A = \sum_{i=1}^n P_i$ and
$Q_i = A^{-1/2} P_i A^{-1/2}$, one has
$\mathrm{Tr}(P_i) = \mathrm{Tr}(Q_i) \in \mathbb{N}_{\ge 1}$,
$\mathrm{Tr}(A) = k$, $\sum_{i=1}^n \mathrm{Tr}(P_i) = k$,
$n \le k$, and $\mathrm{Tr}(P_{n-1}) = k - \sum_{i < n-1} \mathrm{Tr}(P_i)$. -/
theorem matrixCompleteTuple_trace_properties {k n : ℕ}
    (P : completeProjectionSet n (CStarMatrix (Fin k) (Fin k) ℂ)) :
    (∀ i : Fin n,
      (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).trace =
        (CStarMatrix.ofMatrix.symm (P.2.completeOrthogProj i)).trace ∧
      (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).rank =
        (CStarMatrix.ofMatrix.symm (P.2.completeOrthogProj i)).rank) ∧
    (CStarMatrix.ofMatrix.symm
        (∑ i : Fin n, (P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).trace = (k : ℂ) ∧
    ∑ i : Fin n,
        (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).rank = k ∧
    n ≤ k ∧
    (CStarMatrix.ofMatrix.symm
        ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ)
          ⟨n - 1, by have := P.2.1.two_le; omega⟩)).rank =
      k - ∑ i : Fin (n - 1), matrixTraceTupleInvariant P i := by
  obtain ⟨hQ_res, _, -⟩ := P.2.isOrthogonalResolution_completeOrthogProj
  have hhom : IsTupleHomotopic (P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ)
      P.2.completeOrthogProj :=
    P.2.isTupleHomotopic_completeOrthogProj
  obtain ⟨U, hU⟩ := hhom.isTupleEquiv
  have htr_eq : ∀ i : Fin n,
      (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).trace =
        (CStarMatrix.ofMatrix.symm (P.2.completeOrthogProj i)).trace := fun i ↦
    trace_eq_of_star_mul_eq (hU i).1 (hU i).2
  have hrk_eq : ∀ i : Fin n,
      (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).rank =
        (CStarMatrix.ofMatrix.symm (P.2.completeOrthogProj i)).rank := fun i ↦ by
    have htr := htr_eq i
    rw [trace_eq_nat_rank (P.2.1.isStarProjection i),
      trace_eq_nat_rank (hQ_res.1.isStarProjection i)] at htr
    exact Nat.cast_injective htr
  have hsum_rk : ∑ i : Fin n,
      (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).rank = k := by
    have hsum_tr : ∑ i : Fin n,
        ((CStarMatrix.ofMatrix.symm
          ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).rank : ℂ) = (k : ℂ) := by
      calc ∑ i : Fin n,
          ((CStarMatrix.ofMatrix.symm
            ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).rank : ℂ)
          = ∑ i : Fin n,
              (CStarMatrix.ofMatrix.symm
                ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).trace := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact (trace_eq_nat_rank (P.2.1.isStarProjection i)).symm
        _ = ∑ i : Fin n, (CStarMatrix.ofMatrix.symm (P.2.completeOrthogProj i)).trace :=
              Finset.sum_congr rfl fun i _ ↦ htr_eq i
        _ = (k : ℂ) := sum_trace_orthogonalResolution hQ_res
    rw [← Nat.cast_sum] at hsum_tr
    exact Nat.cast_injective hsum_tr
  have hsum_tr_A : (CStarMatrix.ofMatrix.symm
      (∑ i : Fin n, (P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).trace = (k : ℂ) := by
    have hmat_sum : CStarMatrix.ofMatrix.symm
        (∑ i : Fin n, (P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i) =
        ∑ i : Fin n, CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i) :=
      rfl
    rw [hmat_sum, Matrix.trace_sum]
    calc ∑ i : Fin n,
        (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).trace
        = ∑ i : Fin n, (CStarMatrix.ofMatrix.symm (P.2.completeOrthogProj i)).trace :=
            Finset.sum_congr rfl fun i _ ↦ htr_eq i
      _ = (k : ℂ) := sum_trace_orthogonalResolution hQ_res
  have hn_le_k : n ≤ k := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n,
          (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).rank :=
            Finset.sum_le_sum fun i _ ↦
              rank_pos_of_isNontrivialProjection (P.2.1.isNontrivialProjection i)
      _ = k := hsum_rk
  have hn2 : 2 ≤ n := P.2.1.two_le
  have hlast : (CStarMatrix.ofMatrix.symm
      ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) ⟨n - 1, by omega⟩)).rank =
      k - ∑ i : Fin (n - 1), matrixTraceTupleInvariant P i := by
    let f : Fin n → ℕ := fun i ↦
      (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).rank
    have hsplit : ∑ i : Fin n, f i =
        (∑ i : Fin (n - 1), f ⟨i.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
      have hn_eq : (n - 1) + 1 = n := by omega
      let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hn_eq
      rw [← Fintype.sum_equiv e (fun j ↦ f (e j)) f (fun _ ↦ rfl), Fin.sum_univ_castSucc]
      rfl
    change f ⟨n - 1, by omega⟩ = k - ∑ i : Fin (n - 1), f ⟨i.1, by omega⟩
    rw [hsum_rk] at hsplit
    omega
  exact ⟨fun i ↦ ⟨htr_eq i, hrk_eq i⟩, hsum_tr_A, hsum_rk, hn_le_k, hlast⟩

private lemma vecMulVec_toEuclideanLin_apply {k : ℕ}
    (u w x : EuclideanSpace ℂ (Fin k)) :
    Matrix.toEuclideanLin (Matrix.vecMulVec u.ofLp (star w.ofLp)) x = ⟪w, x⟫_ℂ • u := by
  rw [Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct]
  ext c
  simp only [PiLp.smul_apply, dotProduct]
  simp [mul_comm]

private lemma orthonormal_inner_self_complex {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {v : ι → E} (hv : Orthonormal ℂ v) (a : ι) :
    ⟪v a, v a⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, hv.1 a]
  simp

private lemma orthogonalResolution_unitary_equiv_of_rank_eq {k n : ℕ}
    {Q Q' : Fin n → CStarMatrix (Fin k) (Fin k) ℂ}
    (hQ : IsOrthogonalResolution Q) (hQ' : IsOrthogonalResolution Q')
    (hrk : ∀ i : Fin n, (CStarMatrix.ofMatrix.symm (Q i)).rank =
      (CStarMatrix.ofMatrix.symm (Q' i)).rank) :
    IsTupleUnitaryEquiv Q Q' := by
  classical
  have hex_basis : ∀ (R : Fin n → CStarMatrix (Fin k) (Fin k) ℂ),
      IsOrthogonalResolution R →
      ∃ (r : Fin n → ℕ)
        (v : ∀ i : Fin n, Fin (r i) → EuclideanSpace ℂ (Fin k)),
        (∀ i : Fin n, r i = (CStarMatrix.ofMatrix.symm (R i)).rank) ∧
        (∀ i : Fin n, Orthonormal ℂ (v i)) ∧
        (∀ (i j : Fin n), i ≠ j → ∀ a b, ⟪v i a, v j b⟫_ℂ = 0) ∧
        (∀ i : Fin n, CStarMatrix.ofMatrix.symm (R i) =
          ∑ a : Fin (r i), Matrix.vecMulVec (v i a).ofLp (star (v i a).ofLp)) := by
    intro R hR
    have hspec : ∀ i : Fin n, ∃ v : Fin (CStarMatrix.ofMatrix.symm (R i)).rank →
        EuclideanSpace ℂ (Fin k),
        Orthonormal ℂ v ∧
        CStarMatrix.ofMatrix.symm (R i) =
          ∑ a, Matrix.vecMulVec (v a).ofLp (star (v a).ofLp) := fun i ↦
      (isStarProjection_ofMatrix_symm (hR.1.isStarProjection i)).exists_orthonormal_sum_vecMulVec
    choose v hv_ortho hv_eq using hspec
    refine ⟨fun i ↦ (CStarMatrix.ofMatrix.symm (R i)).rank, v, fun _ ↦ rfl, hv_ortho,
      fun i j hij a b ↦ ?_, hv_eq⟩
    have hmul0 : (CStarMatrix.ofMatrix.symm (R i))ᴴ * CStarMatrix.ofMatrix.symm (R j) = 0 := by
      have hRi_sa := (isStarProjection_ofMatrix_symm (hR.1.isStarProjection i)).isHermitian.eq
      have hRij : CStarMatrix.ofMatrix.symm (R i) * CStarMatrix.ofMatrix.symm (R j) = 0 :=
        congrArg CStarMatrix.ofMatrix.symm (hR.2.2 i j hij)
      rwa [hRi_sa]
    have htr0 : ((CStarMatrix.ofMatrix.symm (R i))ᴴ *
        CStarMatrix.ofMatrix.symm (R j)).trace = 0 := by
      rw [hmul0, Matrix.trace_zero]
    exact (Matrix.trace_conjTranspose_mul_eq_zero_iff_forall_inner_eq_zero (hv_eq i)
      (hv_eq j)).mp htr0 a b
  obtain ⟨r, v, hr_eq, hv_ortho, hv_cross, hv_sum⟩ := hex_basis Q hQ
  obtain ⟨r', v', hr'_eq, hv'_ortho, hv'_cross, hv'_sum⟩ := hex_basis Q' hQ'
  have hr_eq_r' : ∀ i : Fin n, r i = r' i := fun i ↦ by
    rw [hr_eq i, hr'_eq i, hrk i]
  have hQ_vec_act : ∀ i : Fin n, ∀ x : EuclideanSpace ℂ (Fin k),
      Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm (Q i)) x =
        ∑ a : Fin (r i), ⟪v i a, x⟫_ℂ • v i a := fun i x ↦ by
    rw [hv_sum i, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ vecMulVec_toEuclideanLin_apply (v i a) (v i a) x
  have hQ'_vec_act : ∀ i : Fin n, ∀ x : EuclideanSpace ℂ (Fin k),
      Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm (Q' i)) x =
        ∑ a : Fin (r i), ⟪v' i (Fin.cast (hr_eq_r' i) a), x⟫_ℂ •
          v' i (Fin.cast (hr_eq_r' i) a) := fun i x ↦ by
    rw [hv'_sum i, ← Fintype.sum_equiv (finCongr (hr_eq_r' i)) _ _ (fun _ ↦ rfl), map_sum,
      LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ vecMulVec_toEuclideanLin_apply _ _ x
  have hx_decomp : ∀ x : EuclideanSpace ℂ (Fin k),
      ∑ i : Fin n, ∑ a : Fin (r i), ⟪v i a, x⟫_ℂ • v i a = x := fun x ↦ by
    have hsum1 : ∑ i : Fin n, Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm (Q i)) x = x := by
      have hQ_sum := sum_ofMatrix_symm_eq_one hQ.2.1
      rw [← LinearMap.sum_apply, ← map_sum, hQ_sum, Matrix.toLpLin_one, LinearMap.id_apply]
    simpa only [hQ_vec_act] using hsum1
  let U_mat : Matrix (Fin k) (Fin k) ℂ := ∑ i : Fin n, ∑ a : Fin (r i),
    Matrix.vecMulVec (v' i (Fin.cast (hr_eq_r' i) a)).ofLp (star (v i a).ofLp)
  have hU_act : ∀ x : EuclideanSpace ℂ (Fin k),
      Matrix.toEuclideanLin U_mat x =
        ∑ i : Fin n, ∑ a : Fin (r i), ⟪v i a, x⟫_ℂ • v' i (Fin.cast (hr_eq_r' i) a) := fun x ↦ by
    dsimp only [U_mat]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun a _ ↦ vecMulVec_toEuclideanLin_apply _ (v i a) x
  have hU_mem : U_mat ∈ Matrix.unitaryGroup (Fin k) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM]
    intro x y
    rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply, hU_act x, hU_act y]
    calc ⟪∑ i : Fin n, ∑ a : Fin (r i), ⟪v i a, x⟫_ℂ • v' i (Fin.cast (hr_eq_r' i) a),
          ∑ j : Fin n, ∑ b : Fin (r j), ⟪v j b, y⟫_ℂ • v' j (Fin.cast (hr_eq_r' j) b)⟫_ℂ
        = ∑ j : Fin n, ∑ b : Fin (r j), ⟪v j b, y⟫_ℂ * ∑ i : Fin n, ∑ a : Fin (r i),
            (starRingEnd ℂ ⟪v i a, x⟫_ℂ) *
              ⟪v' i (Fin.cast (hr_eq_r' i) a), v' j (Fin.cast (hr_eq_r' j) b)⟫_ℂ := by
            simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      _ = ∑ j : Fin n, ∑ b : Fin (r j), (starRingEnd ℂ ⟪v j b, x⟫_ℂ) * ⟪v j b, y⟫_ℂ := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single b]
              · rw [orthonormal_inner_self_complex (hv'_ortho j) (Fin.cast (hr_eq_r' j) b),
                  mul_one, mul_comm]
              · intro a _ hab
                have hne : Fin.cast (hr_eq_r' j) a ≠ Fin.cast (hr_eq_r' j) b := fun h ↦
                  hab (Fin.cast_injective _ h)
                rw [(hv'_ortho j).2 hne, mul_zero]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            · intro i _ hij
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              rw [hv'_cross i j hij, mul_zero]
            · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = ⟪∑ i : Fin n, ∑ a : Fin (r i), ⟪v i a, x⟫_ℂ • v i a,
            ∑ j : Fin n, ∑ b : Fin (r j), ⟪v j b, y⟫_ℂ • v j b⟫_ℂ := by
            symm
            simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single b]
              · rw [orthonormal_inner_self_complex (hv_ortho j) b, mul_one, mul_comm]
              · intro a _ hab
                rw [(hv_ortho j).2 hab, mul_zero]
              · intro hb; exact absurd (Finset.mem_univ b) hb
            · intro i _ hij
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              rw [hv_cross i j hij, mul_zero]
            · intro hj; exact absurd (Finset.mem_univ j) hj
      _ = ⟪x, y⟫_ℂ := by rw [hx_decomp x, hx_decomp y]
  let u : unitary (CStarMatrix (Fin k) (Fin k) ℂ) := ⟨CStarMatrix.ofMatrix U_mat,
    Unitary.mem_iff.mpr ⟨by
      apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
      exact (Matrix.mem_unitaryGroup_iff'.mp hU_mem),
    by
      apply CStarMatrix.ofMatrix.symm.injective
      rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
      exact (Matrix.mem_unitaryGroup_iff.mp hU_mem)⟩⟩
  refine ⟨u, fun i ↦ ?_⟩
  apply CStarMatrix.ofMatrix.symm.injective
  rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_star]
  apply Matrix.toEuclideanLin.injective
  ext x : 1
  have hU_on_va : ∀ j : Fin n, ∀ b : Fin (r j),
      Matrix.toEuclideanLin U_mat (v j b) = v' j (Fin.cast (hr_eq_r' j) b) := fun j b ↦ by
    rw [hU_act]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single b]
      · rw [orthonormal_inner_self_complex (hv_ortho j) b, one_smul]
      · intro c _ hcb
        rw [(hv_ortho j).2 hcb, zero_smul]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro l _ hlj
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [hv_cross l j hlj, zero_smul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hUstar_act : Matrix.toEuclideanLin U_matᴴ x =
      ∑ j : Fin n, ∑ b : Fin (r j), ⟪v' j (Fin.cast (hr_eq_r' j) b), x⟫_ℂ • v j b := by
    let w := Matrix.toEuclideanLin U_matᴴ x
    have hUw : Matrix.toEuclideanLin U_mat w = x := by
      have hunit_eq : U_mat * U_matᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
      calc Matrix.toEuclideanLin U_mat (Matrix.toEuclideanLin U_matᴴ x)
          = Matrix.toEuclideanLin (U_mat * U_matᴴ) x := by rw [Matrix.toLpLin_mul_same]; rfl
        _ = Matrix.toEuclideanLin 1 x := by rw [hunit_eq]
        _ = x := by rw [Matrix.toLpLin_one, LinearMap.id_apply]
    calc w = ∑ j : Fin n, ∑ b : Fin (r j), ⟪v j b, w⟫_ℂ • v j b := (hx_decomp w).symm
      _ = ∑ j : Fin n, ∑ b : Fin (r j),
            ⟪v' j (Fin.cast (hr_eq_r' j) b), x⟫_ℂ • v j b := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          have hin : ⟪Matrix.toEuclideanLin U_mat (v j b), Matrix.toEuclideanLin U_mat w⟫_ℂ =
              ⟪v j b, w⟫_ℂ := by
            have := (Matrix.mem_unitaryGroup_iff_inner_toEuclideanCLM.mp hU_mem) (v j b) w
            simpa only [Matrix.toEuclideanCLM_apply] using this
          rw [hU_on_va j b, hUw] at hin
          rw [hin]
  have hU_coe : CStarMatrix.ofMatrix.symm (u : CStarMatrix (Fin k) (Fin k) ℂ) = U_mat := rfl
  rw [hU_coe]
  change Matrix.toEuclideanLin (U_mat * CStarMatrix.ofMatrix.symm (Q i) * U_matᴴ) x =
    Matrix.toEuclideanLin (CStarMatrix.ofMatrix.symm (Q' i)) x
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
    hQ_vec_act i, hQ'_vec_act i, map_sum]
  simp_rw [map_smul, hU_on_va]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [hUstar_act, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [inner_sum, Finset.sum_eq_single a]
    · rw [inner_smul_right, orthonormal_inner_self_complex (hv_ortho i) a, mul_one]
    · intro b _ hba
      rw [inner_smul_right, (hv_ortho i).2 hba.symm, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro j _ hji
    rw [inner_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [inner_smul_right, hv_cross i j hji.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Example 4.6(1)** (`main.tex` lines 971–973):
for $P, P' \in \mathbf{PC}_n(\mathrm{M}_k(\mathbb{C}))$, $P$ and $P'$ lie in the same connected
component of $\mathbf{PC}_n(\mathrm{M}_k(\mathbb{C}))$ if and only if
$\rho(P) = \rho(P')$ (`matrixTraceTupleInvariant P = matrixTraceTupleInvariant P'`). -/
theorem connectedComponent_cstarMatrix_eq_iff {k n : ℕ}
    (P P' : completeProjectionSet n (CStarMatrix (Fin k) (Fin k) ℂ)) :
    connectedComponent P = connectedComponent P' ↔
      matrixTraceTupleInvariant P = matrixTraceTupleInvariant P' := by
  constructor
  · intro hconn
    have hhom := (connectedComponent_eq_iff_isTupleHomotopic P P').mp hconn
    obtain ⟨U, hU⟩ := hhom.isTupleEquiv
    ext i
    rw [matrixTraceTupleInvariant_def, matrixTraceTupleInvariant_def]
    have htr := trace_eq_of_star_mul_eq (hU ⟨i.1, by omega⟩).1 (hU ⟨i.1, by omega⟩).2
    rw [trace_eq_nat_rank (P.2.1.isStarProjection ⟨i.1, by omega⟩),
      trace_eq_nat_rank (P'.2.1.isStarProjection ⟨i.1, by omega⟩)] at htr
    exact Nat.cast_injective htr
  · intro hrho
    obtain ⟨hP_eq, _, _, _, _⟩ := matrixCompleteTuple_trace_properties P
    obtain ⟨hP'_eq, _, _, _, _⟩ := matrixCompleteTuple_trace_properties P'
    let Q : Fin n → CStarMatrix (Fin k) (Fin k) ℂ := P.2.completeOrthogProj
    let Q' : Fin n → CStarMatrix (Fin k) (Fin k) ℂ := P'.2.completeOrthogProj
    obtain ⟨hQ_res, _, -⟩ := P.2.isOrthogonalResolution_completeOrthogProj
    obtain ⟨hQ'_res, _, -⟩ := P'.2.isOrthogonalResolution_completeOrthogProj
    have hPrk : ∀ i : Fin n,
        (CStarMatrix.ofMatrix.symm ((P : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).rank =
        (CStarMatrix.ofMatrix.symm ((P' : Fin n → CStarMatrix (Fin k) (Fin k) ℂ) i)).rank :=
      fun i ↦ by
        by_cases hi : i.1 < n - 1
        · have hval := congrFun hrho ⟨i.1, hi⟩
          simpa [matrixTraceTupleInvariant_def] using hval
        · have hn2 : 2 ≤ n := P.2.1.two_le
          have hi_val : i.1 = n - 1 := by have := i.2; omega
          have hi_last : i = ⟨n - 1, by omega⟩ := Fin.ext hi_val
          rw [hi_last]
          have h1 := (matrixCompleteTuple_trace_properties P).2.2.2.2
          have h2 := (matrixCompleteTuple_trace_properties P').2.2.2.2
          rw [h1, h2, hrho]
    have hQrk : ∀ i : Fin n, (CStarMatrix.ofMatrix.symm (Q i)).rank =
        (CStarMatrix.ofMatrix.symm (Q' i)).rank := fun i ↦ by
      rw [← (hP_eq i).2, ← (hP'_eq i).2, hPrk i]
    have hQQ'_u : IsTupleUnitaryEquiv Q Q' :=
      orthogonalResolution_unitary_equiv_of_rank_eq hQ_res hQ'_res hQrk
    have hPQ : IsTupleHomotopic (P : Fin n → _) Q := P.2.isTupleHomotopic_completeOrthogProj
    have hQ'P' : IsTupleHomotopic Q' (P' : Fin n → _) :=
      P'.2.isTupleHomotopic_completeOrthogProj.symm
    have hQQ'_h : IsTupleHomotopic Q Q' := hQQ'_u.isTupleHomotopic hQ_res.isComplete
    exact (connectedComponent_eq_iff_isTupleHomotopic P P').mpr ((hPQ.trans hQQ'_h).trans hQ'P')

private noncomputable def stdOrthogMatrixTuple {k n : ℕ} (r : Fin n → ℕ)
    (hr_sum : ∑ i : Fin n, r i = k) :
    Fin n → CStarMatrix (Fin k) (Fin k) ℂ := by
  classical
  let e : (Σ i : Fin n, Fin (r i)) ≃ Fin k :=
    Fintype.equivOfCardEq (by simp [hr_sum])
  exact fun i ↦ CStarMatrix.ofMatrix <|
    Matrix.diagonal fun a : Fin k ↦ if (e.symm a).1 = i then (1 : ℂ) else 0

private lemma matrix_diagonal_sum {ι α R : Type*} [Fintype ι] [DecidableEq α] [AddCommMonoid R]
    (f : ι → α → R) :
    ∑ i : ι, Matrix.diagonal (f i) = Matrix.diagonal (fun a ↦ ∑ i : ι, f i a) := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

private lemma stdOrthogMatrixTuple_spec {k n : ℕ} (r : Fin n → ℕ)
    (hr_pos : ∀ i, 1 ≤ r i) (hr_sum : ∑ i : Fin n, r i = k) (hn2 : 2 ≤ n) :
    let Q := stdOrthogMatrixTuple r hr_sum
    IsOrthogonalResolution Q ∧
    ∀ i : Fin n, (CStarMatrix.ofMatrix.symm (Q i)).rank = r i := by
  classical
  let e : (Σ i : Fin n, Fin (r i)) ≃ Fin k :=
    Fintype.equivOfCardEq (by simp [hr_sum])
  let Q := stdOrthogMatrixTuple r hr_sum
  have hQ_mat : ∀ i : Fin n, CStarMatrix.ofMatrix.symm (Q i) =
      Matrix.diagonal fun a : Fin k ↦ if (e.symm a).1 = i then (1 : ℂ) else 0 := fun _ ↦ rfl
  have hQ_proj : ∀ i : Fin n, IsStarProjection (Q i) := fun i ↦ by
    rw [← CStarMatrix.ofMatrix.apply_symm_apply (Q i)]
    apply isStarProjection_ofMatrix
    rw [hQ_mat i]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, Matrix.diagonal_mul_diagonal]
      congr 1; funext a
      by_cases h : (e.symm a).1 = i <;> simp [h]
    · rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1; funext a
      by_cases h : (e.symm a).1 = i <;> simp [h]
  have hQ_ne0 : ∀ i : Fin n, Q i ≠ 0 := fun i h0 ↦ by
    let a : Fin k := e ⟨i, ⟨0, hr_pos i⟩⟩
    have haa := congr_fun (congr_fun (congrArg CStarMatrix.ofMatrix.symm h0) a) a
    have ha_symm : e.symm a = ⟨i, ⟨0, hr_pos i⟩⟩ := e.symm_apply_apply _
    have hLHS : CStarMatrix.ofMatrix.symm (Q i) a a =
        if (e.symm a).1 = i then (1 : ℂ) else 0 := by rw [hQ_mat i, Matrix.diagonal_apply_eq]
    have hRHS : CStarMatrix.ofMatrix.symm (0 : CStarMatrix (Fin k) (Fin k) ℂ) a a = 0 := rfl
    rw [hLHS, hRHS, ha_symm] at haa
    simp at haa
  have hQ_orth : ∀ i j : Fin n, i ≠ j → Q i * Q j = 0 := fun i j hij ↦ by
    apply CStarMatrix.ofMatrix.symm.injective
    rw [CStarMatrix.ofMatrix_symm_mul, hQ_mat, hQ_mat, Matrix.diagonal_mul_diagonal]
    have hdiag : (fun a : Fin k ↦
        (if (e.symm a).1 = i then (1 : ℂ) else 0) *
          (if (e.symm a).1 = j then (1 : ℂ) else 0)) = fun _ ↦ 0 := by
      funext a
      by_cases hi : (e.symm a).1 = i
      · simp [hi, hij]
      · simp [hi]
    rw [hdiag, Matrix.diagonal_zero]
    rfl
  have hQ_ne1 : ∀ i : Fin n, Q i ≠ 1 := fun i h1 ↦ by
    obtain ⟨j, hij⟩ : ∃ j : Fin n, j ≠ i := by
      by_cases hi0 : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
    have h0 : Q j = 0 := by simpa [h1] using hQ_orth i j hij.symm
    exact hQ_ne0 j h0
  have hQ_sum : ∑ i : Fin n, Q i = 1 := by
    apply CStarMatrix.ofMatrix.symm.injective
    have hsum_coe : CStarMatrix.ofMatrix.symm (∑ i : Fin n, Q i) =
        ∑ i : Fin n, CStarMatrix.ofMatrix.symm (Q i) := rfl
    rw [hsum_coe]
    simp_rw [hQ_mat]
    rw [matrix_diagonal_sum]
    have hone : (fun a : Fin k ↦ ∑ i : Fin n, if (e.symm a).1 = i then (1 : ℂ) else 0) =
        fun _ ↦ 1 := by
      funext a
      simp
    rw [hone, Matrix.diagonal_one]
    rfl
  have hQ_res : IsOrthogonalResolution Q := ⟨⟨hn2, fun i ↦ ⟨hQ_proj i, hQ_ne0 i, hQ_ne1 i⟩⟩,
    hQ_sum, hQ_orth⟩
  have hQ_rk : ∀ i : Fin n, (CStarMatrix.ofMatrix.symm (Q i)).rank = r i := fun i ↦ by
    have htr : (CStarMatrix.ofMatrix.symm (Q i)).trace = (r i : ℂ) := by
      rw [hQ_mat i, Matrix.trace_diagonal]
      have heqv := Fintype.sum_equiv e.symm
        (fun a : Fin k ↦ if (e.symm a).1 = i then (1 : ℂ) else 0)
        (fun x : Σ j : Fin n, Fin (r j) ↦ if x.1 = i then (1 : ℂ) else 0)
        fun _ ↦ rfl
      rw [heqv, Fintype.sum_sigma, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have htr2 := trace_eq_nat_rank (hQ_proj i)
    rw [htr2] at htr
    exact Nat.cast_injective htr
  exact ⟨hQ_res, hQ_rk⟩

private lemma rank_eq_one_of_complete_self {k : ℕ}
    (P : completeProjectionSet k (CStarMatrix (Fin k) (Fin k) ℂ)) (j : Fin k) :
    (CStarMatrix.ofMatrix.symm ((P : Fin k → CStarMatrix (Fin k) (Fin k) ℂ) j)).rank = 1 := by
  have hr_pos : ∀ x : Fin k,
      1 ≤ (CStarMatrix.ofMatrix.symm ((P : Fin k → CStarMatrix (Fin k) (Fin k) ℂ) x)).rank :=
    fun x ↦ rank_pos_of_isNontrivialProjection (P.2.1.isNontrivialProjection x)
  have hge := hr_pos j
  have hsum := (matrixCompleteTuple_trace_properties P).2.2.1
  have hsub := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
    (fun x ↦ (CStarMatrix.ofMatrix.symm ((P : Fin k → CStarMatrix (Fin k) (Fin k) ℂ) x)).rank)
    (Finset.mem_univ j)
  have hrest : k - 1 ≤ ∑ x ∈ Finset.univ.erase j,
      (CStarMatrix.ofMatrix.symm ((P : Fin k → CStarMatrix (Fin k) (Fin k) ℂ) x)).rank := by
    calc k - 1 = ∑ _x ∈ Finset.univ.erase j, (1 : ℕ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_one]
      _ ≤ ∑ x ∈ Finset.univ.erase j,
          (CStarMatrix.ofMatrix.symm ((P : Fin k → CStarMatrix (Fin k) (Fin k) ℂ) x)).rank :=
          Finset.sum_le_sum fun x _ ↦ hr_pos x
  have hk_pos : 1 ≤ k := Nat.le_trans (by omega) P.2.1.two_le
  omega

/-- **Example 4.6(2a)** (`main.tex` line 975): for $k \ge 2$,
$\mathbf{PC}_k(\mathrm{M}_k(\mathbb{C}))$ is path-connected. -/
theorem pathConnectedSpace_completeProjectionSet_cstarMatrix_self {k : ℕ} (hk : 2 ≤ k) :
    PathConnectedSpace (completeProjectionSet k (CStarMatrix (Fin k) (Fin k) ℂ)) := by
  let r : Fin k → ℕ := fun _ ↦ 1
  have hsum : ∑ i : Fin k, r i = k := by simp [r]
  obtain ⟨hQ_res, -⟩ := stdOrthogMatrixTuple_spec r (fun _ ↦ le_rfl) hsum hk
  let Q₀ : completeProjectionSet k (CStarMatrix (Fin k) (Fin k) ℂ) :=
    ⟨stdOrthogMatrixTuple r hsum, hQ_res.isComplete⟩
  refine ⟨⟨Q₀⟩, fun P P' ↦ ?_⟩
  have hinv : matrixTraceTupleInvariant P = matrixTraceTupleInvariant P' := by
    ext i
    rw [matrixTraceTupleInvariant_def, matrixTraceTupleInvariant_def,
      rank_eq_one_of_complete_self P ⟨i.1, by omega⟩,
      rank_eq_one_of_complete_self P' ⟨i.1, by omega⟩]
  have hconn := (connectedComponent_cstarMatrix_eq_iff P P').mpr hinv
  exact (connectedComponent_eq_iff_joined P P').mp hconn

/-- **Example 4.6(2a)** (`main.tex` line 975): for $k \ge 2$,
$\mathbf{PC}_k(\mathrm{M}_k(\mathbb{C}))$ is connected. -/
theorem connectedSpace_completeProjectionSet_cstarMatrix_self {k : ℕ} (hk : 2 ≤ k) :
    ConnectedSpace (completeProjectionSet k (CStarMatrix (Fin k) (Fin k) ℂ)) :=
  (pathConnectedSpace_completeProjectionSet_cstarMatrix_self hk).connectedSpace

private lemma sum_fin_endpoints_add_rest {k n : ℕ} (hn2 : 2 ≤ n) (r : Fin n → ℕ)
    (hrest_one : ∀ i : Fin n, i.1 ≠ 0 → i.1 ≠ n - 1 → r i = 1)
    (hsum : r ⟨0, by omega⟩ + r ⟨n - 1, by omega⟩ + (n - 2) = k) :
    ∑ i : Fin n, r i = k := by
  have hlast_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨n - 1, by omega⟩,
      r i = n - 2 := by
    have hterm : ∀ i ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin n)).erase ⟨n - 1, by omega⟩,
        r i = 1 := fun i hi ↦ by
      have h1 := (Finset.mem_erase.mp hi).1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      exact hrest_one i (fun hv ↦ h2 (Fin.ext hv)) (fun hv ↦ h1 (Fin.ext hv))
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hlast_ne, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  rw [hrest]
  omega

/-- **Example 4.6(2b)** (`main.tex` line 975): for $k \ge 3$ and $2 \le n \le k - 1$,
$\mathbf{PC}_n(\mathrm{M}_k(\mathbb{C}))$ is not connected. -/
theorem not_connectedSpace_completeProjectionSet_cstarMatrix {k n : ℕ} (hk : 3 ≤ k)
    (hn2 : 2 ≤ n) (hnk : n ≤ k - 1) :
    ¬ ConnectedSpace (completeProjectionSet n (CStarMatrix (Fin k) (Fin k) ℂ)) := by
  intro hconn
  let r₁ : Fin n → ℕ := fun i ↦ if i.1 = 0 then 1 else if i.1 = n - 1 then k - (n - 1) else 1
  let r₂ : Fin n → ℕ := fun i ↦ if i.1 = 0 then 2 else if i.1 = n - 1 then k - n else 1
  have hr₁_pos : ∀ i : Fin n, 1 ≤ r₁ i := fun i ↦ by
    dsimp only [r₁]; split_ifs <;> omega
  have hr₂_pos : ∀ i : Fin n, 1 ≤ r₂ i := fun i ↦ by
    dsimp only [r₂]; split_ifs <;> omega
  have hne0 : n - 1 ≠ 0 := by omega
  have hr₁_sum : ∑ i : Fin n, r₁ i = k :=
    sum_fin_endpoints_add_rest hn2 r₁ (fun i hi0 hin ↦ by simp [r₁, hi0, hin])
      (by simp [r₁, hne0]; omega)
  have hr₂_sum : ∑ i : Fin n, r₂ i = k :=
    sum_fin_endpoints_add_rest hn2 r₂ (fun i hi0 hin ↦ by simp [r₂, hi0, hin])
      (by simp [r₂, hne0]; omega)
  obtain ⟨hQ₁_res, hQ₁_rk⟩ := stdOrthogMatrixTuple_spec r₁ hr₁_pos hr₁_sum hn2
  obtain ⟨hQ₂_res, hQ₂_rk⟩ := stdOrthogMatrixTuple_spec r₂ hr₂_pos hr₂_sum hn2
  let P₁ : completeProjectionSet n (CStarMatrix (Fin k) (Fin k) ℂ) :=
    ⟨stdOrthogMatrixTuple r₁ hr₁_sum, hQ₁_res.isComplete⟩
  let P₂ : completeProjectionSet n (CStarMatrix (Fin k) (Fin k) ℂ) :=
    ⟨stdOrthogMatrixTuple r₂ hr₂_sum, hQ₂_res.isComplete⟩
  have _ : PreconnectedSpace (completeProjectionSet n (CStarMatrix (Fin k) (Fin k) ℂ)) :=
    hconn.toPreconnectedSpace
  have hcomp : connectedComponent P₁ = connectedComponent P₂ :=
    (PreconnectedSpace.connectedComponent_eq_univ P₁).trans
      (PreconnectedSpace.connectedComponent_eq_univ P₂).symm
  have hrho := (connectedComponent_cstarMatrix_eq_iff P₁ P₂).mp hcomp
  have hval := congrFun hrho ⟨0, by omega⟩
  rw [matrixTraceTupleInvariant_def, matrixTraceTupleInvariant_def] at hval
  have h1 := hQ₁_rk ⟨0, by omega⟩
  have h2 := hQ₂_rk ⟨0, by omega⟩
  change (CStarMatrix.ofMatrix.symm (stdOrthogMatrixTuple r₁ hr₁_sum ⟨0, by omega⟩)).rank =
    (CStarMatrix.ofMatrix.symm (stdOrthogMatrixTuple r₂ hr₂_sum ⟨0, by omega⟩)).rank at hval
  rw [h1, h2] at hval
  simp [r₁, r₂] at hval

/-- Concrete `[Nontrivial]` witness for **Example 4.6** on $\mathrm{M}_3(\mathbb{C})$:
$\mathbf{PC}_3(\mathrm{M}_3(\mathbb{C}))$ is path-connected (and connected), whereas
$\mathbf{PC}_2(\mathrm{M}_3(\mathbb{C}))$ is disconnected (with concrete rank-$(1, 2)$ and
rank-$(2, 1)$ tuples lying in distinct connected components). -/
theorem witness_cstarMatrix_finThree_connectedness :
    PathConnectedSpace (completeProjectionSet 3 (CStarMatrix (Fin 3) (Fin 3) ℂ)) ∧
    ConnectedSpace (completeProjectionSet 3 (CStarMatrix (Fin 3) (Fin 3) ℂ)) ∧
    ¬ ConnectedSpace (completeProjectionSet 2 (CStarMatrix (Fin 3) (Fin 3) ℂ)) ∧
    ∃ P₁ P₂ : completeProjectionSet 2 (CStarMatrix (Fin 3) (Fin 3) ℂ),
      matrixTraceTupleInvariant P₁ 0 = 1 ∧
      matrixTraceTupleInvariant P₂ 0 = 2 ∧
      connectedComponent P₁ ≠ connectedComponent P₂ := by
  let r₁ : Fin 2 → ℕ := ![1, 2]
  let r₂ : Fin 2 → ℕ := ![2, 1]
  have hr₁_pos : ∀ i : Fin 2, 1 ≤ r₁ i := fun i ↦ by fin_cases i <;> decide
  have hr₂_pos : ∀ i : Fin 2, 1 ≤ r₂ i := fun i ↦ by fin_cases i <;> decide
  have hr₁_sum : ∑ i : Fin 2, r₁ i = 3 := by simp [r₁, Fin.sum_univ_two]
  have hr₂_sum : ∑ i : Fin 2, r₂ i = 3 := by simp [r₂, Fin.sum_univ_two]
  obtain ⟨hQ₁_res, hQ₁_rk⟩ := stdOrthogMatrixTuple_spec r₁ hr₁_pos hr₁_sum le_rfl
  obtain ⟨hQ₂_res, hQ₂_rk⟩ := stdOrthogMatrixTuple_spec r₂ hr₂_pos hr₂_sum le_rfl
  let P₁ : completeProjectionSet 2 (CStarMatrix (Fin 3) (Fin 3) ℂ) :=
    ⟨stdOrthogMatrixTuple r₁ hr₁_sum, hQ₁_res.isComplete⟩
  let P₂ : completeProjectionSet 2 (CStarMatrix (Fin 3) (Fin 3) ℂ) :=
    ⟨stdOrthogMatrixTuple r₂ hr₂_sum, hQ₂_res.isComplete⟩
  refine ⟨pathConnectedSpace_completeProjectionSet_cstarMatrix_self (by norm_num),
    connectedSpace_completeProjectionSet_cstarMatrix_self (by norm_num),
    not_connectedSpace_completeProjectionSet_cstarMatrix (k := 3) (n := 2) (by norm_num) le_rfl
      (by norm_num),
    P₁, P₂, ?_, ?_, ?_⟩
  · simpa [P₁, matrixTraceTupleInvariant_def, r₁] using hQ₁_rk 0
  · simpa [P₂, matrixTraceTupleInvariant_def, r₂] using hQ₂_rk 0
  · intro hconn
    have hrho := (connectedComponent_cstarMatrix_eq_iff P₁ P₂).mp hconn
    have hval := congrFun hrho 0
    have h1 : matrixTraceTupleInvariant P₁ 0 = 1 := by
      simpa [P₁, matrixTraceTupleInvariant_def, r₁] using hQ₁_rk 0
    have h2 : matrixTraceTupleInvariant P₂ 0 = 2 := by
      simpa [P₂, matrixTraceTupleInvariant_def, r₂] using hQ₂_rk 0
    omega

end CStarMatrixExamples

/-! ### Section 4.2: Example 4.7 — Path-Connectedness of
$\mathbf{PC}_n(\mathcal{Q}(H))$ -/

section CalkinExample

open ContinuousLinearMap

private lemma unitary_conj_of_orthogonal_partialIsometries {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ} {R R' V : Fin n → (H →L[ℂ] H)}
    (hR_proj : ∀ i, IsStarProjection (R i)) (hR'_proj : ∀ i, IsStarProjection (R' i))
    (hR_orth : ∀ i j, i ≠ j → R i * R j = 0)
    (hR'_orth : ∀ i j, i ≠ j → R' i * R' j = 0)
    (hR_sum : ∑ i, R i = 1) (hR'_sum : ∑ i, R' i = 1)
    (hV₁ : ∀ i, star (V i) * V i = R i) (hV₂ : ∀ i, V i * star (V i) = R' i) :
    let W := ∑ i : Fin n, V i
    W ∈ unitary (H →L[ℂ] H) ∧ ∀ i : Fin n, W * R i * star W = R' i := by
  have hVR : ∀ i : Fin n, V i * R i = V i := fun i ↦ by
    have hsq : star (V i * (R i - 1)) * (V i * (R i - 1)) = 0 := by
      rw [star_mul, star_sub, star_one, (hR_proj i).isSelfAdjoint.star_eq]
      calc (R i - 1) * star (V i) * (V i * (R i - 1))
          = (R i - 1) * (star (V i) * V i) * (R i - 1) := by simp only [mul_assoc]
        _ = (R i - 1) * R i * (R i - 1) := by rw [hV₁ i]
        _ = (R i * R i - R i) * (R i - 1) := by noncomm_ring
        _ = 0 := by rw [(hR_proj i).isIdempotentElem.eq, sub_self, zero_mul]
    have hn : ‖V i * (R i - 1)‖ ^ 2 = 0 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hsq, norm_zero]
    have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    rw [mul_sub, mul_one] at h0
    exact sub_eq_zero.mp h0
  have hR'V : ∀ i : Fin n, R' i * V i = V i := fun i ↦ by
    have hsq : star (star ((R' i - 1) * V i)) * star ((R' i - 1) * V i) = 0 := by
      rw [star_star, star_mul, star_sub, star_one, (hR'_proj i).isSelfAdjoint.star_eq]
      calc (R' i - 1) * V i * (star (V i) * (R' i - 1))
          = (R' i - 1) * (V i * star (V i)) * (R' i - 1) := by simp only [mul_assoc]
        _ = (R' i - 1) * R' i * (R' i - 1) := by rw [hV₂ i]
        _ = (R' i * R' i - R' i) * (R' i - 1) := by noncomm_ring
        _ = 0 := by rw [(hR'_proj i).isIdempotentElem.eq, sub_self, zero_mul]
    have hn : ‖(R' i - 1) * V i‖ ^ 2 = 0 := by
      rw [← norm_star ((R' i - 1) * V i), sq, ← CStarRing.norm_star_mul_self, hsq, norm_zero]
    have h0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    rw [sub_mul, one_mul] at h0
    exact sub_eq_zero.mp h0
  have hVs_R' : ∀ i : Fin n, star (V i) * R' i = star (V i) := fun i ↦ by
    have hs := congrArg star (hR'V i)
    rwa [star_mul, (hR'_proj i).isSelfAdjoint.star_eq] at hs
  have hR_Vs : ∀ i : Fin n, R i * star (V i) = star (V i) := fun i ↦ by
    have hs := congrArg star (hVR i)
    rwa [star_mul, (hR_proj i).isSelfAdjoint.star_eq] at hs
  have hVsV_ne : ∀ i j : Fin n, i ≠ j → star (V i) * V j = 0 := fun i j hij ↦ by
    calc star (V i) * V j = (star (V i) * R' i) * (R' j * V j) := by rw [hVs_R' i, hR'V j]
      _ = star (V i) * (R' i * R' j) * V j := by simp only [mul_assoc]
      _ = 0 := by rw [hR'_orth i j hij, mul_zero, zero_mul]
  have hVVs_ne : ∀ i j : Fin n, i ≠ j → V i * star (V j) = 0 := fun i j hij ↦ by
    calc V i * star (V j) = (V i * R i) * (R j * star (V j)) := by rw [hVR i, hR_Vs j]
      _ = V i * (R i * R j) * star (V j) := by simp only [mul_assoc]
      _ = 0 := by rw [hR_orth i j hij, mul_zero, zero_mul]
  let W : H →L[ℂ] H := ∑ i : Fin n, V i
  have hW_star : star W = ∑ i : Fin n, star (V i) := by rw [star_sum]
  have hstar_mul : star W * W = 1 := by
    rw [hW_star, Finset.sum_mul]
    have hrow : ∀ i : Fin n, star (V i) * W = R i := fun i ↦ by
      dsimp only [W]
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact hV₁ i
      · intro j _ hji; exact hVsV_ne i j hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    calc ∑ x : Fin n, star (V x) * W = ∑ x : Fin n, R x := Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = 1 := hR_sum
  have hmul_star : W * star W = 1 := by
    rw [hW_star]
    dsimp only [W]
    rw [Finset.sum_mul]
    have hrow : ∀ i : Fin n, V i * (∑ j : Fin n, star (V j)) = R' i := fun i ↦ by
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact hV₂ i
      · intro j _ hji; exact hVVs_ne i j hji.symm
      · intro hi; exact absurd (Finset.mem_univ i) hi
    calc ∑ x : Fin n, V x * ∑ j : Fin n, star (V j) = ∑ x : Fin n, R' x :=
          Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = 1 := hR'_sum
  have hW_mem : W ∈ unitary (H →L[ℂ] H) := Unitary.mem_iff.mpr ⟨hstar_mul, hmul_star⟩
  refine ⟨hW_mem, fun i ↦ ?_⟩
  have hWR : W * R i = V i := by
    dsimp only [W]
    rw [Finset.sum_mul, Finset.sum_eq_single i]
    · exact hVR i
    · intro j _ hji
      calc V j * R i = (V j * R j) * R i := by rw [hVR j]
        _ = V j * (R j * R i) := by rw [mul_assoc]
        _ = 0 := by rw [hR_orth j i hji, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hV_Wstar : V i * star W = R' i := by
    rw [hW_star, Finset.mul_sum, Finset.sum_eq_single i]
    · exact hV₂ i
    · intro j _ hji; exact hVVs_ne i j hji.symm
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hWR, hV_Wstar]

private lemma not_isCompactOperator_of_calkin_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {R : H →L[ℂ] H}
    (hne : calkinStarAlgHom H R ≠ 0) : ¬ IsCompactOperator R := fun hK ↦
  hne (by rw [calkinStarAlgHom_apply]; exact calkinMk_eq_zero_iff.mpr hK)

/-- **Example 4.7** (`\label{exa4a}`, `main.tex` lines 979–999):
let $H$ be a separable infinite-dimensional complex Hilbert space (`¬ FiniteDimensional ℂ H`) and
$\mathcal{Q}(H) = \mathcal{B}(H) / \mathcal{K}(H)$ be the Calkin algebra. Then for every $n \ge 2$,
$\mathbf{PC}_n(\mathcal{Q}(H))$ is path-connected (`PathConnectedSpace`). -/
theorem pathConnectedSpace_completeProjectionSet_calkinAlgebra (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H]
    (hH : ¬ FiniteDimensional ℂ H) {n : ℕ} (hn : 2 ≤ n) :
    PathConnectedSpace (completeProjectionSet n (CalkinAlgebra ℂ H)) := by
  let _ : PartialOrder (CalkinAlgebra ℂ H) := CStarAlgebra.spectralOrder (CalkinAlgebra ℂ H)
  have _ : StarOrderedRing (CalkinAlgebra ℂ H) :=
    CStarAlgebra.spectralOrderedRing (CalkinAlgebra ℂ H)
  have _ : Nontrivial (CalkinAlgebra ℂ H) := nontrivial_calkinAlgebra_of_not_finiteDimensional hH
  obtain ⟨R₀, hR₀_proj, hR₀_nc, hR₀_orth, hR₀_sum⟩ :=
    exists_orthogonal_noncompact_projections H hH (n := n) (by omega)
  let Q₀_fun : Fin n → CalkinAlgebra ℂ H := fun i ↦ calkinStarAlgHom H (R₀ i)
  have hQ₀_res : IsOrthogonalResolution Q₀_fun := by
    refine ⟨⟨hn, fun i ↦ ⟨(hR₀_proj i).map (calkinStarAlgHom H), fun h0 ↦ ?_, fun h1 ↦ ?_⟩⟩,
      ?_, fun i j hij ↦ ?_⟩
    · have hcpt : IsCompactOperator (R₀ i) := by
        rw [← calkinMk_eq_zero_iff]
        simpa [Q₀_fun, calkinStarAlgHom_apply] using h0
      exact hR₀_nc i hcpt
    · obtain ⟨j, hij⟩ : ∃ j : Fin n, j ≠ i := by
        by_cases hi0 : i.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi0] at h⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
      have hj_zero : calkinStarAlgHom H (R₀ j) = 0 := by
        calc calkinStarAlgHom H (R₀ j) = 1 * calkinStarAlgHom H (R₀ j) := (one_mul _).symm
          _ = Q₀_fun i * Q₀_fun j := by rw [← h1]
          _ = calkinStarAlgHom H (R₀ i * R₀ j) := by rw [map_mul]
          _ = 0 := by rw [hR₀_orth i j hij.symm, map_zero]
      have hcpt : IsCompactOperator (R₀ j) := by
        rw [← calkinMk_eq_zero_iff]
        simpa [calkinStarAlgHom_apply] using hj_zero
      exact hR₀_nc j hcpt
    · dsimp only [Q₀_fun]
      rw [← map_sum, hR₀_sum, map_one]
    · dsimp only [Q₀_fun]
      rw [← map_mul, hR₀_orth i j hij, map_zero]
  let Q₀ : completeProjectionSet n (CalkinAlgebra ℂ H) :=
    ⟨Q₀_fun, hQ₀_res.isComplete⟩
  refine ⟨⟨Q₀⟩, fun P P' ↦ ?_⟩
  let Q : Fin n → CalkinAlgebra ℂ H := P.2.completeOrthogProj
  let Q' : Fin n → CalkinAlgebra ℂ H := P'.2.completeOrthogProj
  obtain ⟨hQ_res, _, -⟩ := P.2.isOrthogonalResolution_completeOrthogProj
  obtain ⟨hQ'_res, _, -⟩ := P'.2.isOrthogonalResolution_completeOrthogProj
  obtain ⟨R, hR_proj, hR_orth, hR_sum, hR_lift⟩ := exists_orthogonal_projection_lift_calkin H
    (n := n) (by omega) Q (fun i ↦ hQ_res.1.isStarProjection i) hQ_res.2.2 hQ_res.2.1
  obtain ⟨R', hR'_proj, hR'_orth, hR'_sum, hR'_lift⟩ := exists_orthogonal_projection_lift_calkin H
    (n := n) (by omega) Q' (fun i ↦ hQ'_res.1.isStarProjection i) hQ'_res.2.2 hQ'_res.2.1
  have hR_nc : ∀ i : Fin n, ¬ IsCompactOperator (R i) := fun i ↦
    not_isCompactOperator_of_calkin_ne_zero ((hR_lift i).symm ▸ hQ_res.1.ne_zero i)
  have hR'_nc : ∀ i : Fin n, ¬ IsCompactOperator (R' i) := fun i ↦
    not_isCompactOperator_of_calkin_ne_zero ((hR'_lift i).symm ▸ hQ'_res.1.ne_zero i)
  have hex_V : ∀ i : Fin n, ∃ V : H →L[ℂ] H, star V * V = R i ∧ V * star V = R' i := fun i ↦
    exists_isPartialIsometry_of_not_isCompactOperator (hR_proj i) (hR'_proj i)
      (hR_nc i) (hR'_nc i)
  choose V hV₁ hV₂ using hex_V
  obtain ⟨hW_mem, hW_conj⟩ := unitary_conj_of_orthogonal_partialIsometries hR_proj hR'_proj
    hR_orth hR'_orth hR_sum hR'_sum hV₁ hV₂
  let W_u : unitary (H →L[ℂ] H) := ⟨∑ i : Fin n, V i, hW_mem⟩
  let U_u : unitary (CalkinAlgebra ℂ H) := Unitary.mapStarAlgHom (calkinStarAlgHom H) W_u
  have hU_conj : ∀ i : Fin n, (U_u : CalkinAlgebra ℂ H) * Q i * star (U_u : CalkinAlgebra ℂ H) =
      Q' i := fun i ↦ by
    have hproj := congrArg (calkinStarAlgHom H) (hW_conj i)
    rw [map_mul, map_mul, map_star, hR_lift i, hR'_lift i] at hproj
    exact hproj
  have hU_path : U_u ∈ Subgroup.pathComponentOne (unitary (CalkinAlgebra ℂ H)) :=
    Unitary.mapStarAlgHom_mem_pathComponentOne (calkinStarAlgHom H)
      (Unitary.unitary_mem_pathComponentOne_continuousLinearMap W_u)
  have hQQ'_h : IsTupleHomotopic Q Q' := by
    change Joined (1 : unitary (CalkinAlgebra ℂ H)) U_u at hU_path
    obtain ⟨γ⟩ := hU_path
    have hcont_val : Continuous fun t : unitInterval ↦ (γ t : CalkinAlgebra ℂ H) :=
      continuous_subtype_val.comp γ.continuous
    let F : C(unitInterval, completeProjectionSet n (CalkinAlgebra ℂ H)) :=
      ⟨fun t ↦ ⟨fun i ↦ (γ t : CalkinAlgebra ℂ H) * Q i * star (γ t : CalkinAlgebra ℂ H),
        hQ_res.isComplete.unitary_conj (γ t)⟩,
        Continuous.subtype_mk
          (continuous_pi fun i ↦ ((hcont_val.mul continuous_const).mul hcont_val.star)) _⟩
    refine ⟨F, ?_, ?_⟩
    · ext i; simp [F]
    · ext i; simp [F, hU_conj i]
  have hPQ : IsTupleHomotopic (P : Fin n → _) Q :=
    P.2.isTupleHomotopic_completeOrthogProj
  have hQ'P' : IsTupleHomotopic Q' (P' : Fin n → _) :=
    P'.2.isTupleHomotopic_completeOrthogProj.symm
  exact (isTupleHomotopic_iff_joined.mp ((hPQ.trans hQQ'_h).trans hQ'P')).2.2

/-- Concrete `[Nontrivial]` witness for **Example 4.7** on $\ell^2(\mathbb{N}, \mathbb{C})$:
the Calkin algebra $\mathcal{Q}(\ell^2(\mathbb{N}, \mathbb{C}))$ is nontrivial,
$\mathbf{PC}_2(\mathcal{Q}(\ell^2(\mathbb{N}, \mathbb{C})))$ is path-connected, and it contains
the Calkin image of the two orthogonal non-compact projections from
`witness_lp_nat_two_noncompact_projections` as well as a swapped pair joined to it by a
continuous path. -/
theorem witness_calkin_lp_nat_two_path_complete :
    let L2 := lp (fun _ : ℕ ↦ ℂ) 2
    Nontrivial (CalkinAlgebra ℂ L2) ∧
    PathConnectedSpace (completeProjectionSet 2 (CalkinAlgebra ℂ L2)) ∧
    ∃ P₁ P₂ : completeProjectionSet 2 (CalkinAlgebra ℂ L2),
      P₁ ≠ P₂ ∧ Joined P₁ P₂ := by
  let L2 := lp (fun _ : ℕ ↦ ℂ) 2
  have _ : SeparableSpace L2 := lp.separableSpace (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨hnt, R, hR_proj, hR_nc, hR01, hR_add, _, -, -⟩ :=
    witness_lp_nat_two_noncompact_projections
  have hinf : ¬ FiniteDimensional ℂ L2 := nontrivial_calkinAlgebra_iff.mp hnt
  have hpc : PathConnectedSpace (completeProjectionSet 2 (CalkinAlgebra ℂ L2)) :=
    pathConnectedSpace_completeProjectionSet_calkinAlgebra L2 hinf (by norm_num)
  let q₀ : CalkinAlgebra ℂ L2 := calkinStarAlgHom L2 (R 0)
  let q₁ : CalkinAlgebra ℂ L2 := calkinStarAlgHom L2 (R 1)
  have hq₀_proj : IsStarProjection q₀ := (hR_proj 0).map (calkinStarAlgHom L2)
  have hq₁_proj : IsStarProjection q₁ := (hR_proj 1).map (calkinStarAlgHom L2)
  have hq₀_ne0 : q₀ ≠ 0 := fun h ↦
    hR_nc 0 (calkinMk_eq_zero_iff.mp (by simpa [q₀, calkinStarAlgHom_apply] using h))
  have hq₁_ne0 : q₁ ≠ 0 := fun h ↦
    hR_nc 1 (calkinMk_eq_zero_iff.mp (by simpa [q₁, calkinStarAlgHom_apply] using h))
  have hq_sum : q₀ + q₁ = 1 := by
    dsimp only [q₀, q₁]
    rw [← map_add, hR_add, map_one]
  have hq₀₁ : q₀ * q₁ = 0 := by
    dsimp only [q₀, q₁]
    rw [← map_mul, hR01, map_zero]
  have hq₁₀ : q₁ * q₀ = 0 := by
    have hs := congrArg star hq₀₁
    simpa only [star_mul, hq₀_proj.isSelfAdjoint.star_eq, hq₁_proj.isSelfAdjoint.star_eq,
      star_zero] using hs
  have hq₀_ne1 : q₀ ≠ 1 := fun h ↦ hq₁_ne0 (by simpa [h] using hq₀₁)
  have hq₁_ne1 : q₁ ≠ 1 := fun h ↦ hq₀_ne0 (by simpa [h] using hq₀₁)
  let p₁_fun : Fin 2 → CalkinAlgebra ℂ L2 := Fin.cases q₀ (fun _ ↦ q₁)
  let p₂_fun : Fin 2 → CalkinAlgebra ℂ L2 := Fin.cases q₁ (fun _ ↦ q₀)
  have hp₁_res : IsOrthogonalResolution p₁_fun := by
    refine ⟨⟨le_rfl, fun i ↦ ?_⟩, ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact ⟨hq₀_proj, hq₀_ne0, hq₀_ne1⟩
      · exact ⟨hq₁_proj, hq₁_ne0, hq₁_ne1⟩
    · rw [Fin.sum_univ_two]
      exact hq_sum
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hq₀₁
      · exact hq₁₀
      · exact absurd rfl hij
  have hp₂_res : IsOrthogonalResolution p₂_fun := by
    refine ⟨⟨le_rfl, fun i ↦ ?_⟩, ?_, fun i j hij ↦ ?_⟩
    · fin_cases i
      · exact ⟨hq₁_proj, hq₁_ne0, hq₁_ne1⟩
      · exact ⟨hq₀_proj, hq₀_ne0, hq₀_ne1⟩
    · rw [Fin.sum_univ_two]
      rw [add_comm]
      exact hq_sum
    · fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hq₁₀
      · exact hq₀₁
      · exact absurd rfl hij
  let P₁ : completeProjectionSet 2 (CalkinAlgebra ℂ L2) :=
    ⟨p₁_fun, hp₁_res.isComplete⟩
  let P₂ : completeProjectionSet 2 (CalkinAlgebra ℂ L2) :=
    ⟨p₂_fun, hp₂_res.isComplete⟩
  have hP_ne : P₁ ≠ P₂ := fun heq ↦ by
    have h0 : q₀ = q₁ :=
      congrArg (fun P : completeProjectionSet 2 _ ↦
        (P : Fin 2 → CalkinAlgebra ℂ L2) 0) heq
    have hq0 : q₀ = 0 := by
      have hmul : q₀ * q₀ = 0 := by
        calc q₀ * q₀ = q₀ * q₁ := congrArg (q₀ * ·) h0
          _ = 0 := hq₀₁
      rwa [hq₀_proj.isIdempotentElem.eq] at hmul
    exact hq₀_ne0 hq0
  exact ⟨hnt, hpc, P₁, P₂, hP_ne, @PathConnectedSpace.joined _ _ hpc P₁ P₂⟩

end CalkinExample

end Papers.arxiv_1210_4670

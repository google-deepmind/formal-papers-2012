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

public import PaperLib.Analysis.CStarAlgebra.ReducedModulus
public import Papers.arxiv_1210_4670.EquivalenceCriteria

import PaperLib.Analysis.CStarAlgebra.Hereditary
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Section 2: Representations and Suprema Concerning Complete $n$-Tuples of Projections

This module formalizes Section 2 of Shanwen Hu and Yifeng Xue, *Completeness of $n$--tuple of
projections in $C^*$--algebras* (`arXiv:1210.4670v1`, `main.tex`),
covering the Moore–Penrose inverse and Kaplansky orthogonalization lemmas, the canonical orthogonal
resolution $Q_i = A^{-1/2} P_i A^{-1/2}$ and idempotent partition $E_i = P_i A^{-1}$, equality of
generated unital $C^*$-subalgebras $C^*(P_1, \dots, P_n) = C^*(E_1, \dots, E_n)$, the weighted
pencil inverse formula (Proposition 2.4), and the projection supremum $P_{i_1} \vee \cdots \vee
P_{i_k}$ with its corner and ambient rational representations (Proposition 2.5):

* **Lemma 2.1 & Remark 2.2** (`\label{lem3a}`,
  `Papers.arxiv_1210_4670.existsUnique_moorePenrose_of_isolated`,
  `Papers.arxiv_1210_4670.moorePenrose_eq_inv_of_zero_notMem_spectrum`):
  existence and uniqueness of the positive commuting Moore–Penrose inverse $B^\dagger \in
  \mathcal{A}_+$ when $0 \in \sigma(B)$ is an isolated point (or $0 \notin \sigma(B)$, where
  $B^\dagger = B^{-1}$).
* **Lemma 2.3** (`\label{lem3b}`,
  `Papers.arxiv_1210_4670.idempotent_orthogonalize_existsUnique`):
  invertibility of $P + P^* - 1$, projection and range-sharing properties of
  $R = P (P + P^* - 1)^{-1}$, and uniqueness among projections satisfying $P R' = R'$ and
  $R' P = P$.
* **Generated $C^*$-subalgebra & Equation (2.1)** (`\label{3eqa}`,
  `Papers.arxiv_1210_4670.IsComplete.completeIdempotent`,
  `Papers.arxiv_1210_4670.IsComplete.completeOrthogProj`,
  `Papers.arxiv_1210_4670.IsComplete.topologicalClosure_adjoin_eq_completeIdempotent`):
  $C^*(P_1, \dots, P_n) = C^*(E_1, \dots, E_n)$ where $E_i = P_i A^{-1} = A^{1/2} Q_i A^{-1/2}$
  and $Q_i = A^{-1/2} P_i A^{-1/2} \in \mathbf{PO}_n(\mathcal{A})$.
* **Proposition 2.4** (`\label{prop3a}`, `Papers.arxiv_1210_4670.IsComplete.inv_weighted_sum_eq`):
  for $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$ with $A = \sum_{i=1}^n P_i$ and nonzero
  scalars $\lambda_1, \dots, \lambda_n \in \mathbb{C} \setminus \{0\}$,
  $(\sum_{i=1}^n \lambda_i P_i)^{-1} = A^{-1} (\sum_{i=1}^n \lambda_i^{-1} P_i) A^{-1}$.
* **Projection join & Proposition 2.5** (`\label{prop3b}`,
  `Papers.arxiv_1210_4670.IsComplete.subtupleJoin`,
  `Papers.arxiv_1210_4670.IsComplete.le_subtupleJoin`,
  `Papers.arxiv_1210_4670.IsComplete.subtupleJoin_le`,
  `Papers.arxiv_1210_4670.IsComplete.subtupleJoin_eq_corner_inv`,
  `Papers.arxiv_1210_4670.IsComplete.subtupleJoin_eq_sq_add_compl_inv`):
  least upper bound $P_{i_1} \vee \cdots \vee P_{i_k} = A_0^\dagger A_0$ in the projection order
  and its explicit corner-inverse and ambient inverse formulas.

## Main declarations

- `Papers.arxiv_1210_4670.existsUnique_moorePenrose_of_isolated`,
  `Papers.arxiv_1210_4670.moorePenrose_eq_inv_of_zero_notMem_spectrum`
- `Papers.arxiv_1210_4670.idempotent_orthogonalize_existsUnique`
- `Papers.arxiv_1210_4670.IsComplete.sumUnit`,
  `Papers.arxiv_1210_4670.IsComplete.completeIdempotent`,
  `Papers.arxiv_1210_4670.IsComplete.completeOrthogProj`,
  `Papers.arxiv_1210_4670.IsComplete.isOrthogonalResolution_completeOrthogProj`,
  `Papers.arxiv_1210_4670.IsComplete.topologicalClosure_adjoin_eq_completeIdempotent`
- `Papers.arxiv_1210_4670.IsComplete.inv_weighted_sum_eq`
- `Papers.arxiv_1210_4670.IsComplete.subtupleJoin`,
  `Papers.arxiv_1210_4670.IsComplete.isStarProjection_subtupleJoin`,
  `Papers.arxiv_1210_4670.IsComplete.le_subtupleJoin`,
  `Papers.arxiv_1210_4670.IsComplete.subtupleJoin_le`,
  `Papers.arxiv_1210_4670.IsComplete.subtupleJoin_eq_corner_inv`,
  `Papers.arxiv_1210_4670.IsComplete.subtupleJoin_eq_sq_add_compl_inv`

## Source correspondence

- `main.tex`:
  - Lemma 2.1 & Remark 2.2 (`\label{lem3a}`, lines 332–346):
    `Papers.arxiv_1210_4670.existsUnique_moorePenrose_of_isolated`,
    `Papers.arxiv_1210_4670.moorePenrose_eq_inv_of_zero_notMem_spectrum`.
  - Lemma 2.3 (`\label{lem3b}`, lines 349–356):
    `Papers.arxiv_1210_4670.idempotent_orthogonalize_existsUnique`.
  - Section 2 representations & Equation (2.1) (`\label{3eqa}`, lines 358–371):
    `Papers.arxiv_1210_4670.IsComplete.completeIdempotent`,
    `Papers.arxiv_1210_4670.IsComplete.completeOrthogProj`,
    `Papers.arxiv_1210_4670.IsComplete.isOrthogonalResolution_completeOrthogProj`,
    `Papers.arxiv_1210_4670.IsComplete.topologicalClosure_adjoin_eq_completeIdempotent`.
  - Proposition 2.4 (`\label{prop3a}`, lines 373–382):
    `Papers.arxiv_1210_4670.IsComplete.inv_weighted_sum_eq`.
  - Projection join & Proposition 2.5 (`\label{prop3b}`,
    lines 384–466): `Papers.arxiv_1210_4670.IsComplete.subtupleJoin`,
    `Papers.arxiv_1210_4670.IsComplete.le_subtupleJoin`,
    `Papers.arxiv_1210_4670.IsComplete.subtupleJoin_le`,
    `Papers.arxiv_1210_4670.IsComplete.subtupleJoin_eq_corner_inv`,
    `Papers.arxiv_1210_4670.IsComplete.subtupleJoin_eq_sq_add_compl_inv`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped CStarAlgebra ComplexOrder

namespace Papers.arxiv_1210_4670

open CStarAlgebra

/-! ### Section 2.1: Lemma 2.1, Remark 2.2, and Lemma 2.3 -/

section FoundationalLemmas

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Lemma 2.1**: if $B \in \mathcal{A}_+$ and $0$ is not an accumulation point
of $\sigma_{\mathbb{R}}(B)$ (in particular, when $0 \in \sigma_{\mathbb{R}}(B)$ is an isolated
point), then there exists a unique element $G \in \mathcal{A}_+$ satisfying
$B G B = B$, $G B G = G$, and $B G = G B$, namely `moorePenrose B`. -/
theorem existsUnique_moorePenrose_of_isolated {B : A} (hB : 0 ≤ B)
    (hiso : ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ B))) :
    ∃! G : A, 0 ≤ G ∧ B * G * B = B ∧ G * B * G = G ∧ B * G = G * B := by
  have hpos : 0 < spectralLowerBound B := (spectralLowerBound_pos_iff_not_accPt hB).mpr hiso
  refine ⟨moorePenrose B, ⟨moorePenrose_nonneg hB, mul_moorePenrose_mul_self hB hpos,
    moorePenrose_mul_self_mul hB hpos, commute_moorePenrose B⟩, ?_⟩
  rintro G ⟨-, h1, h2, hcomm⟩
  exact eq_moorePenrose_of_commute hB h1 h2 hcomm

/-- **Remark 2.2**: when $B \in \mathcal{A}_+$ satisfies $0 \notin \sigma_{\mathbb{R}}(B)$,
$B$ is invertible and `moorePenrose B` coincides with `Ring.inverse B` (i.e. $B^{-1}$). -/
theorem moorePenrose_eq_inv_of_zero_notMem_spectrum {B : A} (hB : 0 ≤ B)
    (h0 : (0 : ℝ) ∉ spectrum ℝ B) :
    IsUnit B ∧ moorePenrose B = Ring.inverse B := by
  have hu : IsUnit B := spectrum.isUnit_of_zero_notMem ℝ h0
  exact ⟨hu, moorePenrose_eq_ringInverse_of_isUnit hB hu⟩

/-- **Lemma 2.3**: for every idempotent $P \in \mathcal{A}$:
1. $P + P^* - 1$ is invertible in $\mathcal{A}$ (`hp.isUnit_add_star_sub_one`).
2. $R = P (P + P^* - 1)^{-1}$ (`kaplanskyOrthogonalize P`) is a $*$-projection satisfying
   $P R = R$ and $R P = P$.
3. Any $*$-projection $R' \in \mathcal{A}$ satisfying $P R' = R'$ and $R' P = P$ equals $R$. -/
theorem idempotent_orthogonalize_existsUnique {P : A} (hP : IsIdempotentElem P) :
    IsUnit (P + star P - 1) ∧
    kaplanskyOrthogonalize P = P * ↑(hP.isUnit_add_star_sub_one.unit⁻¹ : Aˣ) ∧
    IsStarProjection (kaplanskyOrthogonalize P) ∧
    P * kaplanskyOrthogonalize P = kaplanskyOrthogonalize P ∧
    kaplanskyOrthogonalize P * P = P ∧
    ∀ R' : A, IsStarProjection R' → P * R' = R' → R' * P = P → R' = kaplanskyOrthogonalize P :=
  ⟨hP.isUnit_add_star_sub_one,
   hP.kaplanskyOrthogonalize_eq_mul_inv,
   isStarProjection_kaplanskyOrthogonalize hP,
   mul_kaplanskyOrthogonalize hP,
   kaplanskyOrthogonalize_mul_self hP,
   fun _ hR' hPR' hR'P ↦ eq_kaplanskyOrthogonalize_of_mul_eq hR' hPR' hR'P⟩

end FoundationalLemmas

/-! ### Section 2.2: Canonical Orthogonal Resolution, Idempotents, and Proposition 2.4 -/

section CanonicalResolution

/-- Bundled invertible sum $A = \sum_{i=1}^n P_i \in \mathcal{A}^\times$ of a completeSpace
projection
tuple $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$. -/
noncomputable def IsComplete.sumUnit {A : Type*} [CStarAlgebra A] {n : ℕ} {P : Fin n → A}
    (hP : IsComplete P) : Aˣ :=
  hP.hasInvertibleSum.2.unit

/-- Underlying value `(hP.sumUnit : A) = ∑ i, P i`. -/
@[simp, grind =]
theorem IsComplete.coe_sumUnit {A : Type*} [CStarAlgebra A] {n : ℕ} {P : Fin n → A}
    (hP : IsComplete P) : (hP.sumUnit : A) = ∑ i, P i :=
  IsUnit.unit_spec hP.hasInvertibleSum.2

/-- Associated idempotent $E_i = P_i A^{-1}$ of a completeSpace projection tuple. -/
noncomputable def IsComplete.completeIdempotent {A : Type*} [CStarAlgebra A] {n : ℕ}
    {P : Fin n → A} (hP : IsComplete P) (i : Fin n) : A :=
  P i * (↑hP.sumUnit⁻¹ : A)

/-- Definitional unfolding of `IsComplete.completeIdempotent`. -/
theorem IsComplete.completeIdempotent_def {A : Type*} [CStarAlgebra A] {n : ℕ}
    {P : Fin n → A} (hP : IsComplete P) (i : Fin n) :
    hP.completeIdempotent i = P i * (↑hP.sumUnit⁻¹ : A) := rfl

/-- Associated orthogonal projection $Q_i = A^{-1/2} P_i A^{-1/2}$ of a completeSpace projection
tuple,
defined using the spectral order of $\mathcal{A}$. -/
noncomputable def IsComplete.completeOrthogProj {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} {P : Fin n → A} (_hP : IsComplete P) (i : Fin n) : A :=
  (∑ j, P j) ^ (-(1 / 2 : ℝ)) * P i * (∑ j, P j) ^ (-(1 / 2 : ℝ))

/-- Definitional unfolding of `IsComplete.completeOrthogProj`. -/
theorem IsComplete.completeOrthogProj_def {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} {P : Fin n → A} (hP : IsComplete P) (i : Fin n) :
    hP.completeOrthogProj i =
      (∑ j, P j) ^ (-(1 / 2 : ℝ)) * P i * (∑ j, P j) ^ (-(1 / 2 : ℝ)) := rfl

private lemma sqrt_sum_mul_rpow_neg_half {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} {P : Fin n → A} (hP : IsComplete P) :
    CFC.sqrt (∑ j, P j) * (∑ j, P j) ^ (-(1 / 2 : ℝ)) = 1 ∧
      (∑ j, P j) ^ (-(1 / 2 : ℝ)) * CFC.sqrt (∑ j, P j) = 1 ∧
      (∑ j, P j) ^ (-(1 / 2 : ℝ)) * (∑ j, P j) ^ (-(1 / 2 : ℝ)) = (↑hP.sumUnit⁻¹ : A) := by
  have hS_nn : 0 ≤ ∑ j, P j := Finset.sum_nonneg fun j _ ↦ (hP.1.isStarProjection j).nonneg
  have hS_unit : IsUnit (∑ j, P j) := hP.hasInvertibleSum.2
  have h1 : CFC.sqrt (∑ j, P j) * (∑ j, P j) ^ (-(1 / 2 : ℝ)) = 1 := by
    calc CFC.sqrt (∑ j, P j) * (∑ j, P j) ^ (-(1 / 2 : ℝ))
        = (∑ j, P j) ^ (1 / 2 : ℝ) * (∑ j, P j) ^ (-(1 / 2 : ℝ)) := by rw [CFC.sqrt_eq_rpow]
      _ = (∑ j, P j) ^ ((1 / 2 : ℝ) + -(1 / 2 : ℝ)) := (CFC.rpow_add hS_unit).symm
      _ = (∑ j, P j) ^ (0 : ℝ) := by norm_num
      _ = 1 := CFC.rpow_zero _ hS_nn
  have h2 : (∑ j, P j) ^ (-(1 / 2 : ℝ)) * CFC.sqrt (∑ j, P j) = 1 := by
    calc (∑ j, P j) ^ (-(1 / 2 : ℝ)) * CFC.sqrt (∑ j, P j)
        = (∑ j, P j) ^ (-(1 / 2 : ℝ)) * (∑ j, P j) ^ (1 / 2 : ℝ) := by rw [CFC.sqrt_eq_rpow]
      _ = (∑ j, P j) ^ (-(1 / 2 : ℝ) + (1 / 2 : ℝ)) := (CFC.rpow_add hS_unit).symm
      _ = (∑ j, P j) ^ (0 : ℝ) := by norm_num
      _ = 1 := CFC.rpow_zero _ hS_nn
  have h3 : (∑ j, P j) ^ (-(1 / 2 : ℝ)) * (∑ j, P j) ^ (-(1 / 2 : ℝ)) = (↑hP.sumUnit⁻¹ : A) := by
    have hu_nn : 0 ≤ (hP.sumUnit : A) := hP.coe_sumUnit ▸ hS_nn
    calc (∑ j, P j) ^ (-(1 / 2 : ℝ)) * (∑ j, P j) ^ (-(1 / 2 : ℝ))
        = (hP.sumUnit : A) ^ (-(1 / 2 : ℝ)) * (hP.sumUnit : A) ^ (-(1 / 2 : ℝ)) := by
            rw [hP.coe_sumUnit]
      _ = (hP.sumUnit : A) ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) :=
            (CFC.rpow_add hP.sumUnit.isUnit).symm
      _ = (hP.sumUnit : A) ^ (-1 : ℝ) := by norm_num
      _ = (↑hP.sumUnit⁻¹ : A) := CFC.rpow_neg_one_eq_inv hP.sumUnit hu_nn
  exact ⟨h1, h2, h3⟩

/-- Algebraic relations of the idempotents $E_i = P_i A^{-1}$ (Section 2, lines 359–363):
$E_i^2 = E_i$, $E_i E_j = 0$ ($i \neq j$), $E_i P_i = P_i$, $P_i E_i = E_i$,
$\sum_{i=1}^n E_i = 1$, and $P_i = \omega(E_i) = E_i (E_i + E_i^* - 1)^{-1}$. -/
theorem IsComplete.completeIdempotent_properties {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {n : ℕ} {P : Fin n → A} (hP : IsComplete P) :
    (∀ i, IsIdempotentElem (hP.completeIdempotent i)) ∧
    (∀ i j, i ≠ j → hP.completeIdempotent i * hP.completeIdempotent j = 0) ∧
    (∀ i, hP.completeIdempotent i * P i = P i ∧ P i * hP.completeIdempotent i =
      hP.completeIdempotent i) ∧
    ∑ i, hP.completeIdempotent i = 1 ∧
    ∀ i, P i = kaplanskyOrthogonalize (hP.completeIdempotent i) := by
  have hdiag (i : Fin n) : P i * (↑hP.sumUnit⁻¹ : A) * P i = P i :=
    hP.mul_inv_sum_mul_self hP.coe_sumUnit i
  have hoff {i j : Fin n} (hij : i ≠ j) : P i * (↑hP.sumUnit⁻¹ : A) * P j = 0 :=
    hP.mul_inv_sum_mul_of_ne hP.coe_sumUnit hij
  have hidem (i : Fin n) : IsIdempotentElem (hP.completeIdempotent i) := by
    rw [IsIdempotentElem, hP.completeIdempotent_def]
    calc (P i * (↑hP.sumUnit⁻¹ : A)) * (P i * (↑hP.sumUnit⁻¹ : A))
        = (P i * (↑hP.sumUnit⁻¹ : A) * P i) * (↑hP.sumUnit⁻¹ : A) := by simp only [mul_assoc]
      _ = P i * (↑hP.sumUnit⁻¹ : A) := by rw [hdiag i]
  have horth (i j : Fin n) (hij : i ≠ j) :
      hP.completeIdempotent i * hP.completeIdempotent j = 0 := by
    rw [hP.completeIdempotent_def, hP.completeIdempotent_def]
    calc (P i * (↑hP.sumUnit⁻¹ : A)) * (P j * (↑hP.sumUnit⁻¹ : A))
        = (P i * (↑hP.sumUnit⁻¹ : A) * P j) * (↑hP.sumUnit⁻¹ : A) := by simp only [mul_assoc]
      _ = 0 := by rw [hoff hij, zero_mul]
  have hEP (i : Fin n) : hP.completeIdempotent i * P i = P i ∧
      P i * hP.completeIdempotent i = hP.completeIdempotent i := by
    refine ⟨hdiag i, ?_⟩
    rw [hP.completeIdempotent_def, ← mul_assoc, (hP.1.isStarProjection i).isIdempotentElem.eq]
  have hsum : ∑ i, hP.completeIdempotent i = 1 := by
    simp only [hP.completeIdempotent_def, ← Finset.sum_mul, ← hP.coe_sumUnit,
      hP.sumUnit.mul_inv]
  refine ⟨hidem, horth, hEP, hsum, fun i ↦ ?_⟩
  exact eq_kaplanskyOrthogonalize_of_mul_eq (hP.1.isStarProjection i) (hEP i).1 (hEP i).2

/-- Equality of generated unital $C^*$-subalgebras (Section 2, lines 364–365):
$C^*(P_1, \dots, P_n) = C^*(E_1, \dots, E_n)$, modeled as the topological closure of the unital
$*$-subalgebra `StarAlgebra.adjoin ℂ` generated by the range of the tuple. -/
theorem IsComplete.topologicalClosure_adjoin_eq_completeIdempotent {A : Type*} [CStarAlgebra A]
    {n : ℕ} {P : Fin n → A} (hP : IsComplete P) :
    (StarAlgebra.adjoin ℂ (Set.range P)).topologicalClosure =
      (StarAlgebra.adjoin ℂ (Set.range hP.completeIdempotent)).topologicalClosure := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hinv_mem : ∀ (S : StarSubalgebra ℂ A), IsClosed (S : Set A) →
      ∀ (u : Aˣ), (u : A) ∈ S → (↑u⁻¹ : A) ∈ S := fun S hS_cl u hu_mem ↦ by
    have _ : CompleteSpace S := hS_cl.completeSpace_coe
    let uS_elem : S := ⟨(u : A), hu_mem⟩
    have huS : IsUnit uS_elem :=
      (isUnit_map_starAlgHom_iff S.subtype Subtype.val_injective (x := uS_elem)).mp u.isUnit
    obtain ⟨v, hv⟩ := huS
    have hmul : (u : A) * ((↑v⁻¹ : S) : A) = 1 := by
      change (uS_elem * (↑v⁻¹ : S) : S).1 = 1
      rw [← hv, v.mul_inv]
      rfl
    have hval : ((↑v⁻¹ : S) : A) = (↑u⁻¹ : A) := calc
      ((↑v⁻¹ : S) : A) = ((↑u⁻¹ : A) * (u : A)) * ((↑v⁻¹ : S) : A) := by rw [u.inv_mul, one_mul]
      _ = (↑u⁻¹ : A) * ((u : A) * ((↑v⁻¹ : S) : A)) := by rw [mul_assoc]
      _ = (↑u⁻¹ : A) := by rw [hmul, mul_one]
    exact hval ▸ (↑v⁻¹ : S).2
  let SP := (StarAlgebra.adjoin ℂ (Set.range P)).topologicalClosure
  let SE := (StarAlgebra.adjoin ℂ (Set.range hP.completeIdempotent)).topologicalClosure
  have hSP_cl : IsClosed (SP : Set A) := StarSubalgebra.isClosed_topologicalClosure _
  have hSE_cl : IsClosed (SE : Set A) := StarSubalgebra.isClosed_topologicalClosure _
  obtain ⟨hidem, _, _, _, hP_kap⟩ := hP.completeIdempotent_properties
  refine le_antisymm ?_ ?_
  · refine StarSubalgebra.topologicalClosure_minimal ?_ hSE_cl
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hEi_mem : hP.completeIdempotent i ∈ SE :=
      StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨i, rfl⟩)
    rw [hP_kap i, (hidem i).kaplanskyOrthogonalize_eq_mul_inv]
    refine SE.mul_mem hEi_mem (hinv_mem SE hSE_cl _ ?_)
    rw [(hidem i).isUnit_add_star_sub_one.unit_spec]
    exact SE.sub_mem (SE.add_mem hEi_mem (SE.star_mem' hEi_mem)) SE.one_mem
  · refine StarSubalgebra.topologicalClosure_minimal ?_ hSP_cl
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hPi_mem : ∀ j : Fin n, P j ∈ SP := fun j ↦
      StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨j, rfl⟩)
    rw [hP.completeIdempotent_def]
    refine SP.mul_mem (hPi_mem i) (hinv_mem SP hSP_cl hP.sumUnit ?_)
    rw [hP.coe_sumUnit]
    exact SP.sum_mem fun j _ ↦ hPi_mem j

/-- For $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$, the tuple
$Q_i = A^{-1/2} P_i A^{-1/2}$ belongs to $\mathbf{PO}_n(\mathcal{A})$ and satisfies Equation
(2.1): $P_i = A^{1/2} Q_i A^{1/2}$ and $E_i = A^{1/2} Q_i A^{-1/2}$. -/
theorem IsComplete.isOrthogonalResolution_completeOrthogProj {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {n : ℕ} {P : Fin n → A} (hP : IsComplete P) :
    IsOrthogonalResolution hP.completeOrthogProj ∧
    (∀ i, P i = CFC.sqrt (∑ j, P j) * hP.completeOrthogProj i * CFC.sqrt (∑ j, P j)) ∧
    (∀ i, hP.completeIdempotent i =
      CFC.sqrt (∑ j, P j) * hP.completeOrthogProj i * (∑ j, P j) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨h1, h2, h3⟩ := sqrt_sum_mul_rpow_neg_half hP
  let h : A := (∑ j, P j) ^ (-(1 / 2 : ℝ))
  let s : A := CFC.sqrt (∑ j, P j)
  have hh_sa : IsSelfAdjoint h := CFC.rpow_nonneg.isSelfAdjoint
  have hP_rec (i : Fin n) : P i = s * hP.completeOrthogProj i * s := by
    rw [hP.completeOrthogProj_def]
    calc P i = 1 * P i * 1 := by simp
      _ = (s * h) * P i * (h * s) := by rw [h1, h2]
      _ = s * (h * P i * h) * s := by simp only [mul_assoc]
  have hE_rec (i : Fin n) : hP.completeIdempotent i = s * hP.completeOrthogProj i * h := by
    rw [hP.completeIdempotent_def, ← h3, hP.completeOrthogProj_def]
    calc P i * (h * h) = 1 * P i * (h * h) := by rw [one_mul]
      _ = (s * h) * P i * (h * h) := by rw [h1]
      _ = s * (h * P i * h) * h := by simp only [mul_assoc]
  have hQ_proj (i : Fin n) : IsStarProjection (hP.completeOrthogProj i) := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, hP.completeOrthogProj_def]
      calc (h * P i * h) * (h * P i * h)
          = h * (P i * (h * h) * P i) * h := by simp only [mul_assoc]
        _ = h * (P i * (↑hP.sumUnit⁻¹ : A) * P i) * h := by rw [h3]
        _ = h * P i * h := by rw [hP.mul_inv_sum_mul_self hP.coe_sumUnit i]
    · rw [IsSelfAdjoint, hP.completeOrthogProj_def, star_mul, star_mul, hh_sa.star_eq,
        (hP.1.isStarProjection i).isSelfAdjoint.star_eq, mul_assoc]
  have hQ_orth (i j : Fin n) (hij : i ≠ j) :
      hP.completeOrthogProj i * hP.completeOrthogProj j = 0 := by
    rw [hP.completeOrthogProj_def, hP.completeOrthogProj_def]
    calc (h * P i * h) * (h * P j * h)
        = h * (P i * (h * h) * P j) * h := by simp only [mul_assoc]
      _ = h * (P i * (↑hP.sumUnit⁻¹ : A) * P j) * h := by rw [h3]
      _ = 0 := by rw [hP.mul_inv_sum_mul_of_ne hP.coe_sumUnit hij, mul_zero, zero_mul]
  have hQ_sum : ∑ i, hP.completeOrthogProj i = 1 := by
    simp only [hP.completeOrthogProj_def, ← Finset.sum_mul, ← Finset.mul_sum]
    have hS_nn : 0 ≤ ∑ j, P j := Finset.sum_nonneg fun j _ ↦ (hP.1.isStarProjection j).nonneg
    calc h * (∑ i : Fin n, P i) * h
        = h * (s * s) * h := by
            dsimp only [s]
            rw [CFC.sqrt_mul_sqrt_self _ hS_nn]
      _ = (h * s) * (s * h) := by simp only [mul_assoc]
      _ = 1 := by rw [h2, h1, mul_one]
  have hQ_tuple : IsProjectionTuple hP.completeOrthogProj := by
    refine ⟨hP.1.1, fun i ↦ ⟨hQ_proj i, ?_, ?_⟩⟩
    · intro h0
      exact hP.1.ne_zero i (by rw [hP_rec i, h0, mul_zero, zero_mul])
    · intro h1_i
      have ⟨k, hk_ne⟩ : ∃ k : Fin n, k ≠ i := by
        by_cases hi : i = ⟨0, by have := hP.1.1; omega⟩
        · exact ⟨⟨1, by have := hP.1.1; omega⟩, fun heq ↦ by
            have hv := congrArg Fin.val (heq.trans hi); simp at hv⟩
        · exact ⟨⟨0, by have := hP.1.1; omega⟩, Ne.symm hi⟩
      have hQk0 : hP.completeOrthogProj k = 0 := by
        have hmul := hQ_orth i k hk_ne.symm
        rwa [h1_i, one_mul] at hmul
      exact hP.1.ne_zero k (by rw [hP_rec k, hQk0, mul_zero, zero_mul])
  exact ⟨⟨hQ_tuple, hQ_sum, hQ_orth⟩, hP_rec, hE_rec⟩

/-- **Proposition 2.4**: for $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$
with $A = \sum_{i=1}^n P_i$ and nonzero scalars $\lambda_1, \dots, \lambda_n \in \mathbb{C}
\setminus \{0\}$, $\sum_{i=1}^n \lambda_i P_i$ is invertible in $\mathcal{A}$ with explicit inverse
$A^{-1} (\sum_{i=1}^n \lambda_i^{-1} P_i) A^{-1}$. -/
theorem IsComplete.inv_weighted_sum_eq {A : Type*} [CStarAlgebra A] {n : ℕ} {P : Fin n → A}
    (hP : IsComplete P) {lam : Fin n → ℂ} (hlam : ∀ i, lam i ≠ 0) :
    IsUnit (∑ i, lam i • P i) ∧
    (∑ i, lam i • P i) * ((↑hP.sumUnit⁻¹ : A) * (∑ i, (lam i)⁻¹ • P i) * (↑hP.sumUnit⁻¹ : A)) = 1 ∧
    ((↑hP.sumUnit⁻¹ : A) * (∑ i, (lam i)⁻¹ • P i) * (↑hP.sumUnit⁻¹ : A)) * (∑ i, lam i • P i) = 1 ∧
    Ring.inverse (∑ i, lam i • P i) =
      (↑hP.sumUnit⁻¹ : A) * (∑ i, (lam i)⁻¹ • P i) * (↑hP.sumUnit⁻¹ : A) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨hQ_res, hP_rec, -⟩ := hP.isOrthogonalResolution_completeOrthogProj
  obtain ⟨h1, h2, h3⟩ := sqrt_sum_mul_rpow_neg_half hP
  let h : A := (∑ j, P j) ^ (-(1 / 2 : ℝ))
  let s : A := CFC.sqrt (∑ j, P j)
  let Q : Fin n → A := hP.completeOrthogProj
  have hQ_orth := hQ_res.2.2
  have hQ_sum := hQ_res.2.1
  have hQ_idem (i : Fin n) : Q i * Q i = Q i := (hQ_res.1.isStarProjection i).isIdempotentElem.eq
  have hL_eq : (∑ i, lam i • P i) = s * (∑ i, lam i • Q i) * s := by
    have hterm : ∀ i : Fin n, lam i • P i = s * (lam i • Q i) * s := fun i ↦ by
      rw [hP_rec i, mul_smul_comm, smul_mul_assoc]
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul, ← Finset.mul_sum]
  have hR_eq : (↑hP.sumUnit⁻¹ : A) * (∑ i, (lam i)⁻¹ • P i) * (↑hP.sumUnit⁻¹ : A) =
      h * (∑ i, (lam i)⁻¹ • Q i) * h := by
    have hterm : ∀ i : Fin n, (↑hP.sumUnit⁻¹ : A) * ((lam i)⁻¹ • P i) * (↑hP.sumUnit⁻¹ : A) =
        h * ((lam i)⁻¹ • Q i) * h := fun i ↦ by
      have hQi : Q i = h * P i * h := hP.completeOrthogProj_def i
      have hh3 : (↑hP.sumUnit⁻¹ : A) = h * h := h3.symm
      rw [hh3, hQi, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
      simp only [mul_assoc]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ hterm i,
      ← Finset.sum_mul, ← Finset.mul_sum]
  have hmid_mul : ∀ (f g : Fin n → ℂ), (∀ i, f i * g i = 1) →
      (∑ i, f i • Q i) * (∑ j, g j • Q j) = 1 := fun f g hfg ↦ by
    rw [Finset.sum_mul]
    have hrow : ∀ i : Fin n, (f i • Q i) * ∑ j, g j • Q j = Q i := fun i ↦ by
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [smul_mul_smul_comm, hfg i, one_smul, hQ_idem i]
      · intro j _ hji
        rw [smul_mul_smul_comm, hQ_orth i j hji.symm, smul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [Finset.sum_congr rfl fun i _ ↦ hrow i, hQ_sum]
  have hmul_lr : (∑ i, lam i • P i) *
      ((↑hP.sumUnit⁻¹ : A) * (∑ i, (lam i)⁻¹ • P i) * (↑hP.sumUnit⁻¹ : A)) = 1 := by
    rw [hL_eq, hR_eq]
    calc (s * (∑ i, lam i • Q i) * s) * (h * (∑ i, (lam i)⁻¹ • Q i) * h)
        = s * ((∑ i, lam i • Q i) * ((s * h) * (∑ i, (lam i)⁻¹ • Q i))) * h := by
            simp only [mul_assoc]
      _ = s * 1 * h := by
            rw [h1, one_mul, hmid_mul lam (fun i ↦ (lam i)⁻¹) fun i ↦ mul_inv_cancel₀ (hlam i)]
      _ = 1 := by rw [mul_one, h1]
  have hmul_rl : ((↑hP.sumUnit⁻¹ : A) * (∑ i, (lam i)⁻¹ • P i) * (↑hP.sumUnit⁻¹ : A)) *
      (∑ i, lam i • P i) = 1 := by
    rw [hL_eq, hR_eq]
    calc (h * (∑ i, (lam i)⁻¹ • Q i) * h) * (s * (∑ i, lam i • Q i) * s)
        = h * ((∑ i, (lam i)⁻¹ • Q i) * ((h * s) * (∑ i, lam i • Q i))) * s := by
            simp only [mul_assoc]
      _ = h * 1 * s := by
            rw [h2, one_mul, hmid_mul (fun i ↦ (lam i)⁻¹) lam fun i ↦ inv_mul_cancel₀ (hlam i)]
      _ = 1 := by rw [mul_one, h2]
  let u : Aˣ := ⟨∑ i, lam i • P i,
    (↑hP.sumUnit⁻¹ : A) * (∑ i, (lam i)⁻¹ • P i) * (↑hP.sumUnit⁻¹ : A), hmul_lr, hmul_rl⟩
  have hrinv : Ring.inverse (∑ i, lam i • P i) =
      (↑hP.sumUnit⁻¹ : A) * (∑ i, (lam i)⁻¹ • P i) * (↑hP.sumUnit⁻¹ : A) :=
    Ring.inverse_unit u
  exact ⟨u.isUnit, hmul_lr, hmul_rl, hrinv⟩

end CanonicalResolution

/-! ### Section 2.3: Projection Join $P_{i_1} \vee \cdots \vee P_{i_k}$ and Proposition 2.5 -/

section SubtupleJoin

/-- For $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$ and an index subset
`I : Finset (Fin n)`, the projection supremum $\bigvee_{i \in I} P_i$ is defined as
$A_0^\dagger A_0$ where $A_0 = \sum_{i \in I} P_i$ (lines 384–390 of `main.tex`). -/
noncomputable def IsComplete.subtupleJoin {A : Type*} [CStarAlgebra A]
    {n : ℕ} {P : Fin n → A} (_hP : IsComplete P) (I : Finset (Fin n)) : A :=
  moorePenrose (∑ i ∈ I, P i) * (∑ i ∈ I, P i)

/-- Definitional unfolding of `IsComplete.subtupleJoin`. -/
theorem IsComplete.subtupleJoin_def {A : Type*} [CStarAlgebra A]
    {n : ℕ} {P : Fin n → A} (hP : IsComplete P) (I : Finset (Fin n)) :
    hP.subtupleJoin I = moorePenrose (∑ i ∈ I, P i) * (∑ i ∈ I, P i) := rfl

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] in
private lemma spectralLowerBound_pos_subtuple_sum {n : ℕ} {P : Fin n → A} (hP : IsComplete P)
    (I : Finset (Fin n)) :
    0 < spectralLowerBound (∑ i ∈ I, P i) := by
  by_cases hI : I = ∅
  · subst hI
    simp [spectralLowerBound_zero]
  · obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hI
    let A₀ : A := ∑ i ∈ I, P i
    have hA₀_nn : 0 ≤ A₀ := Finset.sum_nonneg fun i _ ↦ (hP.1.isStarProjection i).nonneg
    have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ by
      have hle : P i₀ ≤ A₀ :=
        Finset.single_le_sum (fun i _ ↦ (hP.1.isStarProjection i).nonneg) hi₀
      rw [h0] at hle
      exact hP.1.ne_zero i₀ (le_antisymm hle (hP.1.isStarProjection i₀).nonneg)
    -- By Theorem 1.2, P_i A⁻¹ P_j = δ_{ij} P_i, so A₀ A⁻¹ A₀ = A₀
    have hA_nn : 0 ≤ (hP.sumUnit : A) :=
      hP.coe_sumUnit ▸ Finset.sum_nonneg fun j _ ↦ (hP.1.isStarProjection j).nonneg
    have hinv_nn : 0 ≤ (↑hP.sumUnit⁻¹ : A) := CFC.inv_nonneg_of_nonneg hP.sumUnit hA_nn
    have hmul_eq : A₀ * (↑hP.sumUnit⁻¹ : A) * A₀ = A₀ := by
      dsimp only [A₀]
      rw [Finset.sum_mul, Finset.sum_mul]
      have hrow : ∀ i ∈ I, (P i * (↑hP.sumUnit⁻¹ : A)) * ∑ j ∈ I, P j = P i := fun i hi ↦ by
        rw [Finset.mul_sum, Finset.sum_eq_single i]
        · exact hP.mul_inv_sum_mul_self hP.coe_sumUnit i
        · intro j _ hji
          exact hP.mul_inv_sum_mul_of_ne hP.coe_sumUnit hji.symm
        · intro hi_not; exact absurd hi hi_not
      exact Finset.sum_congr rfl hrow
    have hinv_ne : (↑hP.sumUnit⁻¹ : A) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_mul] at hmul_eq
      exact hA₀_ne hmul_eq.symm
    have hle := inv_norm_le_spectralLowerBound_of_mul_mul_eq hA₀_nn hinv_nn hinv_ne hmul_eq
    have hpos_inv : (0 : ENNReal) < (ENNReal.ofReal ‖(↑hP.sumUnit⁻¹ : A)‖)⁻¹ := by
      rw [ENNReal.inv_pos]
      exact ENNReal.ofReal_ne_top
    exact hpos_inv.trans_le hle

/-- For $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$ and any `I : Finset (Fin n)`,
`0` is not an accumulation point of $\sigma_{\mathbb{R}}(\sum_{i \in I} P_i)$, and
`hP.subtupleJoin I` is a $*$-projection in $\mathcal{A}$. -/
theorem IsComplete.isStarProjection_subtupleJoin {A : Type*} [CStarAlgebra A] {n : ℕ}
    {P : Fin n → A} (hP : IsComplete P) (I : Finset (Fin n)) :
    ¬ AccPt (0 : ℝ) (𝓟 (spectrum ℝ (∑ i ∈ I, P i))) ∧
      IsStarProjection (hP.subtupleJoin I) := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hA₀_nn : 0 ≤ ∑ i ∈ I, P i :=
    Finset.sum_nonneg fun i _ ↦ (hP.1.isStarProjection i).nonneg
  have hpos := spectralLowerBound_pos_subtuple_sum hP I
  have hiso := (spectralLowerBound_pos_iff_not_accPt hA₀_nn).mp hpos
  rw [hP.subtupleJoin_def, ← commute_moorePenrose (∑ i ∈ I, P i)]
  exact ⟨hiso, isStarProjection_mul_moorePenrose hA₀_nn hpos⟩

section SubtupleJoinOrder

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Upper-bound property of `hP.subtupleJoin I` (lines 393–398 of `main.tex`):
for every $i \in I$, $P_i \le \bigvee_{r \in I} P_r$. -/
theorem IsComplete.le_subtupleJoin {n : ℕ} {P : Fin n → A} (hP : IsComplete P)
    {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) :
    P i ≤ hP.subtupleJoin I := by
  let A₀ : A := ∑ r ∈ I, P r
  have hA₀_nn : 0 ≤ A₀ := Finset.sum_nonneg fun r _ ↦ (hP.1.isStarProjection r).nonneg
  have hpos := spectralLowerBound_pos_subtuple_sum hP I
  let J : A := hP.subtupleJoin I
  have hJ_proj : IsStarProjection J := (hP.isStarProjection_subtupleJoin I).2
  have hJA₀ : J * A₀ = A₀ := by
    dsimp only [J]
    rw [hP.subtupleJoin_def, ← commute_moorePenrose A₀, mul_moorePenrose_mul_self hA₀_nn hpos]
  have h1J_A₀ : (1 - J) * A₀ * (1 - J) = 0 := by
    have hsub : (1 - J) * A₀ = 0 := by rw [sub_mul, one_mul, hJA₀, sub_self]
    rw [hsub, zero_mul]
  have hPi_le_A₀ : P i ≤ A₀ :=
    Finset.single_le_sum (fun r _ ↦ (hP.1.isStarProjection r).nonneg) hi
  have hconj : (1 - J) * P i * (1 - J) ≤ (1 - J) * A₀ * (1 - J) :=
    hJ_proj.one_sub.isSelfAdjoint.conjugate_le_conjugate hPi_le_A₀
  rw [h1J_A₀] at hconj
  have hsq0 : star (P i * (1 - J)) * (P i * (1 - J)) = 0 := by
    have hid : star (P i * (1 - J)) * (P i * (1 - J)) = (1 - J) * P i * (1 - J) := by
      rw [star_mul, hJ_proj.one_sub.isSelfAdjoint.star_eq,
        (hP.1.isStarProjection i).isSelfAdjoint.star_eq]
      calc ((1 - J) * P i) * (P i * (1 - J))
          = (1 - J) * (P i * P i) * (1 - J) := by simp only [mul_assoc]
        _ = (1 - J) * P i * (1 - J) := by rw [(hP.1.isStarProjection i).isIdempotentElem.eq]
    exact le_antisymm (hid ▸ hconj) (star_mul_self_nonneg _)
  have hmul0 : P i * (1 - J) = 0 := by
    have hn : ‖P i * (1 - J)‖ ^ 2 = 0 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hsq0, norm_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hPiJ : P i * J = P i := by
    have h1 := sub_eq_zero.mp (by rwa [mul_sub, mul_one] at hmul0)
    exact h1.symm
  have hJPi : J * P i = P i := by
    have hs := congrArg star hPiJ
    rwa [star_mul, hJ_proj.isSelfAdjoint.star_eq,
      (hP.1.isStarProjection i).isSelfAdjoint.star_eq] at hs
  have hdiff_proj : IsStarProjection (J - P i) := by
    refine ⟨?_, hJ_proj.isSelfAdjoint.sub (hP.1.isStarProjection i).isSelfAdjoint⟩
    rw [IsIdempotentElem]
    calc (J - P i) * (J - P i)
        = J * J - J * P i - P i * J + P i * P i := by noncomm_ring
      _ = J - P i := by
          rw [hJ_proj.isIdempotentElem.eq, hJPi, hPiJ,
            (hP.1.isStarProjection i).isIdempotentElem.eq]
          abel
  exact sub_nonneg.mp hdiff_proj.nonneg

/-- Least-upper-bound property of `hP.subtupleJoin I` (lines 392–393 of `main.tex`):
if $R \in \mathcal{A}$ is a $*$-projection satisfying $P_i \le R$ for all $i \in I$, then
$\bigvee_{i \in I} P_i \le R$. -/
theorem IsComplete.subtupleJoin_le {n : ℕ} {P : Fin n → A} (hP : IsComplete P)
    {I : Finset (Fin n)} {R : A} (hR : IsStarProjection R) (hbound : ∀ i ∈ I, P i ≤ R) :
    hP.subtupleJoin I ≤ R := by
  let A₀ : A := ∑ i ∈ I, P i
  let J : A := hP.subtupleJoin I
  have hJ_proj : IsStarProjection J := (hP.isStarProjection_subtupleJoin I).2
  have hRP_i : ∀ i ∈ I, R * P i = P i := fun i hi ↦ by
    have hconj := hR.one_sub.isSelfAdjoint.conjugate_le_conjugate (hbound i hi)
    have hrhs : (1 - R) * R * (1 - R) = 0 := by rw [hR.one_sub_mul_self, zero_mul]
    rw [hrhs] at hconj
    have hsq0 : star (P i * (1 - R)) * (P i * (1 - R)) = 0 := by
      have hid : star (P i * (1 - R)) * (P i * (1 - R)) = (1 - R) * P i * (1 - R) := by
        rw [star_mul, hR.one_sub.isSelfAdjoint.star_eq,
          (hP.1.isStarProjection i).isSelfAdjoint.star_eq]
        calc ((1 - R) * P i) * (P i * (1 - R))
            = (1 - R) * (P i * P i) * (1 - R) := by simp only [mul_assoc]
          _ = (1 - R) * P i * (1 - R) := by rw [(hP.1.isStarProjection i).isIdempotentElem.eq]
      exact le_antisymm (hid ▸ hconj) (star_mul_self_nonneg _)
    have hmul0 : P i * (1 - R) = 0 := by
      have hn : ‖P i * (1 - R)‖ ^ 2 = 0 := by
        rw [sq, ← CStarRing.norm_star_mul_self, hsq0, norm_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    have hPiR : P i * R = P i := (sub_eq_zero.mp (by rwa [mul_sub, mul_one] at hmul0)).symm
    have hs := congrArg star hPiR
    rwa [star_mul, hR.isSelfAdjoint.star_eq, (hP.1.isStarProjection i).isSelfAdjoint.star_eq] at hs
  have hRA₀ : R * A₀ = A₀ := by
    dsimp only [A₀]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hRP_i
  have hRJ : R * J = J := by
    dsimp only [J]
    rw [hP.subtupleJoin_def, ← commute_moorePenrose A₀, ← mul_assoc, hRA₀]
  have hJR : J * R = J := by
    have hs := congrArg star hRJ
    rwa [star_mul, hJ_proj.isSelfAdjoint.star_eq, hR.isSelfAdjoint.star_eq] at hs
  have hdiff_proj : IsStarProjection (R - J) := by
    refine ⟨?_, hR.isSelfAdjoint.sub hJ_proj.isSelfAdjoint⟩
    rw [IsIdempotentElem]
    calc (R - J) * (R - J) = R * R - R * J - J * R + J * J := by noncomm_ring
      _ = R - J := by rw [hR.isIdempotentElem.eq, hRJ, hJR, hJ_proj.isIdempotentElem.eq]; abel
  exact sub_nonneg.mp hdiff_proj.nonneg

/-- `hP.subtupleJoin I` equals Kaplansky's orthogonalization of $\sum_{i \in I} E_i$
(Equation (2.4)):
$\bigvee_{i \in I} P_i = (\sum_{i \in I} E_i) (\sum_{i \in I} (E_i + E_i^*) - 1)^{-1}$. -/
theorem IsComplete.subtupleJoin_eq_kaplanskyOrthogonalize {n : ℕ} {P : Fin n → A}
    (hP : IsComplete P) (I : Finset (Fin n)) :
    IsIdempotentElem (∑ i ∈ I, hP.completeIdempotent i) ∧
    hP.subtupleJoin I = kaplanskyOrthogonalize (∑ i ∈ I, hP.completeIdempotent i) := by
  let A₀ : A := ∑ i ∈ I, P i
  let E₀ : A := ∑ i ∈ I, hP.completeIdempotent i
  let J : A := hP.subtupleJoin I
  obtain ⟨hidem, horth, _, _, _⟩ := hP.completeIdempotent_properties
  have hE₀_idem : IsIdempotentElem E₀ := by
    rw [IsIdempotentElem]
    dsimp only [E₀]
    rw [Finset.sum_mul]
    have hrow : ∀ i ∈ I, hP.completeIdempotent i * ∑ j ∈ I, hP.completeIdempotent j =
        hP.completeIdempotent i := fun i hi ↦ by
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact (hidem i).eq
      · intro j _ hji; exact horth i j hji.symm
      · intro hi_not; exact absurd hi hi_not
    exact Finset.sum_congr rfl hrow
  have hE₀_eq : E₀ = A₀ * (↑hP.sumUnit⁻¹ : A) := by
    dsimp only [E₀, A₀]
    simp only [hP.completeIdempotent_def, Finset.sum_mul]
  have hE₀_A₀ : E₀ * A₀ = A₀ := by
    rw [hE₀_eq]
    dsimp only [A₀]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact hP.mul_inv_sum_mul_self hP.coe_sumUnit i
    · intro j _ hji; exact hP.mul_inv_sum_mul_of_ne hP.coe_sumUnit hji.symm
    · intro hi_not; exact absurd hi hi_not
  have hA₀_nn : 0 ≤ A₀ := Finset.sum_nonneg fun i _ ↦ (hP.1.isStarProjection i).nonneg
  have hpos := spectralLowerBound_pos_subtuple_sum hP I
  have hJ_proj : IsStarProjection J := (hP.isStarProjection_subtupleJoin I).2
  have hE₀_J : E₀ * J = J := by
    dsimp only [J]
    rw [hP.subtupleJoin_def, ← commute_moorePenrose A₀, ← mul_assoc, hE₀_A₀]
  have hJ_E₀ : J * E₀ = E₀ := by
    dsimp only [J]
    rw [hP.subtupleJoin_def, hE₀_eq, ← commute_moorePenrose A₀, ← mul_assoc,
      mul_moorePenrose_mul_self hA₀_nn hpos]
  exact ⟨hE₀_idem, eq_kaplanskyOrthogonalize_of_mul_eq hJ_proj hE₀_J hJ_E₀⟩

/-- **Proposition 2.5, Equation (2.2)**:
for $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$ with $A = \sum_{i=1}^n P_i$,
$Q_i = A^{-1/2} P_i A^{-1/2}$, and `I : Finset (Fin n)` with $Q_0 = \sum_{i \in I} Q_i$, the
compression $Q_0 A Q_0$ is invertible in the unital corner $Q_0 \mathcal{A} Q_0$, and denoting its
corner inverse by $W \in Q_0 \mathcal{A} Q_0$ (so $Q_0 W Q_0 = W$ and $(Q_0 A Q_0) W = Q_0 =
W (Q_0 A Q_0)$), one has
$\bigvee_{i \in I} P_i = A^{1/2} W A^{1/2}$. -/
theorem IsComplete.subtupleJoin_eq_corner_inv {n : ℕ} {P : Fin n → A} (hP : IsComplete P)
    (I : Finset (Fin n)) :
    let Q₀ : A := ∑ i ∈ I, hP.completeOrthogProj i
    let S : A := ∑ j, P j
    ∃! W : A,
      Q₀ * W * Q₀ = W ∧
      (Q₀ * S * Q₀) * W = Q₀ ∧
      W * (Q₀ * S * Q₀) = Q₀ ∧
      hP.subtupleJoin I = CFC.sqrt S * W * CFC.sqrt S := by
  classical
  obtain ⟨hQ_res, _, hE_rec⟩ := hP.isOrthogonalResolution_completeOrthogProj
  obtain ⟨_, h2, _⟩ := sqrt_sum_mul_rpow_neg_half hP
  let S : A := ∑ j, P j
  let Q : Fin n → A := hP.completeOrthogProj
  let Q₀ : A := ∑ i ∈ I, Q i
  let Q₁ : A := 1 - Q₀
  have hQ₀_proj : IsStarProjection Q₀ := by
    refine ⟨?_, isSelfAdjoint_sum I fun i _ ↦ (hQ_res.1.isStarProjection i).isSelfAdjoint⟩
    rw [IsIdempotentElem]
    dsimp only [Q₀]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (hQ_res.1.isStarProjection i).isIdempotentElem.eq
    · intro j _ hji; exact hQ_res.2.2 i j hji.symm
    · intro hi_not; exact absurd hi hi_not
  have hQ₁_proj : IsStarProjection Q₁ := hQ₀_proj.one_sub
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (hP.1.isStarProjection j).nonneg
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_algebraMap_le_of_nonneg_isUnit hS_nn hP.hasInvertibleSum.2
  have hblock_unit : IsUnit (Q₀ * S * Q₀ + Q₁) := by
    let m : ℝ := min c 1
    have hm_pos : 0 < m := lt_min hc_pos zero_lt_one
    have hQ₀S_ge : c • Q₀ ≤ Q₀ * S * Q₀ := by
      have hconj := hQ₀_proj.isSelfAdjoint.conjugate_le_conjugate hc_le
      rwa [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
        hQ₀_proj.isIdempotentElem.eq] at hconj
    have hm_le : algebraMap ℝ A m ≤ Q₀ * S * Q₀ + Q₁ := by
      rw [Algebra.algebraMap_eq_smul_one, show (1 : A) = Q₀ + Q₁ by dsimp [Q₁]; abel, smul_add]
      refine add_le_add
        ((smul_le_smul_of_nonneg_right (min_le_left c 1) hQ₀_proj.nonneg).trans hQ₀S_ge) ?_
      have hq1 := smul_le_smul_of_nonneg_right (min_le_right c 1) hQ₁_proj.nonneg
      rwa [one_smul] at hq1
    exact isUnit_of_algebraMap_le hm_pos hm_le
  have hQ₀SQ₀_mem : Q₀ * (Q₀ * S * Q₀) * Q₀ = Q₀ * S * Q₀ := by
    calc Q₀ * (Q₀ * S * Q₀) * Q₀ = (Q₀ * Q₀) * S * (Q₀ * Q₀) := by simp only [mul_assoc]
      _ = Q₀ * S * Q₀ := by rw [hQ₀_proj.isIdempotentElem.eq]
  obtain ⟨W, hQ₀WQ₀, hSW, hWS⟩ := exists_corner_inv_of_add_compl_isUnit hQ₀_proj.isIdempotentElem
    hQ₀_proj.mul_one_sub_self hQ₀_proj.one_sub_mul_self hQ₀SQ₀_mem hblock_unit
  have hW_sa : IsSelfAdjoint W := by
    have hSW_star : (Q₀ * S * Q₀) * star W = Q₀ := by
      have hs := congrArg star hWS
      rw [star_mul, star_mul, star_mul, hQ₀_proj.isSelfAdjoint.star_eq,
        hS_nn.isSelfAdjoint.star_eq] at hs
      simpa only [mul_assoc] using hs
    have hQW_star : Q₀ * star W * Q₀ = star W := by
      have hs := congrArg star hQ₀WQ₀
      rw [star_mul, star_mul, hQ₀_proj.isSelfAdjoint.star_eq] at hs
      simpa only [mul_assoc] using hs
    have hQ₀_starW : Q₀ * star W = star W := by
      calc Q₀ * star W = Q₀ * (Q₀ * star W * Q₀) := by conv_lhs => rw [← hQW_star]
        _ = (Q₀ * Q₀) * star W * Q₀ := by simp only [mul_assoc]
        _ = star W := by rw [hQ₀_proj.isIdempotentElem.eq, hQW_star]
    calc star W = Q₀ * star W := hQ₀_starW.symm
      _ = (W * (Q₀ * S * Q₀)) * star W := by rw [hWS]
      _ = W * ((Q₀ * S * Q₀) * star W) := by rw [mul_assoc]
      _ = W * Q₀ := by rw [hSW_star]
      _ = W := by
          calc W * Q₀ = (Q₀ * W * Q₀) * Q₀ := by conv_lhs => rw [← hQ₀WQ₀]
            _ = Q₀ * W * (Q₀ * Q₀) := by simp only [mul_assoc]
            _ = W := by rw [hQ₀_proj.isIdempotentElem.eq, hQ₀WQ₀]
  let J' : A := CFC.sqrt S * W * CFC.sqrt S
  have hQ₀W : Q₀ * W = W := by
    calc Q₀ * W = Q₀ * (Q₀ * W * Q₀) := by conv_lhs => rw [← hQ₀WQ₀]
      _ = (Q₀ * Q₀) * W * Q₀ := by simp only [mul_assoc]
      _ = W := by rw [hQ₀_proj.isIdempotentElem.eq, hQ₀WQ₀]
  have hWQ₀ : W * Q₀ = W := by
    calc W * Q₀ = (Q₀ * W * Q₀) * Q₀ := by conv_lhs => rw [← hQ₀WQ₀]
      _ = Q₀ * W * (Q₀ * Q₀) := by simp only [mul_assoc]
      _ = W := by rw [hQ₀_proj.isIdempotentElem.eq, hQ₀WQ₀]
  have hJ'_proj : IsStarProjection J' := by
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem]
      dsimp only [J']
      calc (CFC.sqrt S * W * CFC.sqrt S) * (CFC.sqrt S * W * CFC.sqrt S)
          = CFC.sqrt S * (W * (CFC.sqrt S * CFC.sqrt S) * W) * CFC.sqrt S := by
              simp only [mul_assoc]
        _ = CFC.sqrt S * (W * S * W) * CFC.sqrt S := by rw [CFC.sqrt_mul_sqrt_self S hS_nn]
        _ = CFC.sqrt S * ((W * (Q₀ * S * Q₀)) * W) * CFC.sqrt S := by
              have hWSW : W * S * W = (W * (Q₀ * S * Q₀)) * W := by
                calc W * S * W = (W * Q₀) * S * (Q₀ * W) := by rw [hWQ₀, hQ₀W]
                  _ = (W * (Q₀ * S * Q₀)) * W := by simp only [mul_assoc]
              rw [hWSW]
        _ = J' := by rw [hWS, hQ₀W]
    · rw [IsSelfAdjoint]
      dsimp only [J']
      rw [star_mul, star_mul, (CFC.sqrt_nonneg S).isSelfAdjoint.star_eq, hW_sa.star_eq, mul_assoc]
  let E₀ : A := ∑ i ∈ I, hP.completeIdempotent i
  have hE₀_rec : E₀ = CFC.sqrt S * Q₀ * S ^ (-(1 / 2 : ℝ)) := by
    dsimp only [E₀, Q₀, S]
    have hterm : ∀ i ∈ I, hP.completeIdempotent i =
        CFC.sqrt (∑ j, P j) * Q i * (∑ j, P j) ^ (-(1 / 2 : ℝ)) := fun i _ ↦ hE_rec i
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have hE₀_J' : E₀ * J' = J' := by
    dsimp only [J']
    rw [hE₀_rec]
    calc (CFC.sqrt S * Q₀ * S ^ (-(1 / 2 : ℝ))) * (CFC.sqrt S * W * CFC.sqrt S)
        = CFC.sqrt S * (Q₀ * ((S ^ (-(1 / 2 : ℝ)) * CFC.sqrt S) * W)) * CFC.sqrt S := by
            simp only [mul_assoc]
      _ = CFC.sqrt S * W * CFC.sqrt S := by rw [h2, one_mul, hQ₀W]
  have hJ'_E₀ : J' * E₀ = E₀ := by
    dsimp only [J']
    rw [hE₀_rec]
    calc (CFC.sqrt S * W * CFC.sqrt S) * (CFC.sqrt S * Q₀ * S ^ (-(1 / 2 : ℝ)))
        = CFC.sqrt S * (W * ((CFC.sqrt S * CFC.sqrt S) * Q₀)) * S ^ (-(1 / 2 : ℝ)) := by
            simp only [mul_assoc]
      _ = CFC.sqrt S * ((W * Q₀) * S * Q₀) * S ^ (-(1 / 2 : ℝ)) := by
            rw [CFC.sqrt_mul_sqrt_self S hS_nn, hWQ₀]
            simp only [mul_assoc]
      _ = CFC.sqrt S * Q₀ * S ^ (-(1 / 2 : ℝ)) := by
            have hassoc : (W * Q₀) * S * Q₀ = W * (Q₀ * S * Q₀) := by simp only [mul_assoc]
            rw [hassoc, hWS]
  have hJ_eq : hP.subtupleJoin I = J' := by
    rw [(hP.subtupleJoin_eq_kaplanskyOrthogonalize I).2]
    exact (eq_kaplanskyOrthogonalize_of_mul_eq hJ'_proj hE₀_J' hJ'_E₀).symm
  refine ⟨W, ⟨hQ₀WQ₀, hSW, hWS, hJ_eq⟩, ?_⟩
  rintro W' ⟨hQ₀W'Q₀, hSW', _, _⟩
  have hQ₀W' : Q₀ * W' = W' := by
    calc Q₀ * W' = Q₀ * (Q₀ * W' * Q₀) := by conv_lhs => rw [← hQ₀W'Q₀]
      _ = (Q₀ * Q₀) * W' * Q₀ := by simp only [mul_assoc]
      _ = W' := by rw [hQ₀_proj.isIdempotentElem.eq, hQ₀W'Q₀]
  calc W' = Q₀ * W' := hQ₀W'.symm
    _ = (W * (Q₀ * S * Q₀)) * W' := by rw [hWS]
    _ = W * ((Q₀ * S * Q₀) * W') := by rw [mul_assoc]
    _ = W * Q₀ := by rw [hSW']
    _ = W := hWQ₀

end SubtupleJoinOrder

/-- **Proposition 2.5, Equation (2.3)**:
for $(P_1, \dots, P_n) \in \mathbf{PC}_n(\mathcal{A})$ and any `I : Finset (Fin n)`, the operator
$M = (\sum_{i \in I} P_i)^2 + \sum_{j \in I^c} P_j$ is invertible in $\mathcal{A}$, and
$\bigvee_{i \in I} P_i = (\sum_{i \in I} P_i) M^{-1} (\sum_{i \in I} P_i)$. -/
theorem IsComplete.subtupleJoin_eq_sq_add_compl_inv {A : Type*} [CStarAlgebra A]
    {n : ℕ} {P : Fin n → A} (hP : IsComplete P) (I : Finset (Fin n)) :
    let A₀ : A := ∑ i ∈ I, P i
    let M : A := A₀ ^ 2 + ∑ j ∈ Iᶜ, P j
    IsUnit M ∧
      hP.subtupleJoin I = A₀ * Ring.inverse M * A₀ := by
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  obtain ⟨hQ_res, hP_rec, -⟩ := hP.isOrthogonalResolution_completeOrthogProj
  obtain ⟨h1, h2, _⟩ := sqrt_sum_mul_rpow_neg_half hP
  obtain ⟨W, ⟨hQ₀WQ₀, hSW, hWS, hJ_eq⟩, _⟩ := hP.subtupleJoin_eq_corner_inv I
  let S : A := ∑ j, P j
  let s : A := CFC.sqrt S
  let h : A := S ^ (-(1 / 2 : ℝ))
  let Q : Fin n → A := hP.completeOrthogProj
  let Q₀ : A := ∑ i ∈ I, Q i
  let Q₁ : A := ∑ j ∈ Iᶜ, Q j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (hP.1.isStarProjection j).nonneg
  have hQ₀_add_Q₁ : Q₀ + Q₁ = 1 := by
    dsimp only [Q₀, Q₁]
    rw [Finset.sum_add_sum_compl, hQ_res.2.1]
  have hQ₁_eq : Q₁ = 1 - Q₀ := eq_sub_of_add_eq' hQ₀_add_Q₁
  have hQ₀_proj : IsStarProjection Q₀ := by
    refine ⟨?_, isSelfAdjoint_sum I fun i _ ↦ (hQ_res.1.isStarProjection i).isSelfAdjoint⟩
    rw [IsIdempotentElem]
    dsimp only [Q₀]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (hQ_res.1.isStarProjection i).isIdempotentElem.eq
    · intro j _ hji; exact hQ_res.2.2 i j hji.symm
    · intro hi_not; exact absurd hi hi_not
  have hQ₀_Q₁ : Q₀ * Q₁ = 0 := by rw [hQ₁_eq]; exact hQ₀_proj.mul_one_sub_self
  have hQ₁_Q₀ : Q₁ * Q₀ = 0 := by rw [hQ₁_eq]; exact hQ₀_proj.one_sub_mul_self
  have hQ₁_sq : Q₁ * Q₁ = Q₁ := by rw [hQ₁_eq]; exact hQ₀_proj.one_sub.isIdempotentElem.eq
  have hQ₀W : Q₀ * W = W := by
    calc Q₀ * W = Q₀ * (Q₀ * W * Q₀) := by conv_lhs => rw [← hQ₀WQ₀]
      _ = (Q₀ * Q₀) * W * Q₀ := by simp only [mul_assoc]
      _ = W := by rw [hQ₀_proj.isIdempotentElem.eq, hQ₀WQ₀]
  have hWQ₀ : W * Q₀ = W := by
    calc W * Q₀ = (Q₀ * W * Q₀) * Q₀ := by conv_lhs => rw [← hQ₀WQ₀]
      _ = Q₀ * W * (Q₀ * Q₀) := by simp only [mul_assoc]
      _ = W := by rw [hQ₀_proj.isIdempotentElem.eq, hQ₀WQ₀]
  have hW_Q₁ : W * Q₁ = 0 := by rw [← hWQ₀, mul_assoc, hQ₀_Q₁, mul_zero]
  have hQ₁_W : Q₁ * W = 0 := by rw [← hQ₀W, ← mul_assoc, hQ₁_Q₀, zero_mul]
  let A₀ : A := ∑ i ∈ I, P i
  let A₁ : A := ∑ j ∈ Iᶜ, P j
  have hA₀_rec : A₀ = s * Q₀ * s := by
    dsimp only [A₀, Q₀, s, S]
    have hterm : ∀ i ∈ I, P i = CFC.sqrt (∑ j, P j) * Q i * CFC.sqrt (∑ j, P j) :=
      fun i _ ↦ hP_rec i
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have hA₁_rec : A₁ = s * Q₁ * s := by
    dsimp only [A₁, Q₁, s, S]
    have hterm : ∀ j ∈ Iᶜ, P j = CFC.sqrt (∑ k, P k) * Q j * CFC.sqrt (∑ k, P k) :=
      fun j _ ↦ hP_rec j
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have hA₀_sq : A₀ ^ 2 = s * (Q₀ * S * Q₀) * s := by
    rw [sq, hA₀_rec]
    calc (s * Q₀ * s) * (s * Q₀ * s)
        = s * (Q₀ * (s * s) * Q₀) * s := by simp only [mul_assoc]
      _ = s * (Q₀ * S * Q₀) * s := by dsimp only [s]; rw [CFC.sqrt_mul_sqrt_self S hS_nn]
  let M : A := A₀ ^ 2 + A₁
  have hM_eq : M = s * (Q₀ * S * Q₀ + Q₁) * s := by
    dsimp only [M]
    rw [hA₀_sq, hA₁_rec, mul_add, add_mul]
  let N : A := h * (W + Q₁) * h
  have hQ₀S_Q₁ : (Q₀ * S * Q₀) * Q₁ = 0 := by rw [mul_assoc, hQ₀_Q₁, mul_zero]
  have hQ₁_Q₀S : Q₁ * (Q₀ * S * Q₀) = 0 := by
    rw [← mul_assoc Q₁ (Q₀ * S), ← mul_assoc Q₁ Q₀, hQ₁_Q₀, zero_mul, zero_mul]
  have hMN : M * N = 1 := by
    rw [hM_eq]
    dsimp only [N]
    have hmid : (Q₀ * S * Q₀ + Q₁) * (W + Q₁) = 1 := by
      calc (Q₀ * S * Q₀ + Q₁) * (W + Q₁)
          = (Q₀ * S * Q₀) * W + (Q₀ * S * Q₀) * Q₁ + Q₁ * W + Q₁ * Q₁ := by noncomm_ring
        _ = Q₀ + Q₁ := by rw [hSW, hQ₀S_Q₁, hQ₁_W, hQ₁_sq]; abel
        _ = 1 := hQ₀_add_Q₁
    calc (s * (Q₀ * S * Q₀ + Q₁) * s) * (h * (W + Q₁) * h)
        = s * ((Q₀ * S * Q₀ + Q₁) * ((s * h) * (W + Q₁))) * h := by simp only [mul_assoc]
      _ = s * 1 * h := by rw [h1, one_mul, hmid]
      _ = 1 := by rw [mul_one, h1]
  have hNM : N * M = 1 := by
    rw [hM_eq]
    dsimp only [N]
    have hmid : (W + Q₁) * (Q₀ * S * Q₀ + Q₁) = 1 := by
      calc (W + Q₁) * (Q₀ * S * Q₀ + Q₁)
          = W * (Q₀ * S * Q₀) + W * Q₁ + Q₁ * (Q₀ * S * Q₀) + Q₁ * Q₁ := by noncomm_ring
        _ = Q₀ + Q₁ := by rw [hWS, hW_Q₁, hQ₁_Q₀S, hQ₁_sq]; abel
        _ = 1 := hQ₀_add_Q₁
    calc (h * (W + Q₁) * h) * (s * (Q₀ * S * Q₀ + Q₁) * s)
        = h * ((W + Q₁) * ((h * s) * (Q₀ * S * Q₀ + Q₁))) * s := by simp only [mul_assoc]
      _ = h * 1 * s := by rw [h2, one_mul, hmid]
      _ = 1 := by rw [mul_one, h2]
  let uM : Aˣ := ⟨M, N, hMN, hNM⟩
  have hrinv : Ring.inverse M = N := Ring.inverse_unit uM
  refine ⟨uM.isUnit, ?_⟩
  rw [hrinv, hJ_eq]
  change s * W * s = A₀ * N * A₀
  rw [hA₀_rec]
  dsimp only [N]
  have hs_h_insert : (s * h) * (W + Q₁) * (h * s) = W + Q₁ := by
    rw [h1, h2, one_mul, mul_one]
  calc s * W * s
      = s * (Q₀ * (W + Q₁) * Q₀) * s := by
          rw [mul_add, add_mul, hQ₀_Q₁, zero_mul, add_zero, hQ₀WQ₀]
    _ = s * (Q₀ * ((s * h) * (W + Q₁) * (h * s)) * Q₀) * s := by rw [hs_h_insert]
    _ = (s * Q₀ * s) * (h * (W + Q₁) * h) * (s * Q₀ * s) := by simp only [mul_assoc]

end SubtupleJoin

end Papers.arxiv_1210_4670

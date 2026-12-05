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

public import Papers.arxiv_1210_4670.Defs

import Mathlib.Analysis.CStarAlgebra.Hom
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

/-!
# Section 1 (Part I): Positive-Element Pencils, Schur Complements, and Spectral-Ray Invertibility

This module formalizes the positive-element pencil lemmas and Schur-complement spectral-ray
invertibility from Section 1 of Shanwen Hu and Yifeng Xue, *Completeness of $n$--tuple of
projections in $C^*$--algebras* (`arXiv:1210.4670v1`, `main.tex`),
together with order-unit and corner-inverse utilities reused across Sections 1–4:

* **Lemma 1.3** (`\label{1L1}`,
  `Papers.arxiv_1210_4670.exists_nontrivialProjection_conj_sqrt_of_forall_real_isUnit`):
  for nonzero positive elements $B, C \in \mathcal{A}_+ \setminus \{0\}$ such that $\lambda B + C$
  is invertible for all $\lambda \in \mathbb{R} \setminus \{0\}$, $B + C$ is invertible and there
  exists a nontrivial projection $P \in \mathcal{A}$ with $B = (B + C)^{1/2} P (B + C)^{1/2}$ and
  $C = (B + C)^{1/2} (1 - P) (B + C)^{1/2}$.
* **Lemma 1.4** (`\label{1L2}`,
  `Papers.arxiv_1210_4670.positive_pair_invertible_pencil_tfae`):
  four-way equivalence for $B, C \in \mathcal{A}_+ \setminus \{0\}$ between invertibility of
  $\lambda B + C$ ($\lambda \in \mathbb{R} \setminus \{0\}$), $B (B + C)^{-1} B = B$,
  $B (B + C)^{-1} C = 0$, and $B' (B + C)^{-1} C' = 0$ whenever $0 \le B' \le B$ and
  $0 \le C' \le C$.
* **Remark 1.5(2)** (`\label{rem1a}`,
  `Papers.arxiv_1210_4670.isUnit_sum_other_sub_smul_of_hasInvertibleSum`):
  for $(P_1, \dots, P_n) \in \mathbf{PI}_n(\mathcal{A})$ (so $\sum_{i=1}^n P_i$ is invertible),
  $\sum_{j \neq i} P_j - \lambda P_i$ is invertible for every $i$ and every real $\lambda > n - 1$.

## Main declarations

- `Papers.arxiv_1210_4670.exists_nontrivialProjection_conj_sqrt_of_forall_real_isUnit`
- `Papers.arxiv_1210_4670.positive_pair_invertible_pencil_tfae`
- `Papers.arxiv_1210_4670.isUnit_sum_other_sub_smul_of_hasInvertibleSum`
- `Papers.arxiv_1210_4670.isUnit_of_algebraMap_le`,
  `Papers.arxiv_1210_4670.exists_pos_algebraMap_le_of_nonneg_isUnit`,
  `Papers.arxiv_1210_4670.isUnit_of_ge_smul_pos_unit`,
  `Papers.arxiv_1210_4670.exists_corner_inv_of_add_compl_isUnit`

## Source correspondence

- `main.tex`:
  - Lemma 1.3 (`\label{1L1}`, lines 148–166):
    `Papers.arxiv_1210_4670.exists_nontrivialProjection_conj_sqrt_of_forall_real_isUnit`.
  - Lemma 1.4 (`\label{1L2}`, lines 168–214):
    `Papers.arxiv_1210_4670.positive_pair_invertible_pencil_tfae`.
  - Remark 1.5(2) (`\label{rem1a}`, lines 302–315):
    `Papers.arxiv_1210_4670.isUnit_sum_other_sub_smul_of_hasInvertibleSum`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder

namespace Papers.arxiv_1210_4670

open CStarAlgebra

/-! ### Helper Lemmas on Positive Elements, Units, and Block Elimination -/

section Helpers

private lemma isStrictlyPositive_of_algebraMap_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} {δ : ℝ} (hδ : 0 < δ) (hle : algebraMap ℝ A δ ≤ x) :
    IsStrictlyPositive x := by
  have hunit : IsUnit (algebraMap ℝ A δ) := (isUnit_iff_ne_zero.mpr hδ.ne').map (algebraMap ℝ A)
  have hnn : 0 ≤ algebraMap ℝ A δ := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_nonneg hδ.le zero_le_one
  exact (IsStrictlyPositive.iff_of_unital.mpr ⟨hnn, hunit⟩).of_le hle

/-- An element bounded below by a positive real scalar multiple of `1` in a unital $C^*$-algebra is
invertible. -/
theorem isUnit_of_algebraMap_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x : A} {δ : ℝ} (hδ : 0 < δ) (hle : algebraMap ℝ A δ ≤ x) :
    IsUnit x :=
  (isStrictlyPositive_of_algebraMap_le hδ hle).isUnit

/-- Every invertible positive element in a unital $C^*$-algebra is bounded below by a strictly
positive real scalar multiple of `1`. -/
theorem exists_pos_algebraMap_le_of_nonneg_isUnit {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {d : A} (hd_nn : 0 ≤ d) (hd_unit : IsUnit d) :
    ∃ c : ℝ, 0 < c ∧ algebraMap ℝ A c ≤ d := by
  have hsp : IsStrictlyPositive d := IsStrictlyPositive.iff_of_unital.mpr ⟨hd_nn, hd_unit⟩
  by_cases hnt : Nontrivial A
  · exact (CFC.exists_pos_algebraMap_le_iff d).mpr fun x hx ↦ hsp.spectrum_pos hx
  · refine ⟨1, zero_lt_one, ?_⟩
    have : Subsingleton A := not_nontrivial_iff_subsingleton.mp hnt
    exact le_of_eq (Subsingleton.elim _ _)

/-- An element bounded below by a positive scalar multiple of an invertible positive element is
invertible. -/
theorem isUnit_of_ge_smul_pos_unit {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {x d : A} (hd_nn : 0 ≤ d) (hd_unit : IsUnit d)
    {k : ℝ} (hk : 0 < k) (hle : k • d ≤ x) : IsUnit x := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_algebraMap_le_of_nonneg_isUnit hd_nn hd_unit
  have h1 : algebraMap ℝ A (k * c) ≤ x := by
    have hsmul : k • algebraMap ℝ A c ≤ k • d := smul_le_smul_of_nonneg_left hc_le hk.le
    have halg : algebraMap ℝ A (k * c) = k • algebraMap ℝ A c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
    exact (halg ▸ hsmul).trans hle
  exact isUnit_of_algebraMap_le (mul_pos hk hc_pos) h1

/-- Reciprocal identity `CFC.sqrt d * d ^ (-1/2) = 1` for invertible positive elements. -/
theorem sqrt_mul_rpow_neg_half {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d : A} (hd_nn : 0 ≤ d) (hd_unit : IsUnit d) :
    CFC.sqrt d * d ^ (-(1 / 2 : ℝ)) = 1 ∧ d ^ (-(1 / 2 : ℝ)) * CFC.sqrt d = 1 := by
  constructor
  · calc CFC.sqrt d * d ^ (-(1 / 2 : ℝ))
        = d ^ (1 / 2 : ℝ) * d ^ (-(1 / 2 : ℝ)) := by rw [CFC.sqrt_eq_rpow]
      _ = d ^ ((1 / 2 : ℝ) + -(1 / 2 : ℝ)) := (CFC.rpow_add hd_unit).symm
      _ = d ^ (0 : ℝ) := by norm_num
      _ = 1 := CFC.rpow_zero d hd_nn
  · calc d ^ (-(1 / 2 : ℝ)) * CFC.sqrt d
        = d ^ (-(1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := by rw [CFC.sqrt_eq_rpow]
      _ = d ^ (-(1 / 2 : ℝ) + (1 / 2 : ℝ)) := (CFC.rpow_add hd_unit).symm
      _ = d ^ (0 : ℝ) := by norm_num
      _ = 1 := CFC.rpow_zero d hd_nn

private lemma rpow_neg_half_mul_self_eq_inv {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (u : Aˣ) (hu_nn : 0 ≤ (u : A)) :
    (u : A) ^ (-(1 / 2 : ℝ)) * (u : A) ^ (-(1 / 2 : ℝ)) = (↑u⁻¹ : A) := by
  calc (u : A) ^ (-(1 / 2 : ℝ)) * (u : A) ^ (-(1 / 2 : ℝ))
      = (u : A) ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) := (CFC.rpow_add u.isUnit).symm
    _ = (u : A) ^ (-1 : ℝ) := by norm_num
    _ = (↑u⁻¹ : A) := CFC.rpow_neg_one_eq_inv u hu_nn

/-- Injectivity of a unital $*$-homomorphism between $C^*$-algebras reflects invertibility
(spectral permanence). -/
theorem isUnit_map_starAlgHom_iff {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ψ : A →⋆ₐ[ℂ] B) (hψ : Function.Injective ψ) {x : A} :
    IsUnit (ψ x) ↔ IsUnit x := by
  refine ⟨fun hux ↦ ?_, fun hux ↦ hux.map ψ⟩
  have h1 : IsUnit (ψ (star x * x)) := by rw [map_mul, map_star]; exact hux.star.mul hux
  have hsa1 : IsSelfAdjoint (star x * x) := .star_mul_self x
  have h0_1 : (0 : ℝ) ∉ spectrum ℝ (star x * x) := by
    rw [← hsa1.map_spectrum_real ψ hψ]
    exact fun h0 ↦ spectrum.zero_notMem ℝ h1 h0
  have hu1 : IsUnit (star x * x) := spectrum.isUnit_of_zero_notMem ℝ h0_1
  have h2 : IsUnit (ψ (x * star x)) := by rw [map_mul, map_star]; exact hux.mul hux.star
  have hsa2 : IsSelfAdjoint (x * star x) := .mul_star_self x
  have h0_2 : (0 : ℝ) ∉ spectrum ℝ (x * star x) := by
    rw [← hsa2.map_spectrum_real ψ hψ]
    exact fun h0 ↦ spectrum.zero_notMem ℝ h2 h0
  have hu2 : IsUnit (x * star x) := spectrum.isUnit_of_zero_notMem ℝ h0_2
  obtain ⟨u₁, hu₁⟩ := hu1
  obtain ⟨u₂, hu₂⟩ := hu2
  have hleft : ((↑u₁⁻¹ : A) * star x) * x = 1 := by rw [mul_assoc, ← hu₁, u₁.inv_mul]
  have hright : x * (star x * (↑u₂⁻¹ : A)) = 1 := by rw [← mul_assoc, ← hu₂, u₂.mul_inv]
  have heq : (↑u₁⁻¹ : A) * star x = star x * (↑u₂⁻¹ : A) := calc
    (↑u₁⁻¹ : A) * star x
        = ((↑u₁⁻¹ : A) * star x) * (x * (star x * (↑u₂⁻¹ : A))) := by rw [hright, mul_one]
      _ = (((↑u₁⁻¹ : A) * star x) * x) * (star x * (↑u₂⁻¹ : A)) := by simp only [mul_assoc]
      _ = star x * (↑u₂⁻¹ : A) := by rw [hleft, one_mul]
  exact isUnit_iff_exists.mpr ⟨(↑u₁⁻¹ : A) * star x, heq ▸ hright, hleft⟩

/-- A finite sum of self-adjoint elements is self-adjoint. -/
theorem isSelfAdjoint_sum {R ι : Type*} [AddCommMonoid R] [StarAddMonoid R]
    (s : Finset ι) {f : ι → R} (hf : ∀ i ∈ s, IsSelfAdjoint (f i)) :
    IsSelfAdjoint (∑ i ∈ s, f i) := by
  rw [IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).star_eq

/-- Operator Cauchy–Schwarz inequality `(x + y)^2 ≤ 2 • (x^2 + y^2)` for self-adjoint elements. -/
theorem two_mul_add_sq_ge {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {x y : A} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y) :
    (x + y) * (x + y) ≤ (2 : ℝ) • (x * x + y * y) := by
  have hdiff : (2 : ℝ) • (x * x + y * y) - (x + y) * (x + y) =
      star (x - y) * (x - y) := by
    rw [star_sub, hx.star_eq, hy.star_eq, two_smul]
    noncomm_ring
  rw [← sub_nonneg, hdiff]
  exact star_mul_self_nonneg (x - y)

/-- Square bound `(∑_{i ∈ s} P_i)^2 ≤ |s| • ∑_{i ∈ s} P_i` for $*$-projections. -/
theorem sum_proj_sq_le {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {ι : Type*} (s : Finset ι) {P : ι → A} (hP : ∀ i ∈ s, IsStarProjection (P i)) :
    (∑ i ∈ s, P i) * (∑ i ∈ s, P i) ≤ (s.card : ℝ) • ∑ i ∈ s, P i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hPa : IsStarProjection (P a) := hP a (Finset.mem_insert_self a s)
    have hPs : ∀ i ∈ s, IsStarProjection (P i) :=
      fun i hi ↦ hP i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hdiff : ((s.card : ℝ) + 1) • (P a + ∑ i ∈ s, P i) -
        (P a + ∑ i ∈ s, P i) * (P a + ∑ i ∈ s, P i) =
        ((s.card : ℝ) • ∑ i ∈ s, P i - (∑ i ∈ s, P i) * (∑ i ∈ s, P i)) +
        ∑ i ∈ s, star (P a - P i) * (P a - P i) := by
      have hPa_sq : P a * P a = P a := hPa.isIdempotentElem.eq
      have hsum_ident : ∑ i ∈ s, star (P a - P i) * (P a - P i) =
          (s.card : ℝ) • P a + ∑ i ∈ s, P i - P a * ∑ i ∈ s, P i - (∑ i ∈ s, P i) * P a := by
        have hterm : ∀ i ∈ s, star (P a - P i) * (P a - P i) =
            P a + P i - P a * P i - P i * P a := fun i hi ↦ by
          rw [star_sub, hPa.isSelfAdjoint.star_eq, (hPs i hi).isSelfAdjoint.star_eq]
          have hPi_sq : P i * P i = P i := (hPs i hi).isIdempotentElem.eq
          noncomm_ring [hPa_sq, hPi_sq]
        rw [Finset.sum_congr rfl hterm]
        simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Nat.cast_smul_eq_nsmul ℝ]
      rw [hsum_ident, add_smul, one_smul, smul_add, add_mul, mul_add, mul_add, hPa_sq]
      abel
    rw [← sub_nonneg, hdiff]
    exact add_nonneg (sub_nonneg.mpr (ih hPs))
      (Finset.sum_nonneg fun i _ ↦ star_mul_self_nonneg _)

private lemma mul_eq_zero_of_star_conjugate_le_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {c y : A} (hc : 0 ≤ c) (hle : star y * c * y ≤ 0) :
    c * y = 0 := by
  have hsq : star (CFC.sqrt c * y) * (CFC.sqrt c * y) = 0 := by
    have hid : star (CFC.sqrt c * y) * (CFC.sqrt c * y) = star y * c * y := by
      rw [star_mul, (CFC.sqrt_nonneg c).isSelfAdjoint.star_eq]
      calc (star y * CFC.sqrt c) * (CFC.sqrt c * y)
          = star y * (CFC.sqrt c * CFC.sqrt c) * y := by simp only [mul_assoc]
        _ = star y * c * y := by rw [CFC.sqrt_mul_sqrt_self c hc]
    exact le_antisymm (hid ▸ hle) (star_mul_self_nonneg _)
  have hhalf : CFC.sqrt c * y = 0 := by
    have hn : ‖CFC.sqrt c * y‖ ^ 2 = 0 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hsq, norm_zero]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  calc c * y = CFC.sqrt c * (CFC.sqrt c * y) := by
        rw [← mul_assoc, CFC.sqrt_mul_sqrt_self c hc]
    _ = 0 := by rw [hhalf, mul_zero]

private lemma idempotent_left_right_of_sandwich {A : Type*} [Ring A] {p x : A}
    (hp : IsIdempotentElem p) (hx : p * x * p = x) : p * x = x ∧ x * p = x :=
  ⟨calc p * x = p * (p * x * p) := by conv_lhs => rw [← hx]
      _ = (p * p) * x * p := by simp only [mul_assoc]
      _ = x := by rw [hp.eq, hx],
   calc x * p = (p * x * p) * p := by conv_lhs => rw [← hx]
      _ = p * x * (p * p) := by simp only [mul_assoc]
      _ = x := by rw [hp.eq, hx]⟩

/-- Corner inverse extraction: if `p` is an idempotent, `p * q = 0 = q * p`, `p * X * p = X`, and
`X + q` is invertible in `A`, then `X` admits an inverse `Y ∈ p A p` (`p * Y * p = Y`,
`X * Y = p`, `Y * X = p`). -/
theorem exists_corner_inv_of_add_compl_isUnit {A : Type*} [Ring A] {p q X : A}
    (hp : IsIdempotentElem p) (hpq : p * q = 0) (hqp : q * p = 0)
    (hpXp : p * X * p = X) (hu : IsUnit (X + q)) :
    ∃ Y : A, p * Y * p = Y ∧ X * Y = p ∧ Y * X = p := by
  obtain ⟨u, hu_eq⟩ := hu
  obtain ⟨hpX, hXp⟩ := idempotent_left_right_of_sandwich hp hpXp
  have hp_comm_u : p * (u : A) = (u : A) * p := by rw [hu_eq, mul_add, add_mul, hpX, hXp, hpq, hqp]
  have hp_comm_inv : p * (↑u⁻¹ : A) = (↑u⁻¹ : A) * p := (Commute.units_inv_right hp_comm_u).eq
  refine ⟨p * (↑u⁻¹ : A) * p, ?_, ?_, ?_⟩
  · calc p * (p * (↑u⁻¹ : A) * p) * p = (p * p) * (↑u⁻¹ : A) * (p * p) := by simp only [mul_assoc]
      _ = p * (↑u⁻¹ : A) * p := by rw [hp.eq]
  · calc X * (p * (↑u⁻¹ : A) * p)
        = (X + q) * ((p * (↑u⁻¹ : A)) * p) := by
            rw [add_mul, ← mul_assoc q, ← mul_assoc q, hqp, zero_mul, zero_mul, add_zero]
      _ = ((u : A) * (↑u⁻¹ : A)) * (p * p) := by rw [← hu_eq, hp_comm_inv]; simp only [mul_assoc]
      _ = p := by rw [u.mul_inv, one_mul, hp.eq]
  · calc (p * (↑u⁻¹ : A) * p) * X
        = (p * (↑u⁻¹ : A) * p) * (X + q) := by
            rw [mul_add, mul_assoc (p * (↑u⁻¹ : A)) p q, hpq, mul_zero, add_zero]
      _ = (p * p) * ((↑u⁻¹ : A) * (u : A)) := by
            rw [← hu_eq]
            calc (p * (↑u⁻¹ : A) * p) * (u : A)
                = p * ((↑u⁻¹ : A) * p) * (u : A) := by rw [mul_assoc p (↑u⁻¹ : A) p]
              _ = p * (p * (↑u⁻¹ : A)) * (u : A) := by rw [← hp_comm_inv]
              _ = (p * p) * ((↑u⁻¹ : A) * (u : A)) := by simp only [mul_assoc]
      _ = p := by rw [u.inv_mul, mul_one, hp.eq]

end Helpers

/-! ### Section 1.1: Lemma 1.3 and Lemma 1.4 -/

section PositivePencils

/-- **Lemma 1.3**: if $B, C \in \mathcal{A}_+ \setminus \{0\}$ and $\lambda B + C$
is invertible in $\mathcal{A}$ for every $\lambda \in \mathbb{R} \setminus \{0\}$, then $B + C$ is
invertible and there exists a nontrivial projection $P \in \mathcal{A}$ such that
$B = (B + C)^{1/2} P (B + C)^{1/2}$ and $C = (B + C)^{1/2} (1 - P) (B + C)^{1/2}$. -/
theorem exists_nontrivialProjection_conj_sqrt_of_forall_real_isUnit {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {B C : A}
    (hB_nn : 0 ≤ B) (hB_ne : B ≠ 0) (hC_nn : 0 ≤ C) (hC_ne : C ≠ 0)
    (hunit : ∀ r : ℝ, r ≠ 0 → IsUnit (r • B + C)) :
    IsUnit (B + C) ∧ ∃ P : A, IsNontrivialProjection P ∧
      B = CFC.sqrt (B + C) * P * CFC.sqrt (B + C) ∧
      C = CFC.sqrt (B + C) * (1 - P) * CFC.sqrt (B + C) := by
  let D : A := B + C
  have hD_nn : 0 ≤ D := add_nonneg hB_nn hC_nn
  have hD_unit : IsUnit D := by simpa [D, one_smul] using hunit 1 one_ne_zero
  let h : A := D ^ (-(1 / 2 : ℝ))
  have hh_nn : 0 ≤ h := CFC.rpow_nonneg
  have hh_sa : IsSelfAdjoint h := hh_nn.isSelfAdjoint
  obtain ⟨hsqrt_h, hh_sqrt⟩ := sqrt_mul_rpow_neg_half hD_nn hD_unit
  have hh_unit : IsUnit h := isUnit_iff_exists.mpr ⟨CFC.sqrt D, hh_sqrt, hsqrt_h⟩
  let B₁ : A := h * B * h
  let C₁ : A := h * C * h
  have hC₁_nn : 0 ≤ C₁ := hh_sa.conjugate_nonneg hC_nn
  have hsum₁ : B₁ + C₁ = 1 := by
    calc B₁ + C₁ = h * D * h := by dsimp only [B₁, C₁, D]; noncomm_ring
      _ = (h * CFC.sqrt D) * (CFC.sqrt D * h) := by
          rw [mul_assoc h (CFC.sqrt D), ← mul_assoc (CFC.sqrt D) (CFC.sqrt D),
            CFC.sqrt_mul_sqrt_self D hD_nn, mul_assoc]
      _ = 1 := by rw [hh_sqrt, hsqrt_h, mul_one]
  have hC₁_spec : ∀ x ∈ spectrum ℝ C₁, x = 0 ∨ x = 1 := by
    intro x hx
    by_contra! hne
    rcases hne with ⟨hx0, hx1⟩
    let r : ℝ := x / (x - 1)
    have hr_ne0 : r ≠ 0 := div_ne_zero hx0 (sub_ne_zero.mpr hx1)
    have hr1_ne : r - 1 ≠ 0 := by
      have h1 : r - 1 = 1 / (x - 1) := by
        dsimp only [r]
        have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
        field_simp [hx1']
        ring
      rw [h1]
      exact div_ne_zero one_ne_zero (sub_ne_zero.mpr hx1)
    have hconj_unit : IsUnit (r • B₁ + C₁) := by
      have heq : r • B₁ + C₁ = h * (r • B + C) * h := by
        dsimp only [B₁, C₁]
        rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      rw [heq]
      exact (hh_unit.mul (hunit r hr_ne0)).mul hh_unit
    have hrew : r • B₁ + C₁ = algebraMap ℝ A (r - 1) * (algebraMap ℝ A x - C₁) := by
      have hB₁_eq : B₁ = 1 - C₁ := eq_sub_of_add_eq hsum₁
      have hrx : (r - 1) * x = r := by
        dsimp only [r]
        have hx1' : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
        field_simp [hx1']
        ring
      calc r • B₁ + C₁
          = r • (1 - C₁) + C₁ := by rw [hB₁_eq]
        _ = ((r - 1) * x) • (1 : A) - (r - 1) • C₁ := by rw [hrx]; module
        _ = (r - 1) • (x • (1 : A) - C₁) := by rw [smul_sub, smul_smul]
        _ = algebraMap ℝ A (r - 1) * (algebraMap ℝ A x - C₁) := by
              rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
                smul_mul_assoc, one_mul]
    rw [hrew] at hconj_unit
    have hunit_diff : IsUnit (algebraMap ℝ A x - C₁) := by
      have hinv_u : IsUnit (algebraMap ℝ A ((r - 1)⁻¹)) :=
        (isUnit_iff_ne_zero.mpr (inv_ne_zero hr1_ne)).map (algebraMap ℝ A)
      have hprod := hinv_u.mul hconj_unit
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr1_ne, map_one, one_mul] at hprod
    exact hx hunit_diff
  have hC₁_proj : IsStarProjection C₁ := by
    have hC₁_sa : IsSelfAdjoint C₁ := hC₁_nn.isSelfAdjoint
    refine ⟨?_, hC₁_sa⟩
    rw [IsIdempotentElem, ← sub_eq_zero]
    have hcfc : C₁ * C₁ - C₁ = cfc (fun t : ℝ ↦ t ^ 2 - t) C₁ := by
      rw [cfc_sub (fun t : ℝ ↦ t ^ 2) (fun t : ℝ ↦ t) C₁
          (continuous_id.pow 2).continuousOn continuousOn_id,
        cfc_pow_id (R := ℝ) C₁ 2 hC₁_sa, cfc_id' ℝ C₁ hC₁_sa, sq]
    rw [hcfc, ← cfc_const_zero ℝ C₁]
    refine cfc_congr fun t ht ↦ ?_
    rcases hC₁_spec t ht with rfl | rfl <;> norm_num
  let P : A := B₁
  have hP_eq : P = 1 - C₁ := eq_sub_of_add_eq hsum₁
  have hP_proj : IsStarProjection P := hP_eq ▸ hC₁_proj.one_sub
  have hB_rec : B = CFC.sqrt D * P * CFC.sqrt D := by
    dsimp only [P, B₁]
    calc B = 1 * B * 1 := by simp
      _ = (CFC.sqrt D * h) * B * (h * CFC.sqrt D) := by rw [hsqrt_h, hh_sqrt]
      _ = CFC.sqrt D * (h * B * h) * CFC.sqrt D := by simp only [mul_assoc]
  have hC_rec : C = CFC.sqrt D * (1 - P) * CFC.sqrt D := by
    have h1P : 1 - P = C₁ := by rw [hP_eq, sub_sub_cancel]
    rw [h1P]
    dsimp only [C₁]
    calc C = 1 * C * 1 := by simp
      _ = (CFC.sqrt D * h) * C * (h * CFC.sqrt D) := by rw [hsqrt_h, hh_sqrt]
      _ = CFC.sqrt D * (h * C * h) * CFC.sqrt D := by simp only [mul_assoc]
  have hP_ne0 : P ≠ 0 := fun h0 ↦ hB_ne (by rw [hB_rec, h0, mul_zero, zero_mul])
  have hP_ne1 : P ≠ 1 := fun h1 ↦ hC_ne (by rw [hC_rec, h1, sub_self, mul_zero, zero_mul])
  exact ⟨hD_unit, P, ⟨hP_proj, hP_ne0, hP_ne1⟩, hB_rec, hC_rec⟩

/-- **Lemma 1.4**: for nonzero positive elements $B, C \in \mathcal{A}_+ \setminus
\{0\}$ in a unital complex $C^*$-algebra $\mathcal{A}$, the following four conditions are
equivalent:
1. $\lambda B + C$ is invertible in $\mathcal{A}$ for all $\lambda \in \mathbb{R} \setminus \{0\}$.
2. $B + C$ is invertible in $\mathcal{A}$ and $B (B + C)^{-1} B = B$.
3. $B + C$ is invertible in $\mathcal{A}$ and $B (B + C)^{-1} C = 0$.
4. $B + C$ is invertible in $\mathcal{A}$ and $B' (B + C)^{-1} C' = 0$ for all $B', C' \in
   \mathcal{A}_+$ with $B' \le B$ and $C' \le C$. -/
theorem positive_pair_invertible_pencil_tfae {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {B C : A}
    (hB_nn : 0 ≤ B) (hB_ne : B ≠ 0) (hC_nn : 0 ≤ C) (hC_ne : C ≠ 0) :
    List.TFAE [
      ∀ r : ℝ, r ≠ 0 → IsUnit (r • B + C),
      ∃ u : Aˣ, (u : A) = B + C ∧ B * (↑u⁻¹ : A) * B = B,
      ∃ u : Aˣ, (u : A) = B + C ∧ B * (↑u⁻¹ : A) * C = 0,
      ∃ u : Aˣ, (u : A) = B + C ∧
        ∀ B' C' : A, 0 ≤ B' → B' ≤ B → 0 ≤ C' → C' ≤ C → B' * (↑u⁻¹ : A) * C' = 0] := by
  tfae_have 1 → 2 := fun h1 ↦ by
    obtain ⟨hD_unit, P, hP, hB_eq, _⟩ :=
      exists_nontrivialProjection_conj_sqrt_of_forall_real_isUnit hB_nn hB_ne hC_nn hC_ne h1
    let u : Aˣ := hD_unit.unit
    have hu_eq : (u : A) = B + C := IsUnit.unit_spec hD_unit
    have hu_nn : 0 ≤ (u : A) := hu_eq ▸ add_nonneg hB_nn hC_nn
    obtain ⟨hsqrt_h, hh_sqrt⟩ := sqrt_mul_rpow_neg_half hu_nn u.isUnit
    have hinv_eq : (↑u⁻¹ : A) = (u : A) ^ (-(1 / 2 : ℝ)) * (u : A) ^ (-(1 / 2 : ℝ)) :=
      (rpow_neg_half_mul_self_eq_inv u hu_nn).symm
    refine ⟨u, hu_eq, ?_⟩
    have hB_u : B = CFC.sqrt (u : A) * P * CFC.sqrt (u : A) := by rwa [hu_eq]
    calc B * (↑u⁻¹ : A) * B
        = (CFC.sqrt (u : A) * P * (CFC.sqrt (u : A) * (u : A) ^ (-(1 / 2 : ℝ)))) *
          (((u : A) ^ (-(1 / 2 : ℝ)) * CFC.sqrt (u : A)) * P * CFC.sqrt (u : A)) := by
            conv_lhs => rw [hB_u, hinv_eq]
            simp only [mul_assoc]
      _ = CFC.sqrt (u : A) * (P * P) * CFC.sqrt (u : A) := by
            rw [hsqrt_h, hh_sqrt]
            simp only [mul_one, one_mul, mul_assoc]
      _ = B := by rw [hP.1.isIdempotentElem.eq, ← hB_u]
  tfae_have 2 → 3 := by
    rintro ⟨u, hu_eq, hBB⟩
    refine ⟨u, hu_eq, ?_⟩
    have hsum : B * (↑u⁻¹ : A) * B + B * (↑u⁻¹ : A) * C = B := calc
      B * (↑u⁻¹ : A) * B + B * (↑u⁻¹ : A) * C
          = B * ((↑u⁻¹ : A) * (B + C)) := by noncomm_ring
      _ = B * ((↑u⁻¹ : A) * (u : A)) := by rw [hu_eq]
      _ = B := by rw [u.inv_mul, mul_one]
    rw [hBB] at hsum
    exact add_left_cancel (hsum.trans (add_zero B).symm)
  tfae_have 3 → 4 := by
    rintro ⟨u, hu_eq, hBC⟩
    refine ⟨u, hu_eq, fun B' C' hB'_nn hB'_le hC'_nn hC'_le ↦ ?_⟩
    have hu_nn : 0 ≤ (u : A) := hu_eq ▸ add_nonneg hB_nn hC_nn
    have hu_inv_sa : IsSelfAdjoint (↑u⁻¹ : A) :=
      (CFC.inv_nonneg_of_nonneg u hu_nn).isSelfAdjoint
    have hstep1 : B * (↑u⁻¹ : A) * C' = 0 := by
      have hconj := star_left_conjugate_le_conjugate hC'_le ((↑u⁻¹ : A) * B)
      have hstar_eq : star ((↑u⁻¹ : A) * B) = B * (↑u⁻¹ : A) := by
        rw [star_mul, hB_nn.isSelfAdjoint.star_eq, hu_inv_sa.star_eq]
      have hrhs0 : star ((↑u⁻¹ : A) * B) * C * ((↑u⁻¹ : A) * B) = 0 := by
        rw [hstar_eq, hBC, zero_mul]
      have hzero := mul_eq_zero_of_star_conjugate_le_zero hC'_nn (hrhs0 ▸ hconj)
      have hs := congrArg star hzero
      rwa [star_mul, hstar_eq, hC'_nn.isSelfAdjoint.star_eq, star_zero] at hs
    have hC'B : C' * (↑u⁻¹ : A) * B = 0 := by
      have hs := congrArg star hstep1
      rw [star_mul, star_mul, hC'_nn.isSelfAdjoint.star_eq, hu_inv_sa.star_eq,
        hB_nn.isSelfAdjoint.star_eq, star_zero, ← mul_assoc] at hs
      exact hs
    have hconj2 := star_left_conjugate_le_conjugate hB'_le ((↑u⁻¹ : A) * C')
    have hrhs2 : star ((↑u⁻¹ : A) * C') * B * ((↑u⁻¹ : A) * C') = 0 := by
      rw [star_mul, hC'_nn.isSelfAdjoint.star_eq, hu_inv_sa.star_eq, hC'B, zero_mul]
    rw [mul_assoc]
    exact mul_eq_zero_of_star_conjugate_le_zero hB'_nn (hrhs2 ▸ hconj2)
  tfae_have 4 → 3 := by
    rintro ⟨u, hu_eq, h4⟩
    exact ⟨u, hu_eq, h4 B C hB_nn le_rfl hC_nn le_rfl⟩
  tfae_have 3 → 2 := by
    rintro ⟨u, hu_eq, hBC⟩
    refine ⟨u, hu_eq, ?_⟩
    calc B * (↑u⁻¹ : A) * B
        = B * ((↑u⁻¹ : A) * (B + C)) - B * (↑u⁻¹ : A) * C := by noncomm_ring
      _ = B * ((↑u⁻¹ : A) * (u : A)) - 0 := by rw [hu_eq, hBC]
      _ = B := by rw [u.inv_mul, mul_one, sub_zero]
  tfae_have 2 → 1 := by
    rintro ⟨u, hu_eq, hBB⟩ r hr
    have hu_nn : 0 ≤ (u : A) := hu_eq ▸ add_nonneg hB_nn hC_nn
    obtain ⟨hsqrt_h, hh_sqrt⟩ := sqrt_mul_rpow_neg_half hu_nn u.isUnit
    let h : A := (u : A) ^ (-(1 / 2 : ℝ))
    have hh_sa : IsSelfAdjoint h :=
      (CFC.rpow_nonneg (a := (u : A)) (y := -(1 / 2 : ℝ))).isSelfAdjoint
    have hh_sq : h * h = (↑u⁻¹ : A) := rpow_neg_half_mul_self_eq_inv u hu_nn
    let X : A := h * B
    let Y : A := h * C
    have hXX : star X * X = B := by
      dsimp only [X]
      rw [star_mul, hB_nn.isSelfAdjoint.star_eq, hh_sa.star_eq]
      calc (B * h) * (h * B) = B * (h * h) * B := by simp only [mul_assoc]
        _ = B * (↑u⁻¹ : A) * B := by rw [hh_sq]
        _ = B := hBB
    have hXY_sum : X + Y = CFC.sqrt (u : A) := by
      dsimp only [X, Y]
      calc h * B + h * C = h * (u : A) := by rw [← mul_add, ← hu_eq]
        _ = h * (CFC.sqrt (u : A) * CFC.sqrt (u : A)) := by
              rw [CFC.sqrt_mul_sqrt_self (u : A) hu_nn]
        _ = (h * CFC.sqrt (u : A)) * CFC.sqrt (u : A) := by rw [← mul_assoc]
        _ = CFC.sqrt (u : A) := by rw [hh_sqrt, one_mul]
    have hXS : star X * CFC.sqrt (u : A) = B := by
      dsimp only [X]
      rw [star_mul, hB_nn.isSelfAdjoint.star_eq, hh_sa.star_eq, mul_assoc, hh_sqrt, mul_one]
    have hSX : CFC.sqrt (u : A) * X = B := by
      dsimp only [X]
      rw [← mul_assoc, hsqrt_h, one_mul]
    let μ : ℝ := r⁻¹
    have hμ_ne : μ ≠ 0 := inv_ne_zero hr
    have hlin : X + μ • Y = h * (B + μ • C) := by
      dsimp only [X, Y]
      rw [mul_add, mul_smul_comm]
    have hquad : star (X + μ • Y) * (X + μ • Y) = B + (μ ^ 2) • C := by
      have hexp : X + μ • Y = (1 - μ) • X + μ • CFC.sqrt (u : A) := by
        have hY : Y = CFC.sqrt (u : A) - X := eq_sub_of_add_eq' hXY_sum
        rw [hY, smul_sub, sub_smul, one_smul]
        abel
      have hstar_real_smul : ∀ (s : ℝ) (z : A), star (s • z) = s • star z := fun s z ↦ by
        rw [← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]
      have hstar_exp : star (X + μ • Y) = (1 - μ) • star X + μ • CFC.sqrt (u : A) := by
        rw [hexp, star_add, hstar_real_smul, hstar_real_smul,
          (CFC.sqrt_nonneg (u : A)).isSelfAdjoint.star_eq]
      calc star (X + μ • Y) * (X + μ • Y)
          = ((1 - μ) • star X + μ • CFC.sqrt (u : A)) *
            ((1 - μ) • X + μ • CFC.sqrt (u : A)) := by
              rw [hstar_exp]; congr 1
        _ = ((1 - μ) * (1 - μ)) • (star X * X) + ((1 - μ) * μ) • (star X * CFC.sqrt (u : A)) +
            (μ * (1 - μ)) • (CFC.sqrt (u : A) * X) +
            (μ * μ) • (CFC.sqrt (u : A) * CFC.sqrt (u : A)) := by
              simp only [add_mul, mul_add, smul_mul_smul_comm]
              abel
        _ = B + (μ ^ 2) • C := by
              rw [hXX, hXS, hSX, CFC.sqrt_mul_sqrt_self (u : A) hu_nn, hu_eq, smul_add]
              module
    obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_algebraMap_le_of_nonneg_isUnit hu_nn u.isUnit
    have hquad_ge : min 1 (μ ^ 2) • (u : A) ≤ star (X + μ • Y) * (X + μ • Y) := by
      rw [hquad, hu_eq, smul_add]
      exact add_le_add
        (by simpa using smul_le_smul_of_nonneg_right (min_le_left 1 (μ ^ 2)) hB_nn)
        (smul_le_smul_of_nonneg_right (min_le_right 1 (μ ^ 2)) hC_nn)
    have hsq_pencil : (B + μ • C) * (B + μ • C) =
        star (X + μ • Y) * (u : A) * (X + μ • Y) := by
      have hBμC : B + μ • C = CFC.sqrt (u : A) * (X + μ • Y) := by
        rw [hlin, ← mul_assoc, hsqrt_h, one_mul]
      have hsa_p : IsSelfAdjoint (B + μ • C) := by
        refine hB_nn.isSelfAdjoint.add ?_
        rw [IsSelfAdjoint, ← Complex.coe_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
          hC_nn.isSelfAdjoint.star_eq]
      calc (B + μ • C) * (B + μ • C)
          = star (B + μ • C) * (B + μ • C) := by rw [hsa_p.star_eq]
        _ = (star (X + μ • Y) * CFC.sqrt (u : A)) * (CFC.sqrt (u : A) * (X + μ • Y)) := by
              conv_lhs => rw [hBμC]
              rw [star_mul, (CFC.sqrt_nonneg (u : A)).isSelfAdjoint.star_eq]
        _ = star (X + μ • Y) * (CFC.sqrt (u : A) * CFC.sqrt (u : A)) * (X + μ • Y) := by
              simp only [mul_assoc]
        _ = star (X + μ • Y) * (u : A) * (X + μ • Y) := by
              rw [CFC.sqrt_mul_sqrt_self (u : A) hu_nn]
    have hsq_ge : (c * min 1 (μ ^ 2)) • (u : A) ≤ (B + μ • C) * (B + μ • C) := by
      have h1 : star (X + μ • Y) * algebraMap ℝ A c * (X + μ • Y) ≤
          star (X + μ • Y) * (u : A) * (X + μ • Y) :=
        star_left_conjugate_le_conjugate hc_le (X + μ • Y)
      have h2 : star (X + μ • Y) * algebraMap ℝ A c * (X + μ • Y) =
          c • (star (X + μ • Y) * (X + μ • Y)) := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc]
      rw [hsq_pencil, ← smul_smul]
      exact (smul_le_smul_of_nonneg_left hquad_ge hc_pos.le).trans (h2 ▸ h1)
    have hk_pos : 0 < c * min 1 (μ ^ 2) :=
      mul_pos hc_pos (lt_min zero_lt_one (sq_pos_of_ne_zero hμ_ne))
    have hBμC_unit : IsUnit (B + μ • C) := by
      have hxx : IsUnit ((B + μ • C) * (B + μ • C)) :=
        isUnit_of_ge_smul_pos_unit hu_nn u.isUnit hk_pos hsq_ge
      exact (Commute.refl (B + μ • C)).isUnit_mul_iff.mp hxx |>.1
    have hscale : r • B + C = r • (B + μ • C) := by
      dsimp only [μ]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hr, one_smul]
    rw [hscale]
    have hr_unit : IsUnit (algebraMap ℝ A r) := (isUnit_iff_ne_zero.mpr hr).map (algebraMap ℝ A)
    have hsmul_eq : r • (B + μ • C) = algebraMap ℝ A r * (B + μ • C) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [hsmul_eq]
    exact hr_unit.mul hBμC_unit
  tfae_finish

end PositivePencils

/-! ### Section 1.2: Remark 1.5(2) via Block Schur Complement -/

section SpectralRay

/-- **Remark 1.5(2)**: if $(P_1, \dots, P_n) \in \mathbf{PI}_n(\mathcal{A})$
(so $\sum_{i=1}^n P_i$ is invertible in $\mathcal{A}$), then for every $i \in \{1, \dots, n\}$ and
every real $\lambda > n - 1$, the operator $\sum_{j \neq i} P_j - \lambda P_i$ is invertible in
$\mathcal{A}$. -/
theorem isUnit_sum_other_sub_smul_of_hasInvertibleSum {A : Type*} [CStarAlgebra A]
    {n : ℕ} {P : Fin n → A} (hPI : HasInvertibleSum P)
    (i : Fin n) {r : ℝ} (hr : (n : ℝ) - 1 < r) :
    IsUnit ((∑ j ∈ Finset.univ.erase i, P j) - r • P i) := by
  classical
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let S : A := ∑ j, P j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (hPI.1.isStarProjection j).nonneg
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_algebraMap_le_of_nonneg_isUnit hS_nn hPI.2
  let p : A := P i
  let q : A := 1 - P i
  have hp : IsStarProjection p := hPI.1.isStarProjection i
  have hq : IsStarProjection q := hp.one_sub
  have hpq : p * q = 0 := hp.mul_one_sub_self
  have hqp : q * p = 0 := hp.one_sub_mul_self
  have hp_add_q : p + q = 1 := by dsimp only [p, q]; abel
  let μ : ℝ := -r
  have hμ_lt : μ < 1 - (n : ℝ) := by dsimp only [μ]; linarith
  let X : A := (∑ j ∈ Finset.univ.erase i, P j) + μ • P i
  have hX_eq_orig : X = (∑ j ∈ Finset.univ.erase i, P j) - r • P i := by
    dsimp only [X, μ]
    rw [neg_smul, sub_eq_add_neg]
  have hX_eq_S : X = S + (μ - 1) • p := by
    dsimp only [X, S, p]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_smul, one_smul]
    abel
  let A₁ : A := p * S * p
  let A₂ : A := p * S * q
  let A₄ : A := q * S * q
  have hqA₄q : q * A₄ * q = A₄ := by
    dsimp only [A₄]
    calc q * (q * S * q) * q = (q * q) * S * (q * q) := by simp only [mul_assoc]
      _ = q * S * q := by rw [hq.isIdempotentElem.eq]
  have hA₄_ge : c • q ≤ A₄ := by
    have h1 := hq.isSelfAdjoint.conjugate_le_conjugate hc_le
    rwa [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      hq.isIdempotentElem.eq] at h1
  have hA₄p_unit : IsUnit (A₄ + p) := by
    let m : ℝ := min c 1
    have hm_pos : 0 < m := lt_min hc_pos zero_lt_one
    have hm_le : algebraMap ℝ A m ≤ A₄ + p := by
      rw [Algebra.algebraMap_eq_smul_one, ← hp_add_q, add_comm p q, smul_add]
      refine add_le_add
        ((smul_le_smul_of_nonneg_right (min_le_left c 1) hq.nonneg).trans hA₄_ge) ?_
      simpa only [one_smul] using smul_le_smul_of_nonneg_right (min_le_right c 1) hp.nonneg
    exact isUnit_of_algebraMap_le hm_pos hm_le
  obtain ⟨uA₄p, huA₄p_eq⟩ := hA₄p_unit
  have hA₄p_nn : 0 ≤ (uA₄p : A) :=
    huA₄p_eq ▸ add_nonneg (hq.isSelfAdjoint.conjugate_nonneg hS_nn) hp.nonneg
  let B₄ : A := q * (↑uA₄p⁻¹ : A) * q
  have hB₄_nn : 0 ≤ B₄ :=
    hq.isSelfAdjoint.conjugate_nonneg (CFC.inv_nonneg_of_nonneg uA₄p hA₄p_nn)
  obtain ⟨B₄', hqB₄'q, hA₄_B₄', hB₄'_A₄⟩ := exists_corner_inv_of_add_compl_isUnit
    hq.isIdempotentElem hqp hpq hqA₄q (huA₄p_eq ▸ uA₄p.isUnit)
  have hB₄_eq : B₄ = B₄' := by
    have hqB₄q : q * B₄ * q = B₄ := by
      dsimp only [B₄]
      calc q * (q * (↑uA₄p⁻¹ : A) * q) * q = (q * q) * (↑uA₄p⁻¹ : A) * (q * q) := by
            simp only [mul_assoc]
        _ = q * (↑uA₄p⁻¹ : A) * q := by rw [hq.isIdempotentElem.eq]
    have hqA₄ : q * A₄ = A₄ := by
      calc q * A₄ = q * (q * A₄ * q) := by conv_lhs => rw [← hqA₄q]
        _ = (q * q) * A₄ * q := by simp only [mul_assoc]
        _ = A₄ := by rw [hq.isIdempotentElem.eq, hqA₄q]
    have hA₄q : A₄ * q = A₄ := by
      calc A₄ * q = (q * A₄ * q) * q := by conv_lhs => rw [← hqA₄q]
        _ = q * A₄ * (q * q) := by simp only [mul_assoc]
        _ = A₄ := by rw [hq.isIdempotentElem.eq, hqA₄q]
    have hq_comm_u : q * (uA₄p : A) = (uA₄p : A) * q := by
      rw [huA₄p_eq, mul_add, add_mul, hqA₄, hA₄q, hqp, hpq]
    have hq_comm_inv : q * (↑uA₄p⁻¹ : A) = (↑uA₄p⁻¹ : A) * q :=
      (Commute.units_inv_right hq_comm_u).eq
    have hA₄_B₄ : A₄ * B₄ = q := by
      dsimp only [B₄]
      calc A₄ * (q * (↑uA₄p⁻¹ : A) * q)
          = (A₄ + p) * ((q * (↑uA₄p⁻¹ : A)) * q) := by
              rw [add_mul, ← mul_assoc p, ← mul_assoc p, hpq, zero_mul, zero_mul, add_zero]
        _ = ((uA₄p : A) * (↑uA₄p⁻¹ : A)) * (q * q) := by
              rw [← huA₄p_eq, hq_comm_inv]; simp only [mul_assoc]
        _ = q := by rw [uA₄p.mul_inv, one_mul, hq.isIdempotentElem.eq]
    have hqB₄ : q * B₄ = B₄ := by
      calc q * B₄ = q * (q * B₄ * q) := by conv_lhs => rw [← hqB₄q]
        _ = (q * q) * B₄ * q := by simp only [mul_assoc]
        _ = B₄ := by rw [hq.isIdempotentElem.eq, hqB₄q]
    calc B₄ = q * B₄ := hqB₄.symm
        _ = (B₄' * A₄) * B₄ := by rw [hB₄'_A₄]
        _ = B₄' * (A₄ * B₄) := by rw [mul_assoc]
        _ = B₄' * q := by rw [hA₄_B₄]
        _ = B₄' := by
            calc B₄' * q = (q * B₄' * q) * q := by conv_lhs => rw [← hqB₄'q]
              _ = q * B₄' * (q * q) := by simp only [mul_assoc]
              _ = B₄' := by rw [hq.isIdempotentElem.eq, hqB₄'q]
  have hqB₄q : q * B₄ * q = B₄ := hB₄_eq ▸ hqB₄'q
  have hA₄_B₄ : A₄ * B₄ = q := hB₄_eq ▸ hA₄_B₄'
  have hB₄_A₄ : B₄ * A₄ = q := hB₄_eq ▸ hB₄'_A₄
  have hqB₄ : q * B₄ = B₄ := by
    calc q * B₄ = q * (q * B₄ * q) := by conv_lhs => rw [← hqB₄q]
      _ = (q * q) * B₄ * q := by simp only [mul_assoc]
      _ = B₄ := by rw [hq.isIdempotentElem.eq, hqB₄q]
  have hB₄q : B₄ * q = B₄ := by
    calc B₄ * q = (q * B₄ * q) * q := by conv_lhs => rw [← hqB₄q]
      _ = q * B₄ * (q * q) := by simp only [mul_assoc]
      _ = B₄ := by rw [hq.isIdempotentElem.eq, hqB₄q]
  have hpB₄ : p * B₄ = 0 := by rw [← hqB₄, ← mul_assoc, hpq, zero_mul]
  have hB₄p : B₄ * p = 0 := by rw [← hB₄q, mul_assoc, hqp, mul_zero]
  let W : A := A₁ - A₂ * B₄ * star A₂ + (μ - 1) • p
  have hpA₁p : p * A₁ * p = A₁ := by
    dsimp only [A₁]
    calc p * (p * S * p) * p = (p * p) * S * (p * p) := by simp only [mul_assoc]
      _ = p * S * p := by rw [hp.isIdempotentElem.eq]
  have hpA₂ : p * A₂ = A₂ := by
    dsimp only [A₂]; rw [← mul_assoc, ← mul_assoc, hp.isIdempotentElem.eq]
  have hA₂sp : star A₂ * p = star A₂ := by
    dsimp only [A₂]
    rw [star_mul, star_mul, hq.isSelfAdjoint.star_eq, hS_nn.isSelfAdjoint.star_eq,
      hp.isSelfAdjoint.star_eq, mul_assoc, mul_assoc, hp.isIdempotentElem.eq]
  have hpWp : p * W * p = W := by
    dsimp only [W]
    rw [mul_add, add_mul, mul_sub, sub_mul, hpA₁p, mul_smul_comm, smul_mul_assoc,
      hp.isIdempotentElem.eq, hp.isIdempotentElem.eq]
    congr 2
    calc p * (A₂ * B₄ * star A₂) * p
        = (p * A₂) * B₄ * (star A₂ * p) := by simp only [mul_assoc]
      _ = A₂ * B₄ * star A₂ := by rw [hpA₂, hA₂sp]
  have hnegW_ge : (1 - (n : ℝ) - μ) • p ≤ -W := by
    have hA₁_le : A₁ ≤ (n : ℝ) • p := by
      have hS_le : S ≤ algebraMap ℝ A (n : ℝ) := by
        have hterm : ∀ j : Fin n, P j ≤ (1 : A) := fun j ↦ (hPI.1.isStarProjection j).le_one
        calc S = ∑ j : Fin n, P j := rfl
          _ ≤ ∑ _j : Fin n, (1 : A) := Finset.sum_le_sum fun j _ ↦ hterm j
          _ = algebraMap ℝ A (n : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                Algebra.algebraMap_eq_smul_one, Nat.cast_smul_eq_nsmul ℝ]
      have h1 := hp.isSelfAdjoint.conjugate_le_conjugate hS_le
      rwa [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
        hp.isIdempotentElem.eq] at h1
    have hpos_term : 0 ≤ A₂ * B₄ * star A₂ := star_right_conjugate_nonneg hB₄_nn A₂
    have hdiff : -W - (1 - (n : ℝ) - μ) • p =
        ((n : ℝ) • p - A₁) + A₂ * B₄ * star A₂ := by
      dsimp only [W]
      module
    rw [← sub_nonneg, hdiff]
    exact add_nonneg (sub_nonneg.mpr hA₁_le) hpos_term
  have hWp_unit : IsUnit (W + q) := by
    have hneg_unit : IsUnit (-W + q) := by
      let δ : ℝ := min (1 - (n : ℝ) - μ) 1
      have hδ_pos : 0 < δ := lt_min (by linarith) zero_lt_one
      have hδ_le : algebraMap ℝ A δ ≤ -W + q := by
        rw [Algebra.algebraMap_eq_smul_one, ← hp_add_q, smul_add]
        refine add_le_add
          ((smul_le_smul_of_nonneg_right (min_le_left (1 - (n : ℝ) - μ) 1) hp.nonneg).trans
            hnegW_ge) ?_
        have hq_le := smul_le_smul_of_nonneg_right (min_le_right (1 - (n : ℝ) - μ) 1) hq.nonneg
        rwa [one_smul] at hq_le
      exact isUnit_of_algebraMap_le hδ_pos hδ_le
    have hinv_sign : (q - p) * (q - p) = 1 := by
      have hp2 := hp.isIdempotentElem.eq
      have hq2 := hq.isIdempotentElem.eq
      calc (q - p) * (q - p) = q * q - q * p - p * q + p * p := by noncomm_ring
        _ = p + q := by rw [hq2, hqp, hpq, hp2]; abel
        _ = 1 := hp_add_q
    have hsign_unit : IsUnit (q - p) := isUnit_iff_exists.mpr ⟨q - p, hinv_sign, hinv_sign⟩
    have hrel : W + q = (q - p) * (-W + q) := by
      have hpW : p * W = W := by
        calc p * W = p * (p * W * p) := by conv_lhs => rw [← hpWp]
          _ = (p * p) * W * p := by simp only [mul_assoc]
          _ = W := by rw [hp.isIdempotentElem.eq, hpWp]
      have hqW : q * W = 0 := by rw [← hpW, ← mul_assoc, hqp, zero_mul]
      symm
      calc (q - p) * (-W + q)
          = -(q * W) + q * q + p * W - p * q := by noncomm_ring
        _ = W + q := by rw [hqW, hq.isIdempotentElem.eq, hpW, hpq]; abel
    rw [hrel]
    exact hsign_unit.mul hneg_unit
  obtain ⟨V, hpVp, hWV, hVW⟩ := exists_corner_inv_of_add_compl_isUnit hp.isIdempotentElem
    hpq hqp hpWp hWp_unit
  have hpV : p * V = V := by
    calc p * V = p * (p * V * p) := by conv_lhs => rw [← hpVp]
      _ = (p * p) * V * p := by simp only [mul_assoc]
      _ = V := by rw [hp.isIdempotentElem.eq, hpVp]
  have hVp : V * p = V := by
    calc V * p = (p * V * p) * p := by conv_lhs => rw [← hpVp]
      _ = p * V * (p * p) := by simp only [mul_assoc]
      _ = V := by rw [hp.isIdempotentElem.eq, hpVp]
  have hqV : q * V = 0 := by rw [← hpV, ← mul_assoc, hqp, zero_mul]
  have hVq : V * q = 0 := by rw [← hVp, mul_assoc, hpq, mul_zero]
  have hX_blocks : X = (A₁ + (μ - 1) • p) + A₂ + star A₂ + A₄ := by
    have hS_blocks : S = A₁ + A₂ + star A₂ + A₄ := by
      have hA₂_star : star A₂ = q * S * p := by
        dsimp only [A₂]
        rw [star_mul, star_mul, hq.isSelfAdjoint.star_eq, hS_nn.isSelfAdjoint.star_eq,
          hp.isSelfAdjoint.star_eq, mul_assoc]
      rw [hA₂_star]
      dsimp only [A₁, A₂, A₄]
      calc S = (p + q) * S * (p + q) := by rw [hp_add_q, one_mul, mul_one]
        _ = p * S * p + p * S * q + q * S * p + q * S * q := by noncomm_ring
    rw [hX_eq_S, hS_blocks]
    abel
  let R : A := 1 - B₄ * star A₂
  let R_inv : A := 1 + B₄ * star A₂
  have hA₂s_B₄ : star A₂ * B₄ = 0 := by
    rw [← hA₂sp, mul_assoc, hpB₄, mul_zero]
  have hR_unit : IsUnit R := by
    have hsq : (B₄ * star A₂) * (B₄ * star A₂) = 0 := by
      rw [mul_assoc B₄ (star A₂), ← mul_assoc (star A₂), hA₂s_B₄, zero_mul, mul_zero]
    refine isUnit_iff_exists.mpr ⟨R_inv, ?_, ?_⟩
    · dsimp only [R, R_inv]
      calc (1 - B₄ * star A₂) * (1 + B₄ * star A₂)
          = 1 - (B₄ * star A₂) * (B₄ * star A₂) := by noncomm_ring
        _ = 1 := by rw [hsq, sub_zero]
    · dsimp only [R, R_inv]
      calc (1 + B₄ * star A₂) * (1 - B₄ * star A₂)
          = 1 - (B₄ * star A₂) * (B₄ * star A₂) := by noncomm_ring
        _ = 1 := by rw [hsq, sub_zero]
  have hXR : X * R = W + A₂ + A₄ := by
    have hA₁_B₄ : (A₁ + (μ - 1) • p) * B₄ = 0 := by
      have hA₁p : A₁ * p = A₁ := by
        dsimp only [A₁]; rw [mul_assoc, hp.isIdempotentElem.eq]
      rw [add_mul, ← hA₁p, mul_assoc A₁ p B₄, hpB₄, mul_zero, smul_mul_assoc, hpB₄, smul_zero,
        add_zero]
    have hA₂s_q : q * star A₂ = star A₂ := by
      have hA₂_star : star A₂ = q * S * p := by
        dsimp only [A₂]
        rw [star_mul, star_mul, hq.isSelfAdjoint.star_eq, hS_nn.isSelfAdjoint.star_eq,
          hp.isSelfAdjoint.star_eq, mul_assoc]
      rw [hA₂_star]
      calc q * (q * S * p) = (q * q) * S * p := by simp only [mul_assoc]
        _ = q * S * p := by rw [hq.isIdempotentElem.eq]
    have hA₄_B₄_s : A₄ * (B₄ * star A₂) = star A₂ := by
      rw [← mul_assoc, hA₄_B₄, hA₂s_q]
    rw [hX_blocks]
    dsimp only [R, W]
    calc ((A₁ + (μ - 1) • p) + A₂ + star A₂ + A₄) * (1 - B₄ * star A₂)
        = (A₁ + (μ - 1) • p) + A₂ + star A₂ + A₄ -
          ((A₁ + (μ - 1) • p) * B₄) * star A₂ - A₂ * B₄ * star A₂ -
          (star A₂ * B₄) * star A₂ - A₄ * (B₄ * star A₂) := by noncomm_ring
      _ = (A₁ - A₂ * B₄ * star A₂ + (μ - 1) • p) + A₂ + A₄ := by
          rw [hA₁_B₄, zero_mul, hA₂s_B₄, zero_mul, hA₄_B₄_s]
          abel
  have hUR_unit : IsUnit (W + A₂ + A₄) := by
    let Y_inv : A := V - V * A₂ * B₄ + B₄
    have hWB₄ : W * B₄ = 0 := by
      have hWp : W * p = W := by
        calc W * p = (p * W * p) * p := by conv_lhs => rw [← hpWp]
          _ = p * W * (p * p) := by simp only [mul_assoc]
          _ = W := by rw [hp.isIdempotentElem.eq, hpWp]
      rw [← hWp, mul_assoc, hpB₄, mul_zero]
    have hB₄W : B₄ * W = 0 := by
      have hpW : p * W = W := by
        calc p * W = p * (p * W * p) := by conv_lhs => rw [← hpWp]
          _ = (p * p) * W * p := by simp only [mul_assoc]
          _ = W := by rw [hp.isIdempotentElem.eq, hpWp]
      rw [← hpW, ← mul_assoc, hB₄p, zero_mul]
    have hA₂V : A₂ * V = 0 := by
      dsimp only [A₂]; rw [mul_assoc, hqV, mul_zero]
    have hB₄A₂ : B₄ * A₂ = 0 := by
      dsimp only [A₂]
      calc B₄ * (p * S * q) = (B₄ * p) * S * q := by simp only [mul_assoc]
        _ = 0 := by rw [hB₄p, zero_mul, zero_mul]
    have hA₄V : A₄ * V = 0 := by
      dsimp only [A₄]; rw [mul_assoc, hqV, mul_zero]
    have hVA₄ : V * A₄ = 0 := by
      dsimp only [A₄]
      calc V * (q * S * q) = (V * q) * S * q := by simp only [mul_assoc]
        _ = 0 := by rw [hVq, zero_mul, zero_mul]
    have hA₂q : A₂ * q = A₂ := by
      dsimp only [A₂]; rw [mul_assoc, hq.isIdempotentElem.eq]
    refine isUnit_iff_exists.mpr ⟨Y_inv, ?_, ?_⟩
    · dsimp only [Y_inv]
      calc (W + A₂ + A₄) * (V - V * A₂ * B₄ + B₄)
          = W * V - (W * V) * A₂ * B₄ + W * B₄ +
            A₂ * V - (A₂ * V) * A₂ * B₄ + A₂ * B₄ +
            A₄ * V - (A₄ * V) * A₂ * B₄ + A₄ * B₄ := by noncomm_ring
        _ = p - (p * A₂) * B₄ + A₂ * B₄ + q := by
            rw [hWV, hWB₄, hA₂V, hA₄V, hA₄_B₄]
            simp only [zero_mul, add_zero, sub_zero]
        _ = 1 := by rw [hpA₂, sub_add_cancel, hp_add_q]
    · dsimp only [Y_inv]
      calc (V - V * A₂ * B₄ + B₄) * (W + A₂ + A₄)
          = V * W + V * A₂ + V * A₄ -
            V * A₂ * (B₄ * W) - V * A₂ * (B₄ * A₂) - V * A₂ * (B₄ * A₄) +
            B₄ * W + B₄ * A₂ + B₄ * A₄ := by noncomm_ring
        _ = p + V * A₂ - V * (A₂ * q) + q := by
            rw [hVW, hVA₄, hB₄W, hB₄A₂, hB₄_A₄]
            simp only [mul_zero, add_zero, sub_zero, mul_assoc]
        _ = 1 := by rw [hA₂q, add_sub_cancel_right, hp_add_q]
  rw [← hX_eq_orig]
  have hXR_unit : IsUnit (X * R) := hXR ▸ hUR_unit
  obtain ⟨uR, huR⟩ := hR_unit
  have hX_recover : X = (X * R) * (↑uR⁻¹ : A) := by rw [mul_assoc, ← huR, uR.mul_inv, mul_one]
  rw [hX_recover]
  exact hXR_unit.mul uR⁻¹.isUnit

end SpectralRay

end Papers.arxiv_1210_4670

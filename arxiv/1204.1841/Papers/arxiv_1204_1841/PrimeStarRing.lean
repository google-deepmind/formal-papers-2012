module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaofei Qi, Jinchuan Hou, "Strong skew
   commutativity preserving maps on von Neumann algebras", arXiv:1204.1841,
   https://arxiv.org/abs/1204.1841, DOI: https://doi.org/10.1016/j.jmaa.2012.07.036. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1204_1841.Defs
public import PaperLib.RingTheory.TwoSidedIdeal.ExtendedCentroid
public import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Basic
public import PaperLib.Analysis.VonNeumannAlgebra.TypeOneSummand
public import PaperLib.Analysis.CStarAlgebra.ProjectionSpan

import Mathlib.Tactic.Abel

/-!
# Strong Skew Commutativity Preserving Maps on Prime `*`-Rings and Factors

Formalization of Section 2 of Qi and Hou, *"Strong skew commutativity preserving maps on von
Neumann algebras"* (`arXiv:1204.1841`), using only the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* Brešar–Martindale linear dependence/independence specializations in `Ring.MaxLeftQuotient A`
  over `Ring.ExtendedCentroid A`:
  `Papers.arxiv_1204_1841.mem_span_right_of_sum_mul_coeHom_mul_eq_of_linearIndependent_left`,
  `Papers.arxiv_1204_1841.mem_span_left_of_sum_mul_coeHom_mul_eq_of_linearIndependent_right`,
  `Papers.arxiv_1204_1841.not_linearIndependent_of_mul_coeHom_mul_eq`,
  `Papers.arxiv_1204_1841.exists_smul_eq_of_mul_coeHom_mul_eq`.
* Preservation of the central self-adjoint locus and additivity up to `centralSelfAdjoint`:
  `Papers.arxiv_1204_1841.mem_centralSelfAdjoint_iff_apply_mem`,
  `Papers.arxiv_1204_1841.image_centralSelfAdjoint_eq`,
  `Papers.arxiv_1204_1841.add_sub_mem_centralSelfAdjoint`,
  `Papers.arxiv_1204_1841.exists_centralSelfAdjoint_add`.
* Peirce-block analysis of surjective SSCP maps on prime `*`-rings with a nontrivial projection:
  `Papers.arxiv_1204_1841.isSelfAdjoint_apply_proj`,
  `Papers.arxiv_1204_1841.exists_extendedCentroid_proj_form`,
  `Papers.arxiv_1204_1841.apply_mem_peirceBlock_proj_one_sub`,
  `Papers.arxiv_1204_1841.apply_mem_peirceBlock_one_sub_proj`,
  `Papers.arxiv_1204_1841.apply_mem_peirceBlock_proj_proj`,
  `Papers.arxiv_1204_1841.apply_mem_peirceBlock_one_sub_one_sub`,
  `Papers.arxiv_1204_1841.extendedCentroid_proj_scalar_sq_eq_one`,
  `Papers.arxiv_1204_1841.exists_map_centralSelfAdjoint_of_sscp`,
  `Papers.arxiv_1204_1841.exists_map_center_of_sscp`.
* Prime `*`-algebras with second-kind involution and factor von Neumann algebras:
  `Papers.arxiv_1204_1841.isStrongSkewCommPreserving_iff_of_isSecondKindOver`,
  `Papers.arxiv_1204_1841.isStrongSkewCommPreserving_iff_of_isFactor`.
* Positive and sharpness witnesses on `Matrix (Fin 2) (Fin 2) ℂ`,
  `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`, `⊤ : VonNeumannAlgebra ℂ`,
  `Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ`, and `ℝ`.

## Source correspondence

* `main.tex` (Section 2, `L171-461`):
  * Theorem 2.1 (`L178-187`) & Lemma 2.9 (`L401-418`):
    `exists_map_centralSelfAdjoint_of_sscp`, `exists_map_center_of_sscp`.
  * Lemma 2.2 (`L198-208`):
    `mem_span_right_of_sum_mul_coeHom_mul_eq_of_linearIndependent_left`,
    `mem_span_left_of_sum_mul_coeHom_mul_eq_of_linearIndependent_right`,
    `not_linearIndependent_of_mul_coeHom_mul_eq`,
    `exists_smul_eq_of_mul_coeHom_mul_eq`.
  * Lemma 2.3 (`L218-233`):
    `mem_centralSelfAdjoint_iff_apply_mem`, `image_centralSelfAdjoint_eq`.
  * Lemma 2.4 (`L236-248`):
    `add_sub_mem_centralSelfAdjoint`, `exists_centralSelfAdjoint_add`.
  * Lemma 2.5 (`L263-309`):
    `isSelfAdjoint_apply_proj`, `exists_extendedCentroid_proj_form`.
  * Lemma 2.6 (`L317-344`):
    `apply_mem_peirceBlock_proj_one_sub`, `apply_mem_peirceBlock_one_sub_proj`.
  * Lemma 2.7 (`L346-380`):
    `apply_mem_peirceBlock_proj_proj`, `apply_mem_peirceBlock_one_sub_one_sub`.
  * Lemma 2.8 (`L382-399`):
    `extendedCentroid_proj_scalar_sq_eq_one`.
  * Theorem 2.10 (`L426-447`):
    `isStrongSkewCommPreserving_iff_of_isSecondKindOver`.
  * Theorem 2.11 (`L456-460`):
    `isStrongSkewCommPreserving_iff_of_isFactor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1204_1841

section BresarMartindale

/-- Brešar–Martindale two-sided linear dependence lemma (right span form) over the extended
centroid of a prime ring (Brešar's theorem). -/
theorem mem_span_right_of_sum_mul_coeHom_mul_eq_of_linearIndependent_left {A : Type*} [Ring A]
    [IsPrimeRing A] {n m : ℕ} {A_ B : Fin n → Ring.MaxLeftQuotient A}
    {C_ D : Fin m → Ring.MaxLeftQuotient A}
    (hsum : ∀ X : A, ∑ i : Fin n, A_ i * Ring.MaxLeftQuotient.coeHom X * B i =
      ∑ j : Fin m, C_ j * Ring.MaxLeftQuotient.coeHom X * D j)
    (hA : LinearIndependent (Ring.ExtendedCentroid A) A_) :
    ∀ i : Fin n, B i ∈ Submodule.span (Ring.ExtendedCentroid A) (Set.range D) :=
  Ring.ExtendedCentroid.mem_span_right_of_sum_mul_coeHom_mul_eq_of_linearIndependent_left hsum hA

/-- Brešar–Martindale two-sided linear dependence lemma (left span form) over the extended
centroid of a prime ring (Brešar's theorem). -/
theorem mem_span_left_of_sum_mul_coeHom_mul_eq_of_linearIndependent_right {A : Type*} [Ring A]
    [IsPrimeRing A] {n m : ℕ} {A_ B : Fin n → Ring.MaxLeftQuotient A}
    {C_ D : Fin m → Ring.MaxLeftQuotient A}
    (hsum : ∀ X : A, ∑ i : Fin n, A_ i * Ring.MaxLeftQuotient.coeHom X * B i =
      ∑ j : Fin m, C_ j * Ring.MaxLeftQuotient.coeHom X * D j)
    (hB : LinearIndependent (Ring.ExtendedCentroid A) B) :
    ∀ i : Fin n, A_ i ∈ Submodule.span (Ring.ExtendedCentroid A) (Set.range C_) :=
  Ring.ExtendedCentroid.mem_span_left_of_sum_mul_coeHom_mul_eq_of_linearIndependent_right hsum hB

/-- Two-element linear dependence over `Ring.ExtendedCentroid A` for elements satisfying
`a * coeHom X * b = b * coeHom X * a` for all `X : A`. -/
theorem not_linearIndependent_of_mul_coeHom_mul_eq {A : Type*} [Ring A] [IsPrimeRing A]
    {a b : Ring.MaxLeftQuotient A}
    (h : ∀ X : A,
      a * Ring.MaxLeftQuotient.coeHom X * b = b * Ring.MaxLeftQuotient.coeHom X * a) :
    ¬ LinearIndependent (Ring.ExtendedCentroid A) ![a, b] :=
  Ring.ExtendedCentroid.not_linearIndependent_of_mul_coeHom_mul_eq h

/-- Two-element Brešar–Martindale proportionality over `Ring.ExtendedCentroid A`. -/
theorem exists_smul_eq_of_mul_coeHom_mul_eq {A : Type*} [Ring A] [IsPrimeRing A]
    {a b : Ring.MaxLeftQuotient A} (ha : a ≠ 0)
    (h : ∀ X : A,
      a * Ring.MaxLeftQuotient.coeHom X * b = b * Ring.MaxLeftQuotient.coeHom X * a) :
    ∃ c : Ring.ExtendedCentroid A, b = c • a :=
  Ring.ExtendedCentroid.exists_smul_eq_of_mul_coeHom_mul_eq ha h

end BresarMartindale

section CentralSelfAdjointAndAdditivity

/-- A surjective SSCP map preserves and reflects membership in `centralSelfAdjoint A`. -/
theorem mem_centralSelfAdjoint_iff_apply_mem {A : Type*} [Ring A] [StarRing A] {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ) (a : A) :
    φ a ∈ centralSelfAdjoint A ↔ a ∈ centralSelfAdjoint A := by
  have hs := isStrongSkewCommPreserving_iff.mp hsscp
  simp only [mem_centralSelfAdjoint_iff_forall_skewLie_eq_zero]
  refine ⟨fun h b ↦ ?_, fun h x ↦ ?_⟩
  · rw [← hs a b]
    exact h (φ b)
  · obtain ⟨b, rfl⟩ := hsurj x
    rw [hs a b]
    exact h b

/-- Every surjective SSCP map fixes `centralSelfAdjoint A` setwise. -/
theorem image_centralSelfAdjoint_eq {A : Type*} [Ring A] [StarRing A] {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ) :
    φ '' centralSelfAdjoint A = centralSelfAdjoint A := by
  ext z
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact (mem_centralSelfAdjoint_iff_apply_mem hsurj hsscp a).mpr ha
  · obtain ⟨a, rfl⟩ := hsurj z
    exact ⟨a, (mem_centralSelfAdjoint_iff_apply_mem hsurj hsscp a).mp hz, rfl⟩

/-- Any surjective SSCP map is additive modulo `centralSelfAdjoint A`. -/
theorem add_sub_mem_centralSelfAdjoint {A : Type*} [Ring A] [StarRing A] {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ) (t s : A) :
    φ (t + s) - φ t - φ s ∈ centralSelfAdjoint A := by
  have hs := isStrongSkewCommPreserving_iff.mp hsscp
  rw [mem_centralSelfAdjoint_iff_forall_skewLie_eq_zero]
  intro x
  obtain ⟨r, rfl⟩ := hsurj x
  rw [skewLie_sub_left, skewLie_sub_left, hs (t + s) r, hs t r, hs s r, skewLie_add_left]
  abel

/-- Existence form of additivity modulo `centralSelfAdjoint A` for a surjective SSCP map. -/
theorem exists_centralSelfAdjoint_add {A : Type*} [Ring A] [StarRing A] {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ) (t s : A) :
    ∃ z ∈ centralSelfAdjoint A, φ (t + s) = φ t + φ s + z := by
  refine ⟨φ (t + s) - φ t - φ s, add_sub_mem_centralSelfAdjoint hsurj hsscp t s, ?_⟩
  abel

end CentralSelfAdjointAndAdditivity

section PeirceCalculations

private lemma isStarProjection_one_sub {R : Type*} [Ring R] [StarRing R] {P : R}
    (hP : IsStarProjection P) : IsStarProjection (1 - P) where
  isIdempotentElem := by
    rw [IsIdempotentElem, sub_mul, one_mul, mul_sub, mul_one, hP.isIdempotentElem.eq]
    abel
  isSelfAdjoint := by
    change star (1 - P) = 1 - P
    rw [star_sub, star_one, hP.isSelfAdjoint.star_eq]

private lemma mul_one_sub_self {R : Type*} [Ring R] [StarRing R] {P : R}
    (hP : IsStarProjection P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP.isIdempotentElem.eq, sub_self]

private lemma one_sub_mul_self {R : Type*} [Ring R] [StarRing R] {P : R}
    (hP : IsStarProjection P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP.isIdempotentElem.eq, sub_self]

private lemma one_sub_ne_zero_of_ne_one {R : Type*} [Ring R] {P : R} (hP1 : P ≠ 1) :
    1 - P ≠ 0 :=
  sub_ne_zero.mpr hP1.symm

private lemma one_sub_ne_one_of_ne_zero {R : Type*} [Ring R] {P : R} (hP0 : P ≠ 0) :
    1 - P ≠ 1 := by
  intro h
  apply hP0
  have h0 : 1 - P - 1 = 0 := sub_eq_zero.mpr h
  have hneg : -P = 0 := by
    calc
      -P = 1 - P - 1 := by abel
      _ = 0 := h0
  exact neg_eq_zero.mp hneg

private lemma mul_left_eq_zero_of_mem_peirceBlock {R : Type*} [SemigroupWithZero R] {p q r x : R}
    (hqp : q * p = 0) (hx : x ∈ peirceBlock p r) : q * x = 0 := by
  rw [mem_peirceBlock_iff] at hx
  calc
    q * x = q * (p * x * r) := by rw [hx]
    _ = (q * p) * x * r := by simp only [mul_assoc]
    _ = 0 := by rw [hqp, zero_mul, zero_mul]

private lemma mul_right_eq_zero_of_mem_peirceBlock {R : Type*} [SemigroupWithZero R] {p q r x : R}
    (hrq : r * q = 0) (hx : x ∈ peirceBlock p r) : x * q = 0 := by
  rw [mem_peirceBlock_iff] at hx
  calc
    x * q = (p * x * r) * q := by rw [hx]
    _ = p * x * (r * q) := by simp only [mul_assoc]
    _ = 0 := by rw [hrq, mul_zero]

private lemma eq_zero_of_forall_mul_mul_eq_zero_left {A : Type*} [Ring A] [IsPrimeRing A]
    {a b : A} (ha : a ≠ 0) (h : ∀ r : A, a * r * b = 0) : b = 0 :=
  ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2 a b h).resolve_left ha

private lemma eq_zero_of_forall_mul_mul_eq_zero_right {A : Type*} [Ring A] [IsPrimeRing A]
    {a b : A} (hb : b ≠ 0) (h : ∀ r : A, a * r * b = 0) : a = 0 :=
  ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2 a b h).resolve_right hb

private lemma skewLie_proj_twice_eq {R : Type*} [Ring R] [StarRing R] {P : R}
    (hP : IsStarProjection P) (U : R) :
    skewLie P (skewLie P U) = P * U * (1 - P) + (1 - P) * U * P := by
  have hp2 : P * P = P := hP.isIdempotentElem.eq
  have hps : star P = P := hP.isSelfAdjoint.star_eq
  simp only [skewLie_def, hps, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, hp2]
  simp only [mul_assoc, hp2]
  abel

private lemma proj_triple_skewLie_eq {A : Type*} [Ring A] [StarRing A] {P : A}
    (hP : IsStarProjection P) {φ : A → A} (hsurj : Function.Surjective φ)
    (hsscp : IsStrongSkewCommPreserving φ) (Y : A) :
    P * skewLie (φ P) Y * P = 0 ∧ (1 - P) * skewLie (φ P) Y * (1 - P) = 0 := by
  have hs := isStrongSkewCommPreserving_iff.mp hsscp
  obtain ⟨X, rfl⟩ := hsurj Y
  have htri : skewLie P (skewLie P (skewLie (φ P) (φ X))) = skewLie (φ P) (φ X) := by
    rw [hs P X]
    exact skewLie_proj_triple hP X
  rw [skewLie_proj_twice_eq hP] at htri
  have hP1P : P * (1 - P) = 0 := mul_one_sub_self hP
  have h1PP : (1 - P) * P = 0 := one_sub_mul_self hP
  constructor
  · calc
      P * skewLie (φ P) (φ X) * P
          = P * (P * skewLie (φ P) (φ X) * (1 - P) +
              (1 - P) * skewLie (φ P) (φ X) * P) * P := by
        conv_lhs => rw [← htri]
      _ = P * (P * skewLie (φ P) (φ X) * (1 - P)) * P +
            P * ((1 - P) * skewLie (φ P) (φ X) * P) * P := by
        simp only [mul_add, add_mul]
      _ = 0 + 0 := by
        congr 1
        · simp only [mul_assoc, h1PP, mul_zero]
        · simp only [← mul_assoc, hP1P, zero_mul]
      _ = 0 := add_zero 0
  · calc
      (1 - P) * skewLie (φ P) (φ X) * (1 - P)
          = (1 - P) * (P * skewLie (φ P) (φ X) * (1 - P) +
              (1 - P) * skewLie (φ P) (φ X) * P) * (1 - P) := by
        conv_lhs => rw [← htri]
      _ = (1 - P) * (P * skewLie (φ P) (φ X) * (1 - P)) * (1 - P) +
            (1 - P) * ((1 - P) * skewLie (φ P) (φ X) * P) * (1 - P) := by
        simp only [mul_add, add_mul]
      _ = 0 + 0 := by
        congr 1
        · simp only [← mul_assoc, h1PP, zero_mul]
        · simp only [mul_assoc, hP1P, mul_zero]
      _ = 0 := add_zero 0

private lemma proj_diag_block_of_skewLie_diag_zero {A : Type*} [Ring A] [IsPrimeRing A]
    [StarRing A] {P : A} (hP : IsStarProjection P) (hP0 : P ≠ 0) (S : A)
    (hdiag : ∀ Y : A, P * skewLie S Y * P = 0) :
    IsSelfAdjoint (P * S * P) ∧
      ∃ c : Ring.ExtendedCentroid A,
        Ring.MaxLeftQuotient.coeHom (P * S * P) = c • Ring.MaxLeftQuotient.coeHom P := by
  have hp2 : P * P = P := hP.isIdempotentElem.eq
  have hps : star P = P := hP.isSelfAdjoint.star_eq
  have hcomm_star : ∀ r : A, (P * S * P) * r * P = P * r * (P * star S * P) := fun r ↦ by
    have h0 := hdiag (P * r * P)
    have hid1 : P * S * P * r * P = P * (S * (P * r * P)) * P := by
      calc
        P * S * P * r * P = P * S * P * r * (P * P) := by rw [hp2]
        _ = P * (S * (P * r * P)) * P := by simp only [mul_assoc]
    have hid2 : P * r * (P * star S * P) = P * ((P * r * P) * star S) * P := by
      calc
        P * r * (P * star S * P) = (P * P) * r * (P * star S * P) := by rw [hp2]
        _ = P * ((P * r * P) * star S) * P := by simp only [mul_assoc]
    have h1 : (P * S * P) * r * P - P * r * (P * star S * P) = 0 := by
      rw [hid1, hid2, ← sub_mul, ← mul_sub, ← skewLie_def]
      exact h0
    exact sub_eq_zero.mp h1
  have hS_sa : IsSelfAdjoint (P * S * P) := by
    have h1 := hcomm_star 1
    have h1' : P * S * P = P * star S * P := by
      calc
        P * S * P = P * S * (P * P) := by rw [hp2]
        _ = (P * S * P) * 1 * P := by simp only [mul_one, mul_assoc]
        _ = P * 1 * (P * star S * P) := h1
        _ = (P * P) * star S * P := by simp only [mul_one, mul_assoc]
        _ = P * star S * P := by rw [hp2]
    change star (P * S * P) = P * S * P
    rw [star_mul, star_mul, hps, ← mul_assoc]
    exact h1'.symm
  have hcomm : ∀ r : A, (P * S * P) * r * P = P * r * (P * S * P) := fun r ↦ by
    have h1 := hcomm_star r
    have hstar : P * star S * P = P * S * P := by
      have hs : star (P * S * P) = P * S * P := hS_sa.star_eq
      rwa [star_mul, star_mul, hps, ← mul_assoc] at hs
    rwa [hstar] at h1
  have hP_coe : Ring.MaxLeftQuotient.coeHom P ≠ 0 := fun h ↦
    hP0 (Ring.MaxLeftQuotient.coeHom_injective (by simpa only [map_zero] using h))
  obtain ⟨c, hc⟩ := exists_smul_eq_of_mul_coeHom_mul_eq hP_coe fun r ↦ by
    simpa only [map_mul] using congrArg Ring.MaxLeftQuotient.coeHom (hcomm r).symm
  exact ⟨hS_sa, c, by simpa only [← map_mul] using hc⟩

private lemma proj_apply_offdiag_zero {A : Type*} [Ring A] [IsPrimeRing A] [StarRing A] {P : A}
    (hP : IsStarProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ) :
    P * φ P * (1 - P) = 0 ∧ (1 - P) * φ P * P = 0 := by
  have htri := proj_triple_skewLie_eq hP hsurj hsscp
  have h1PP : (1 - P) * P = 0 := one_sub_mul_self hP
  have hQ : IsStarProjection (1 - P) := isStarProjection_one_sub hP
  have hQ0 : 1 - P ≠ 0 := one_sub_ne_zero_of_ne_one hP1
  have hS12 : P * φ P * (1 - P) = 0 := by
    have hstar0 : (1 - P) * star (φ P) * P = 0 := by
      refine eq_zero_of_forall_mul_mul_eq_zero_left hP0 fun r ↦ ?_
      have h0 := (htri (P * r * (1 - P))).1
      have hkill : P * (φ P * (P * r * (1 - P))) * P = 0 := by
        calc
          P * (φ P * (P * r * (1 - P))) * P
              = P * φ P * P * r * ((1 - P) * P) := by simp only [mul_assoc]
          _ = 0 := by rw [h1PP, mul_zero]
      have hsub : P * r * ((1 - P) * star (φ P) * P) =
          -(P * skewLie (φ P) (P * r * (1 - P)) * P) := by
        conv_rhs => rw [skewLie_def, mul_sub P, sub_mul, hkill, zero_sub, neg_neg]
        simp only [mul_assoc]
        rw [← mul_assoc P P, hP.isIdempotentElem.eq]
      rw [hsub, h0, neg_zero]
    have hs := congrArg star hstar0
    rw [star_zero, star_mul, star_mul, hP.isSelfAdjoint.star_eq, hQ.isSelfAdjoint.star_eq,
      star_star, ← mul_assoc] at hs
    exact hs
  have hS21 : (1 - P) * φ P * P = 0 := by
    refine eq_zero_of_forall_mul_mul_eq_zero_right hQ0 fun r ↦ ?_
    have h0 := (htri (P * r * (1 - P))).2
    have hkill : (1 - P) * ((P * r * (1 - P)) * star (φ P)) * (1 - P) = 0 := by
      calc
        (1 - P) * ((P * r * (1 - P)) * star (φ P)) * (1 - P)
            = ((1 - P) * P) * r * (1 - P) * star (φ P) * (1 - P) := by simp only [mul_assoc]
        _ = 0 := by rw [h1PP, zero_mul, zero_mul, zero_mul, zero_mul]
    have hsub : ((1 - P) * φ P * P) * r * (1 - P) =
        (1 - P) * skewLie (φ P) (P * r * (1 - P)) * (1 - P) := by
      conv_rhs => rw [skewLie_def, mul_sub (1 - P), sub_mul, hkill, sub_zero]
      simp only [mul_assoc, hQ.isIdempotentElem.eq]
    rw [hsub, h0]
  exact ⟨hS12, hS21⟩

/-- Both `φ P` and `φ (1 - P)` are self-adjoint whenever `P` is a nontrivial symmetric idempotent
and `φ` is a surjective SSCP map on a prime `*`-ring. -/
theorem isSelfAdjoint_apply_proj {A : Type*} [Ring A] [IsPrimeRing A] [StarRing A] {P : A}
    (hP : IsStarProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ) :
    IsSelfAdjoint (φ P) ∧ IsSelfAdjoint (φ (1 - P)) := by
  have htri := proj_triple_skewLie_eq hP hsurj hsscp
  have hQ : IsStarProjection (1 - P) := isStarProjection_one_sub hP
  have hQ0 : 1 - P ≠ 0 := one_sub_ne_zero_of_ne_one hP1
  obtain ⟨hS12, hS21⟩ := proj_apply_offdiag_zero hP hP0 hP1 hsurj hsscp
  have hS11 := (proj_diag_block_of_skewLie_diag_zero hP hP0 (φ P) fun Y ↦ (htri Y).1).1
  have hS22 := (proj_diag_block_of_skewLie_diag_zero hQ hQ0 (φ P) fun Y ↦ (htri Y).2).1
  have hPsa : IsSelfAdjoint (φ P) := by
    have hdec : φ P = P * φ P * P + (1 - P) * φ P * (1 - P) := by
      have hpd := peirce_decomp P (φ P)
      rw [hS12, hS21, add_zero, add_zero] at hpd
      exact hpd
    rw [hdec]
    exact hS11.add hS22
  have hsum : φ P + φ (1 - P) ∈ centralSelfAdjoint A := by
    have h1 : φ 1 ∈ centralSelfAdjoint A :=
      (mem_centralSelfAdjoint_iff_apply_mem hsurj hsscp 1).mpr one_mem_centralSelfAdjoint
    have hadd : φ 1 - φ P - φ (1 - P) ∈ centralSelfAdjoint A := by
      simpa only [add_sub_cancel] using add_sub_mem_centralSelfAdjoint hsurj hsscp P (1 - P)
    have heq : φ P + φ (1 - P) = φ 1 - (φ 1 - φ P - φ (1 - P)) := by abel
    rw [heq]
    exact sub_mem_centralSelfAdjoint h1 hadd
  have hQsa : IsSelfAdjoint (φ (1 - P)) := by
    have heq : φ (1 - P) = (φ P + φ (1 - P)) - φ P := by abel
    rw [heq]
    exact (mem_centralSelfAdjoint_iff.mp hsum).2.sub hPsa
  exact ⟨hPsa, hQsa⟩

/-- Extended centroid representation of `φ P` and `φ (1 - P)`. -/
theorem exists_extendedCentroid_proj_form {A : Type*} [Ring A] [IsPrimeRing A] [StarRing A]
    {P : A} (hP : IsStarProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ) :
    ∃ α β μ : Ring.ExtendedCentroid A, α ≠ 0 ∧
      Ring.MaxLeftQuotient.coeHom (φ P) = α • Ring.MaxLeftQuotient.coeHom P + μ • 1 ∧
      Ring.MaxLeftQuotient.coeHom (φ (1 - P)) =
        α • Ring.MaxLeftQuotient.coeHom (1 - P) + β • 1 := by
  have htri := proj_triple_skewLie_eq hP hsurj hsscp
  have hQ : IsStarProjection (1 - P) := isStarProjection_one_sub hP
  have hQ0 : 1 - P ≠ 0 := one_sub_ne_zero_of_ne_one hP1
  obtain ⟨_, c₁, hc₁⟩ := proj_diag_block_of_skewLie_diag_zero hP hP0 (φ P) fun Y ↦ (htri Y).1
  obtain ⟨_, μ, hμ⟩ := proj_diag_block_of_skewLie_diag_zero hQ hQ0 (φ P) fun Y ↦ (htri Y).2
  have hPsa := (isSelfAdjoint_apply_proj hP hP0 hP1 hsurj hsscp).1
  obtain ⟨hS12, hS21⟩ := proj_apply_offdiag_zero hP hP0 hP1 hsurj hsscp
  have hdec : φ P = P * φ P * P + (1 - P) * φ P * (1 - P) := by
    have hpd := peirce_decomp P (φ P)
    rw [hS12, hS21, add_zero, add_zero] at hpd
    exact hpd
  let ι : A →+* Ring.MaxLeftQuotient A := Ring.MaxLeftQuotient.coeHom
  let α : Ring.ExtendedCentroid A := c₁ - μ
  have hιP : ι (φ P) = α • ι P + μ • (1 : Ring.MaxLeftQuotient A) := by
    calc
      ι (φ P) = ι (P * φ P * P) + ι ((1 - P) * φ P * (1 - P)) := by
        conv_lhs => rw [hdec, map_add]
      _ = c₁ • ι P + μ • ι (1 - P) := by rw [hc₁, hμ]
      _ = c₁ • ι P + μ • (1 - ι P) := by rw [map_sub, map_one]
      _ = α • ι P + μ • 1 := by
        rw [smul_sub, sub_smul]
        abel
  have hz : φ P + φ (1 - P) ∈ centralSelfAdjoint A := by
    have h1 : φ 1 ∈ centralSelfAdjoint A :=
      (mem_centralSelfAdjoint_iff_apply_mem hsurj hsscp 1).mpr one_mem_centralSelfAdjoint
    have hadd : φ 1 - φ P - φ (1 - P) ∈ centralSelfAdjoint A := by
      simpa only [add_sub_cancel] using add_sub_mem_centralSelfAdjoint hsurj hsscp P (1 - P)
    have heq : φ P + φ (1 - P) = φ 1 - (φ 1 - φ P - φ (1 - P)) := by abel
    rw [heq]
    exact sub_mem_centralSelfAdjoint h1 hadd
  let cz : Ring.ExtendedCentroid A :=
    Ring.ExtendedCentroid.centerHom
      ⟨φ P + φ (1 - P), Subring.mem_center_iff.mpr fun g ↦
        ((mem_centralSelfAdjoint_iff.mp hz).1.comm g).symm⟩
  have hcz : cz • (1 : Ring.MaxLeftQuotient A) = ι (φ P + φ (1 - P)) := by
    rw [Ring.ExtendedCentroid.smul_def, Ring.ExtendedCentroid.centerHom_apply_val, mul_one]
  let β : Ring.ExtendedCentroid A := cz - α - μ
  have hιQ : ι (φ (1 - P)) = α • ι (1 - P) + β • (1 : Ring.MaxLeftQuotient A) := by
    calc
      ι (φ (1 - P)) = ι (φ P + φ (1 - P)) - ι (φ P) := by rw [map_add, add_sub_cancel_left]
      _ = cz • (1 : Ring.MaxLeftQuotient A) - (α • ι P + μ • 1) := by rw [hcz, hιP]
      _ = α • (1 - ι P) + (cz - α - μ) • (1 : Ring.MaxLeftQuotient A) := by
        simp only [smul_sub, sub_smul]
        abel
      _ = α • ι (1 - P) + β • 1 := by rw [map_sub, map_one]
  have hα : α ≠ 0 := by
    intro hα0
    have hcentQ : ι (φ P) ∈ Set.center (Ring.MaxLeftQuotient A) := by
      rw [hιP, hα0, zero_smul, zero_add, Ring.ExtendedCentroid.smul_def, mul_one]
      exact μ.mem_center
    have hcentA : φ P ∈ Set.center A :=
      Ring.MaxLeftQuotient.mem_center_of_coeHom_mem_center hcentQ
    have hP_csa : P ∈ centralSelfAdjoint A :=
      (mem_centralSelfAdjoint_iff_apply_mem hsurj hsscp P).mp
        (mem_centralSelfAdjoint_iff.mpr ⟨hcentA, hPsa⟩)
    have hkill : ∀ r : A, P * r * (1 - P) = 0 := fun r ↦ by
      rw [(mem_centralSelfAdjoint_iff.mp hP_csa).1.comm r, mul_assoc, mul_one_sub_self hP,
        mul_zero]
    exact ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2
      P (1 - P) hkill).elim hP0 hQ0
  exact ⟨α, β, μ, hα, hιP, hιQ⟩

private lemma coeHom_skewLie_proj_eq {A : Type*} [Ring A] [StarRing A] {φ : A → A} {P : A}
    (hPsa : IsSelfAdjoint (φ P)) {α μ : Ring.ExtendedCentroid A}
    (hφP : Ring.MaxLeftQuotient.coeHom (φ P) = α • Ring.MaxLeftQuotient.coeHom P + μ • 1)
    (S : A) :
    Ring.MaxLeftQuotient.coeHom (skewLie (φ P) S) =
      α • Ring.MaxLeftQuotient.coeHom (P * S * (1 - P) - (1 - P) * S * P) := by
  let ι : A →+* Ring.MaxLeftQuotient A := Ring.MaxLeftQuotient.coeHom
  have hdiff : P * S - S * P = P * S * (1 - P) - (1 - P) * S * P := by
    simp only [mul_sub, sub_mul, mul_one, one_mul]
    abel
  have hcomm_mu : μ • (1 : Ring.MaxLeftQuotient A) * ι S =
      ι S * (μ • (1 : Ring.MaxLeftQuotient A)) := by
    rw [Ring.ExtendedCentroid.smul_def, mul_one]
    exact (μ.mem_center.comm (ι S)).eq
  calc
    ι (skewLie (φ P) S) = ι (φ P) * ι S - ι S * ι (φ P) := by
      rw [skewLie_def, hPsa.star_eq, map_sub, map_mul, map_mul]
    _ = (α • ι P + μ • 1) * ι S - ι S * (α • ι P + μ • 1) := by rw [hφP]
    _ = (α • (ι P * ι S) + μ • (1 : Ring.MaxLeftQuotient A) * ι S) -
          (α • (ι S * ι P) + ι S * (μ • (1 : Ring.MaxLeftQuotient A))) := by
      rw [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    _ = α • (ι P * ι S - ι S * ι P) := by
      rw [hcomm_mu, smul_sub]
      abel
    _ = α • ι (P * S - S * P) := by rw [← map_mul, ← map_mul, ← map_sub]
    _ = α • ι (P * S * (1 - P) - (1 - P) * S * P) := by rw [hdiff]

/-- Off-diagonal Peirce action (`P A (1 - P)`) of a surjective SSCP map. -/
theorem apply_mem_peirceBlock_proj_one_sub {A : Type*} [Ring A] [IsPrimeRing A] [StarRing A]
    {P : A} (hP : IsStarProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ)
    {α μ : Ring.ExtendedCentroid A} (hα : α ≠ 0)
    (hφP : Ring.MaxLeftQuotient.coeHom (φ P) = α • Ring.MaxLeftQuotient.coeHom P + μ • 1)
    {a₁₂ : A} (ha : a₁₂ ∈ peirceBlock P (1 - P)) :
    φ a₁₂ ∈ peirceBlock P (1 - P) ∧
      Ring.MaxLeftQuotient.coeHom (φ a₁₂) = α⁻¹ • Ring.MaxLeftQuotient.coeHom a₁₂ := by
  have hs := isStrongSkewCommPreserving_iff.mp hsscp
  have hQ : IsStarProjection (1 - P) := isStarProjection_one_sub hP
  have hQ0 : 1 - P ≠ 0 := one_sub_ne_zero_of_ne_one hP1
  have h1PP : (1 - P) * P = 0 := one_sub_mul_self hP
  have haL : P * a₁₂ = a₁₂ := left_mul_of_mem_peirceBlock hP.isIdempotentElem ha
  have ha0L : (1 - P) * a₁₂ = 0 := mul_left_eq_zero_of_mem_peirceBlock h1PP ha
  have ha0R : a₁₂ * P = 0 := mul_right_eq_zero_of_mem_peirceBlock h1PP ha
  have hPa : skewLie P a₁₂ = a₁₂ := by
    rw [skewLie_def, hP.isSelfAdjoint.star_eq, haL, ha0R, sub_zero]
  have hPsa := (isSelfAdjoint_apply_proj hP hP0 hP1 hsurj hsscp).1
  let ι : A →+* Ring.MaxLeftQuotient A := Ring.MaxLeftQuotient.coeHom
  let S := φ a₁₂
  have hskew : α • ι (P * S * (1 - P) - (1 - P) * S * P) = ι a₁₂ := by
    rw [← coeHom_skewLie_proj_eq hPsa hφP S, hs P a₁₂, hPa]
  have hS21_coe : α • ι (-((1 - P) * S * P)) = 0 := by
    have hm := congrArg (fun x ↦ ι (1 - P) * x * ι P) hskew
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← map_mul] at hm
    have hR0 : (1 - P) * a₁₂ * P = 0 := by rw [ha0L, zero_mul]
    have hL0 : (1 - P) * (P * S * (1 - P) - (1 - P) * S * P) * P = -((1 - P) * S * P) := by
      have h1 : (1 - P) * (P * S * (1 - P)) * P = 0 := by
        simp only [← mul_assoc, h1PP, zero_mul]
      have h2 : (1 - P) * ((1 - P) * S * P) * P = (1 - P) * S * P := by
        calc
          (1 - P) * ((1 - P) * S * P) * P
              = ((1 - P) * (1 - P)) * S * (P * P) := by simp only [mul_assoc]
          _ = (1 - P) * S * P := by rw [hQ.isIdempotentElem.eq, hP.isIdempotentElem.eq]
      calc
        (1 - P) * (P * S * (1 - P) - (1 - P) * S * P) * P
            = (1 - P) * (P * S * (1 - P)) * P - (1 - P) * ((1 - P) * S * P) * P := by
          rw [mul_sub (1 - P), sub_mul]
        _ = -((1 - P) * S * P) := by rw [h1, h2, zero_sub]
    rw [hL0, hR0, map_zero] at hm
    exact hm
  have hS21 : (1 - P) * S * P = 0 := by
    have h1 := congrArg (α⁻¹ • ·) hS21_coe
    rw [smul_smul, inv_mul_cancel₀ hα, one_smul, smul_zero, map_neg, neg_eq_zero] at h1
    exact Ring.MaxLeftQuotient.coeHom_injective (by simpa only [map_zero] using h1)
  have hS12_coe : ι (P * S * (1 - P)) = α⁻¹ • ι a₁₂ := by
    rw [hS21, sub_zero] at hskew
    have h1 := congrArg (α⁻¹ • ·) hskew
    rwa [smul_smul, inv_mul_cancel₀ hα, one_smul] at h1
  have hS11 : P * S * P = 0 := by
    refine eq_zero_of_forall_mul_mul_eq_zero_left hQ0 fun X ↦ ?_
    obtain ⟨T, hT⟩ := hsurj ((1 - P) * X * P)
    have hB_mem : (1 - P) * X * P ∈ peirceBlock (1 - P) P :=
      mul_mem_peirceBlock hQ.isIdempotentElem hP.isIdempotentElem X
    have hBstar : star ((1 - P) * X * P) ∈ peirceBlock P (1 - P) :=
      peirceBlock_star_mem hQ.isSelfAdjoint hP.isSelfAdjoint hB_mem
    have hBstarP : star ((1 - P) * X * P) * P = 0 :=
      mul_right_eq_zero_of_mem_peirceBlock h1PP hBstar
    have heq := congrArg (fun z ↦ (1 - P) * z * P) (hs T a₁₂)
    rw [hT] at heq
    have hLHS : (1 - P) * skewLie ((1 - P) * X * P) S * P = (1 - P) * X * (P * S * P) := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h2 : (1 - P) * (S * star ((1 - P) * X * P)) * P = 0 := by
        calc
          (1 - P) * (S * star ((1 - P) * X * P)) * P
              = (1 - P) * S * (star ((1 - P) * X * P) * P) := by simp only [mul_assoc]
          _ = 0 := by rw [hBstarP, mul_zero]
      rw [h2, sub_zero]
      calc
        (1 - P) * (((1 - P) * X * P) * S) * P
            = ((1 - P) * (1 - P)) * X * P * S * P := by simp only [mul_assoc]
        _ = (1 - P) * X * (P * S * P) := by
          rw [hQ.isIdempotentElem.eq]; simp only [mul_assoc]
    have hRHS : (1 - P) * skewLie T a₁₂ * P = 0 := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h1 : (1 - P) * (T * a₁₂) * P = 0 := by
        calc
          (1 - P) * (T * a₁₂) * P = (1 - P) * T * (a₁₂ * P) := by simp only [mul_assoc]
          _ = 0 := by rw [ha0R, mul_zero]
      have h2 : (1 - P) * (a₁₂ * star T) * P = 0 := by
        calc
          (1 - P) * (a₁₂ * star T) * P = ((1 - P) * a₁₂) * star T * P := by simp only [mul_assoc]
          _ = 0 := by rw [ha0L, zero_mul, zero_mul]
      rw [h1, h2, sub_zero]
    rw [hLHS, hRHS] at heq
    exact heq
  have hS22 : (1 - P) * S * (1 - P) = 0 := by
    refine eq_zero_of_forall_mul_mul_eq_zero_right hP0 fun Y ↦ ?_
    obtain ⟨T, hT⟩ := hsurj (P * star Y * (1 - P))
    have heq := congrArg (fun z ↦ (1 - P) * z * P) (hs T a₁₂)
    rw [hT] at heq
    have hBstar : star (P * star Y * (1 - P)) = (1 - P) * Y * P := by
      rw [star_mul, star_mul, hQ.isSelfAdjoint.star_eq, hP.isSelfAdjoint.star_eq, star_star,
        mul_assoc]
    have hLHS : (1 - P) * skewLie (P * star Y * (1 - P)) S * P =
        -((1 - P) * S * (1 - P) * Y * P) := by
      rw [skewLie_def, mul_sub, sub_mul, hBstar]
      have h1 : (1 - P) * ((P * star Y * (1 - P)) * S) * P = 0 := by
        calc
          (1 - P) * ((P * star Y * (1 - P)) * S) * P
              = ((1 - P) * P) * star Y * (1 - P) * S * P := by simp only [mul_assoc]
          _ = 0 := by rw [h1PP, zero_mul, zero_mul, zero_mul, zero_mul]
      rw [h1, zero_sub]
      congr 1
      calc
        (1 - P) * (S * ((1 - P) * Y * P)) * P
            = (1 - P) * S * (1 - P) * Y * (P * P) := by simp only [mul_assoc]
        _ = (1 - P) * S * (1 - P) * Y * P := by rw [hP.isIdempotentElem.eq]
    have hRHS : (1 - P) * skewLie T a₁₂ * P = 0 := by
      rw [skewLie_def, mul_sub, sub_mul]
      have h1 : (1 - P) * (T * a₁₂) * P = 0 := by
        calc
          (1 - P) * (T * a₁₂) * P = (1 - P) * T * (a₁₂ * P) := by simp only [mul_assoc]
          _ = 0 := by rw [ha0R, mul_zero]
      have h2 : (1 - P) * (a₁₂ * star T) * P = 0 := by
        calc
          (1 - P) * (a₁₂ * star T) * P = ((1 - P) * a₁₂) * star T * P := by simp only [mul_assoc]
          _ = 0 := by rw [ha0L, zero_mul, zero_mul]
      rw [h1, h2, sub_zero]
    rw [hLHS, hRHS] at heq
    exact neg_eq_zero.mp heq
  have hS_eq : S = P * S * (1 - P) := by
    have hpd := peirce_decomp P S
    rw [hS11, hS21, hS22, zero_add, add_zero, add_zero] at hpd
    exact hpd
  refine ⟨?_, ?_⟩
  · change S ∈ peirceBlock P (1 - P)
    rw [hS_eq]
    exact mul_mem_peirceBlock hP.isIdempotentElem hQ.isIdempotentElem S
  · change ι S = α⁻¹ • ι a₁₂
    rw [hS_eq]
    exact hS12_coe

/-- Off-diagonal Peirce action (`(1 - P) A P`) of a surjective SSCP map. -/
theorem apply_mem_peirceBlock_one_sub_proj {A : Type*} [Ring A] [IsPrimeRing A] [StarRing A]
    {P : A} (hP : IsStarProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ)
    {α β : Ring.ExtendedCentroid A} (hα : α ≠ 0)
    (hφQ : Ring.MaxLeftQuotient.coeHom (φ (1 - P)) =
      α • Ring.MaxLeftQuotient.coeHom (1 - P) + β • 1)
    {a₂₁ : A} (ha : a₂₁ ∈ peirceBlock (1 - P) P) :
    φ a₂₁ ∈ peirceBlock (1 - P) P ∧
      Ring.MaxLeftQuotient.coeHom (φ a₂₁) = α⁻¹ • Ring.MaxLeftQuotient.coeHom a₂₁ := by
  have hQ : IsStarProjection (1 - P) := isStarProjection_one_sub hP
  have hQ0 : 1 - P ≠ 0 := one_sub_ne_zero_of_ne_one hP1
  have hQ1 : 1 - P ≠ 1 := one_sub_ne_one_of_ne_zero hP0
  have hsub : 1 - (1 - P) = P := sub_sub_cancel 1 P
  have ha' : a₂₁ ∈ peirceBlock (1 - P) (1 - (1 - P)) := by
    rwa [hsub]
  have hres := apply_mem_peirceBlock_proj_one_sub hQ hQ0 hQ1 hsurj hsscp hα hφQ ha'
  rwa [hsub] at hres

/-- Diagonal Peirce action (`P A P`) of a surjective SSCP map. -/
theorem apply_mem_peirceBlock_proj_proj {A : Type*} [Ring A] [IsPrimeRing A] [StarRing A] {P : A}
    (hP : IsStarProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ)
    {α β μ : Ring.ExtendedCentroid A} (hα : α ≠ 0)
    (hφP : Ring.MaxLeftQuotient.coeHom (φ P) = α • Ring.MaxLeftQuotient.coeHom P + μ • 1)
    (hφQ : Ring.MaxLeftQuotient.coeHom (φ (1 - P)) =
      α • Ring.MaxLeftQuotient.coeHom (1 - P) + β • 1)
    {a₁₁ : A} (ha : a₁₁ ∈ peirceBlock P P) :
    φ a₁₁ ∈ peirceBlock P P ∧
      Ring.MaxLeftQuotient.coeHom (φ a₁₁) = α • Ring.MaxLeftQuotient.coeHom a₁₁ := by
  have hs := isStrongSkewCommPreserving_iff.mp hsscp
  have hQ : IsStarProjection (1 - P) := isStarProjection_one_sub hP
  have hQ0 : 1 - P ≠ 0 := one_sub_ne_zero_of_ne_one hP1
  have hP1P : P * (1 - P) = 0 := mul_one_sub_self hP
  have h1PP : (1 - P) * P = 0 := one_sub_mul_self hP
  have haL : P * a₁₁ = a₁₁ := left_mul_of_mem_peirceBlock hP.isIdempotentElem ha
  have haR : a₁₁ * P = a₁₁ := right_mul_of_mem_peirceBlock hP.isIdempotentElem ha
  have hPsa := (isSelfAdjoint_apply_proj hP hP0 hP1 hsurj hsscp).1
  let ι : A →+* Ring.MaxLeftQuotient A := Ring.MaxLeftQuotient.coeHom
  let S := φ a₁₁
  have hPa0 : skewLie P a₁₁ = 0 := by
    rw [skewLie_def, hP.isSelfAdjoint.star_eq, haL, haR, sub_self]
  have hskew : α • ι (P * S * (1 - P) - (1 - P) * S * P) = 0 := by
    rw [← coeHom_skewLie_proj_eq hPsa hφP S, hs P a₁₁, hPa0, map_zero]
  have hdiff0 : P * S * (1 - P) - (1 - P) * S * P = 0 := by
    have h1 := congrArg (α⁻¹ • ·) hskew
    rw [smul_smul, inv_mul_cancel₀ hα, one_smul, smul_zero] at h1
    exact Ring.MaxLeftQuotient.coeHom_injective (by simpa only [map_zero] using h1)
  have hS12 : P * S * (1 - P) = 0 := by
    have hm := congrArg (P * ·) hdiff0
    rw [mul_sub, mul_zero] at hm
    have h1 : P * (P * S * (1 - P)) = P * S * (1 - P) := by
      simp only [← mul_assoc, hP.isIdempotentElem.eq]
    have h2 : P * ((1 - P) * S * P) = 0 := by
      simp only [← mul_assoc, hP1P, zero_mul]
    rwa [h1, h2, sub_zero] at hm
  have hS21 : (1 - P) * S * P = 0 := by
    have h1 := sub_eq_zero.mp hdiff0
    rw [hS12] at h1
    exact h1.symm
  have hS22 : (1 - P) * S * (1 - P) = 0 := by
    refine eq_zero_of_forall_mul_mul_eq_zero_left hP0 fun X ↦ ?_
    let B₁₂ := P * X * (1 - P)
    have hB12_mem : B₁₂ ∈ peirceBlock P (1 - P) :=
      mul_mem_peirceBlock hP.isIdempotentElem hQ.isIdempotentElem X
    obtain ⟨hφB_mem, hφB_coe⟩ :=
      apply_mem_peirceBlock_proj_one_sub hP hP0 hP1 hsurj hsscp hα hφP hB12_mem
    have hBstar : star B₁₂ ∈ peirceBlock (1 - P) P :=
      peirceBlock_star_mem hP.isSelfAdjoint hQ.isSelfAdjoint hB12_mem
    have hφBstar : star (φ B₁₂) ∈ peirceBlock (1 - P) P :=
      peirceBlock_star_mem hP.isSelfAdjoint hQ.isSelfAdjoint hφB_mem
    have hBa0 : skewLie B₁₂ a₁₁ = 0 := by
      have h1 : B₁₂ * a₁₁ = 0 := by
        calc
          B₁₂ * a₁₁ = (B₁₂ * (1 - P)) * (P * a₁₁) := by
            rw [right_mul_of_mem_peirceBlock hQ.isIdempotentElem hB12_mem, haL]
          _ = B₁₂ * ((1 - P) * P) * a₁₁ := by simp only [mul_assoc]
          _ = 0 := by rw [h1PP, mul_zero, zero_mul]
      have h2 : a₁₁ * star B₁₂ = 0 := by
        calc
          a₁₁ * star B₁₂ = (a₁₁ * P) * ((1 - P) * star B₁₂) := by
            rw [haR, left_mul_of_mem_peirceBlock hQ.isIdempotentElem hBstar]
          _ = a₁₁ * (P * (1 - P)) * star B₁₂ := by simp only [mul_assoc]
          _ = 0 := by rw [hP1P, mul_zero, zero_mul]
      rw [skewLie_def, h1, h2, sub_zero]
    have hφBa0 : φ B₁₂ * S - S * star (φ B₁₂) = 0 := by
      rw [← skewLie_def, hs B₁₂ a₁₁, hBa0]
    have hm := congrArg (· * (1 - P)) hφBa0
    rw [sub_mul, zero_mul] at hm
    have hkill : (S * star (φ B₁₂)) * (1 - P) = 0 := by
      rw [mul_assoc, mul_right_eq_zero_of_mem_peirceBlock hP1P hφBstar, mul_zero]
    rw [hkill, sub_zero] at hm
    have hSQ : S * (1 - P) = (1 - P) * S * (1 - P) := by
      have hpd := peirce_decomp P S
      rw [hS12, hS21, add_zero, add_zero] at hpd
      conv_lhs => rw [hpd]
      rw [add_mul, mul_assoc (P * S) P (1 - P), hP1P, mul_zero, zero_add,
        mul_assoc ((1 - P) * S), hQ.isIdempotentElem.eq]
    rw [mul_assoc, hSQ] at hm
    have hι0 := congrArg ι hm
    rw [map_mul, map_zero, hφB_coe, Algebra.smul_mul_assoc] at hι0
    have hι1 := congrArg (α • ·) hι0
    rw [smul_smul, mul_inv_cancel₀ hα, one_smul, smul_zero, ← map_mul] at hι1
    have hB_S22 : B₁₂ * ((1 - P) * S * (1 - P)) = 0 :=
      Ring.MaxLeftQuotient.coeHom_injective (by simpa only [map_zero] using hι1)
    calc
      P * X * ((1 - P) * S * (1 - P))
          = P * X * (((1 - P) * (1 - P)) * S * (1 - P)) := by rw [hQ.isIdempotentElem.eq]
      _ = B₁₂ * ((1 - P) * S * (1 - P)) := by simp only [B₁₂, mul_assoc]
      _ = 0 := hB_S22
  have hS_eq : S = P * S * P := by
    have hpd := peirce_decomp P S
    rw [hS12, hS21, hS22, add_zero, add_zero, add_zero] at hpd
    exact hpd
  have hS_coe : ι S = α • ι a₁₁ := by
    have hdiff_coe : ι S - α • ι a₁₁ = 0 := by
      refine Ring.MaxLeftQuotient.eq_zero_of_forall_coeHom_mul_coeHom_mul_eq_zero hQ0 fun X ↦ ?_
      let B₂₁ := (1 - P) * X * P
      have hB21_mem : B₂₁ ∈ peirceBlock (1 - P) P :=
        mul_mem_peirceBlock hQ.isIdempotentElem hP.isIdempotentElem X
      obtain ⟨hφB_mem, hφB_coe⟩ :=
        apply_mem_peirceBlock_one_sub_proj hP hP0 hP1 hsurj hsscp hα hφQ hB21_mem
      have hBstar : star B₂₁ ∈ peirceBlock P (1 - P) :=
        peirceBlock_star_mem hQ.isSelfAdjoint hP.isSelfAdjoint hB21_mem
      have hφBstar : star (φ B₂₁) ∈ peirceBlock P (1 - P) :=
        peirceBlock_star_mem hQ.isSelfAdjoint hP.isSelfAdjoint hφB_mem
      have heq := congrArg (· * P) (hs B₂₁ a₁₁)
      simp only [skewLie_def, sub_mul] at heq
      have hk1 : (S * star (φ B₂₁)) * P = 0 := by
        rw [mul_assoc, mul_right_eq_zero_of_mem_peirceBlock h1PP hφBstar, mul_zero]
      have hk2 : (a₁₁ * star B₂₁) * P = 0 := by
        rw [mul_assoc, mul_right_eq_zero_of_mem_peirceBlock h1PP hBstar, mul_zero]
      have hSP : S * P = S := by
        conv_lhs => rw [hS_eq, mul_assoc, hP.isIdempotentElem.eq]
        exact hS_eq.symm
      rw [hk1, hk2, sub_zero, sub_zero, mul_assoc (φ B₂₁) S P, hSP,
        mul_assoc B₂₁ a₁₁ P, haR] at heq
      have hιeq := congrArg ι heq
      rw [map_mul, map_mul, hφB_coe, Algebra.smul_mul_assoc] at hιeq
      have hι_mul := congrArg (α • ·) hιeq
      rw [smul_smul, mul_inv_cancel₀ hα, one_smul, ← Algebra.mul_smul_comm] at hι_mul
      have hB21_eq : ι B₂₁ * (ι S - α • ι a₁₁) = 0 := by
        rw [mul_sub, hι_mul, sub_self]
      have hPS : P * S = S := by
        conv_lhs => rw [hS_eq, ← mul_assoc, ← mul_assoc, hP.isIdempotentElem.eq]
        exact hS_eq.symm
      calc
        ι (1 - P) * ι X * (ι S - α • ι a₁₁)
            = ι (1 - P) * ι X * (ι (P * S) - α • ι (P * a₁₁)) := by rw [hPS, haL]
        _ = ι (1 - P) * ι X * (ι P * (ι S - α • ι a₁₁)) := by
          rw [map_mul, map_mul, ← Algebra.mul_smul_comm, ← mul_sub]
        _ = (ι (1 - P) * ι X * ι P) * (ι S - α • ι a₁₁) := by simp only [mul_assoc]
        _ = ι B₂₁ * (ι S - α • ι a₁₁) := by rw [← map_mul, ← map_mul]
        _ = 0 := hB21_eq
    exact sub_eq_zero.mp hdiff_coe
  refine ⟨?_, hS_coe⟩
  change S ∈ peirceBlock P P
  rw [hS_eq]
  exact mul_mem_peirceBlock hP.isIdempotentElem hP.isIdempotentElem S

/-- Diagonal Peirce action (`(1 - P) A (1 - P)`) of a surjective SSCP map. -/
theorem apply_mem_peirceBlock_one_sub_one_sub {A : Type*} [Ring A] [IsPrimeRing A] [StarRing A]
    {P : A} (hP : IsStarProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ)
    {α β μ : Ring.ExtendedCentroid A} (hα : α ≠ 0)
    (hφP : Ring.MaxLeftQuotient.coeHom (φ P) = α • Ring.MaxLeftQuotient.coeHom P + μ • 1)
    (hφQ : Ring.MaxLeftQuotient.coeHom (φ (1 - P)) =
      α • Ring.MaxLeftQuotient.coeHom (1 - P) + β • 1)
    {a₂₂ : A} (ha : a₂₂ ∈ peirceBlock (1 - P) (1 - P)) :
    φ a₂₂ ∈ peirceBlock (1 - P) (1 - P) ∧
      Ring.MaxLeftQuotient.coeHom (φ a₂₂) = α • Ring.MaxLeftQuotient.coeHom a₂₂ := by
  have hQ : IsStarProjection (1 - P) := isStarProjection_one_sub hP
  have hQ0 : 1 - P ≠ 0 := one_sub_ne_zero_of_ne_one hP1
  have hQ1 : 1 - P ≠ 1 := one_sub_ne_one_of_ne_zero hP0
  have hsub : 1 - (1 - P) = P := sub_sub_cancel 1 P
  have hφP' : Ring.MaxLeftQuotient.coeHom (φ (1 - (1 - P))) =
      α • Ring.MaxLeftQuotient.coeHom (1 - (1 - P)) + μ • 1 := by
    simpa only [hsub] using hφP
  exact apply_mem_peirceBlock_proj_proj hQ hQ0 hQ1 hsurj hsscp hα hφQ hφP' ha

/-- The extended-centroid scalar `α` satisfies `α = α⁻¹`, `α ^ 2 = 1`, and `α = 1 ∨ α = -1`. -/
theorem extendedCentroid_proj_scalar_sq_eq_one {A : Type*} [Ring A] [IsPrimeRing A] [StarRing A]
    {P : A} (hP : IsStarProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ)
    {α β μ : Ring.ExtendedCentroid A} (hα : α ≠ 0)
    (hφP : Ring.MaxLeftQuotient.coeHom (φ P) = α • Ring.MaxLeftQuotient.coeHom P + μ • 1)
    (hφQ : Ring.MaxLeftQuotient.coeHom (φ (1 - P)) =
      α • Ring.MaxLeftQuotient.coeHom (1 - P) + β • 1) :
    α = α⁻¹ ∧ α ^ 2 = 1 ∧ (α = 1 ∨ α = -1) := by
  have hs := isStrongSkewCommPreserving_iff.mp hsscp
  have hQ : IsStarProjection (1 - P) := isStarProjection_one_sub hP
  have hQ0 : 1 - P ≠ 0 := one_sub_ne_zero_of_ne_one hP1
  have hP1P : P * (1 - P) = 0 := mul_one_sub_self hP
  let ι : A →+* Ring.MaxLeftQuotient A := Ring.MaxLeftQuotient.coeHom
  have hmul : ∀ X Y : A, (α⁻¹ * α⁻¹ - 1) • (ι (P * X * (1 - P) * Y * P)) = 0 := fun X Y ↦ by
    let a₁₂ := P * X * (1 - P)
    let a₂₁ := (1 - P) * Y * P
    have h12 : a₁₂ ∈ peirceBlock P (1 - P) :=
      mul_mem_peirceBlock hP.isIdempotentElem hQ.isIdempotentElem X
    have h21 : a₂₁ ∈ peirceBlock (1 - P) P :=
      mul_mem_peirceBlock hQ.isIdempotentElem hP.isIdempotentElem Y
    obtain ⟨hφ12_mem, hφ12_coe⟩ :=
      apply_mem_peirceBlock_proj_one_sub hP hP0 hP1 hsurj hsscp hα hφP h12
    obtain ⟨hφ21_mem, hφ21_coe⟩ :=
      apply_mem_peirceBlock_one_sub_proj hP hP0 hP1 hsurj hsscp hα hφQ h21
    have heq := congrArg (P * ·) (hs a₁₂ a₂₁)
    simp only [skewLie_def, mul_sub] at heq
    have hkill1 : P * (φ a₂₁ * star (φ a₁₂)) = 0 := by
      rw [← mul_assoc, mul_left_eq_zero_of_mem_peirceBlock hP1P hφ21_mem, zero_mul]
    have hkill2 : P * (a₂₁ * star a₁₂) = 0 := by
      rw [← mul_assoc, mul_left_eq_zero_of_mem_peirceBlock hP1P h21, zero_mul]
    rw [hkill1, hkill2, sub_zero, sub_zero,
      ← mul_assoc P (φ a₁₂), left_mul_of_mem_peirceBlock hP.isIdempotentElem hφ12_mem,
      ← mul_assoc P a₁₂, left_mul_of_mem_peirceBlock hP.isIdempotentElem h12] at heq
    have hιeq := congrArg ι heq
    rw [map_mul, map_mul, hφ12_coe, hφ21_coe, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      smul_smul] at hιeq
    have hprod : a₁₂ * a₂₁ = P * X * (1 - P) * Y * P := by
      calc
        a₁₂ * a₂₁ = P * X * ((1 - P) * (1 - P)) * Y * P := by simp only [a₁₂, a₂₁, mul_assoc]
        _ = P * X * (1 - P) * Y * P := by rw [hQ.isIdempotentElem.eq]
    rw [← map_mul, hprod] at hιeq
    rw [sub_smul, one_smul, hιeq, sub_self]
  have hinv_sq : α⁻¹ * α⁻¹ = 1 := by
    by_contra hne
    have hzero1 : ∀ X Y : A, (P * X * (1 - P)) * Y * P = 0 := fun X Y ↦ by
      have h0 := congrArg ((α⁻¹ * α⁻¹ - 1)⁻¹ • ·) (hmul X Y)
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul, smul_zero] at h0
      exact Ring.MaxLeftQuotient.coeHom_injective (by simpa only [map_zero, mul_assoc] using h0)
    have hzero2 : ∀ X : A, P * X * (1 - P) = 0 := fun X ↦
      eq_zero_of_forall_mul_mul_eq_zero_right hP0 (hzero1 X)
    exact ((isPrimeRing_iff_forall_mul_mul_eq_zero.mp inferInstance).2 P (1 - P) hzero2).elim
      hP0 hQ0
  have hsq : α ^ 2 = 1 := by
    calc
      α ^ 2 = (α * α) * (α⁻¹ * α⁻¹) := by rw [hinv_sq, mul_one, sq]
      _ = (α * α⁻¹) * (α * α⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hα, mul_one]
  have hinv_eq : α = α⁻¹ := by
    calc
      α = α * (α * α⁻¹) := by rw [mul_inv_cancel₀ hα, mul_one]
      _ = α ^ 2 * α⁻¹ := by ring
      _ = α⁻¹ := by rw [hsq, one_mul]
  exact ⟨hinv_eq, hsq, sq_eq_one_iff.mp hsq⟩

end PeirceCalculations

section MainTheorems

/-- Characterization of surjective SSCP maps on unital prime `*`-rings possessing a nontrivial
symmetric idempotent. -/
theorem exists_map_centralSelfAdjoint_of_sscp {A : Type*} [Ring A] [IsPrimeRing A] [StarRing A]
    {P : A} (hP : IsStarProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ) :
    ∃ f : A → A, (∀ a : A, f a ∈ centralSelfAdjoint A) ∧
      ((∀ a : A, φ a = a + f a) ∨ (∀ a : A, φ a = -a + f a)) := by
  obtain ⟨α, β, μ, hα, hφP, hφQ⟩ :=
    exists_extendedCentroid_proj_form hP hP0 hP1 hsurj hsscp
  obtain ⟨hinv, _, hpm⟩ :=
    extendedCentroid_proj_scalar_sq_eq_one hP hP0 hP1 hsurj hsscp hα hφP hφQ
  have hQ : IsStarProjection (1 - P) := isStarProjection_one_sub hP
  have hdecomp : ∀ a : A,
      φ a - (φ (P * a * P) + φ (P * a * (1 - P)) + φ ((1 - P) * a * P) +
        φ ((1 - P) * a * (1 - P))) ∈ centralSelfAdjoint A := fun a ↦ by
    let a₁₁ := P * a * P
    let a₁₂ := P * a * (1 - P)
    let a₂₁ := (1 - P) * a * P
    let a₂₂ := (1 - P) * a * (1 - P)
    have hsum : a = a₁₁ + a₁₂ + a₂₁ + a₂₂ := peirce_decomp P a
    have h1 := add_sub_mem_centralSelfAdjoint hsurj hsscp (a₁₁ + a₁₂ + a₂₁) a₂₂
    have h2 := add_sub_mem_centralSelfAdjoint hsurj hsscp (a₁₁ + a₁₂) a₂₁
    have h3 := add_sub_mem_centralSelfAdjoint hsurj hsscp a₁₁ a₁₂
    have heq : φ a - (φ a₁₁ + φ a₁₂ + φ a₂₁ + φ a₂₂) =
        (φ (a₁₁ + a₁₂ + a₂₁ + a₂₂) - φ (a₁₁ + a₁₂ + a₂₁) - φ a₂₂) +
        ((φ (a₁₁ + a₁₂ + a₂₁) - φ (a₁₁ + a₁₂) - φ a₂₁) +
        (φ (a₁₁ + a₁₂) - φ a₁₁ - φ a₁₂)) := by
      rw [← hsum]
      abel
    rw [heq]
    exact add_mem_centralSelfAdjoint h1 (add_mem_centralSelfAdjoint h2 h3)
  have hblock : ∀ a : A,
      (α = 1 → φ (P * a * P) + φ (P * a * (1 - P)) + φ ((1 - P) * a * P) +
        φ ((1 - P) * a * (1 - P)) = a) ∧
      (α = -1 → φ (P * a * P) + φ (P * a * (1 - P)) + φ ((1 - P) * a * P) +
        φ ((1 - P) * a * (1 - P)) = -a) := fun a ↦ by
    have h11 := (apply_mem_peirceBlock_proj_proj hP hP0 hP1 hsurj hsscp hα hφP hφQ
      (mul_mem_peirceBlock hP.isIdempotentElem hP.isIdempotentElem a)).2
    have h12 := (apply_mem_peirceBlock_proj_one_sub hP hP0 hP1 hsurj hsscp hα hφP
      (mul_mem_peirceBlock hP.isIdempotentElem hQ.isIdempotentElem a)).2
    have h21 := (apply_mem_peirceBlock_one_sub_proj hP hP0 hP1 hsurj hsscp hα hφQ
      (mul_mem_peirceBlock hQ.isIdempotentElem hP.isIdempotentElem a)).2
    have h22 := (apply_mem_peirceBlock_one_sub_one_sub hP hP0 hP1 hsurj hsscp hα hφP hφQ
      (mul_mem_peirceBlock hQ.isIdempotentElem hQ.isIdempotentElem a)).2
    rw [← hinv] at h12 h21
    constructor
    · intro h1
      rw [h1, one_smul] at h11 h12 h21 h22
      rw [Ring.MaxLeftQuotient.coeHom_inj.mp h11, Ring.MaxLeftQuotient.coeHom_inj.mp h12,
        Ring.MaxLeftQuotient.coeHom_inj.mp h21, Ring.MaxLeftQuotient.coeHom_inj.mp h22,
        ← peirce_decomp P a]
    · intro hm1
      rw [hm1, neg_one_smul, ← map_neg] at h11 h12 h21 h22
      rw [Ring.MaxLeftQuotient.coeHom_inj.mp h11, Ring.MaxLeftQuotient.coeHom_inj.mp h12,
        Ring.MaxLeftQuotient.coeHom_inj.mp h21, Ring.MaxLeftQuotient.coeHom_inj.mp h22]
      conv_rhs => rw [peirce_decomp P a]
      abel
  rcases hpm with rfl | rfl
  · refine ⟨fun a ↦ φ a - a, fun a ↦ ?_, Or.inl fun a ↦ ?_⟩
    · simpa only [(hblock a).1 rfl] using hdecomp a
    · dsimp only
      rw [add_comm, sub_add_cancel]
  · refine ⟨fun a ↦ φ a + a, fun a ↦ ?_, Or.inr fun a ↦ ?_⟩
    · have h0 := hdecomp a
      rw [(hblock a).2 rfl, sub_neg_eq_add] at h0
      exact h0
    · dsimp only
      rw [add_comm (φ a) a, neg_add_cancel_left]

/-- Central-valued additive-perturbation form of the prime `*`-ring characterization. -/
theorem exists_map_center_of_sscp {A : Type*} [Ring A] [IsPrimeRing A] [StarRing A] {P : A}
    (hP : IsStarProjection P) (hP0 : P ≠ 0) (hP1 : P ≠ 1) {φ : A → A}
    (hsurj : Function.Surjective φ) (hsscp : IsStrongSkewCommPreserving φ) :
    ∃ f : A → A, (∀ a : A, f a ∈ Set.center A) ∧
      ((∀ a : A, φ a = a + f a) ∨ (∀ a : A, φ a = -a + f a)) := by
  obtain ⟨f, hf, hcases⟩ := exists_map_centralSelfAdjoint_of_sscp hP hP0 hP1 hsurj hsscp
  exact ⟨f, fun a ↦ (mem_centralSelfAdjoint_iff.mp (hf a)).1, hcases⟩

/-- Either `φ = id` or `φ = -id` is unconditionally strong skew commutativity preserving on any
`*`-ring. -/
theorem isStrongSkewCommPreserving_of_eq_or_neg {A : Type*} [NonUnitalNonAssocRing A]
    [StarRing A] {φ : A → A} (h : (∀ a : A, φ a = a) ∨ (∀ a : A, φ a = -a)) :
    IsStrongSkewCommPreserving φ := by
  rw [isStrongSkewCommPreserving_iff]
  rcases h with hid | hneg <;> intro a b
  · rw [hid a, hid b]
  · rw [hneg a, hneg b, skewLie_def, skewLie_def, star_neg]
    simp only [neg_mul, mul_neg, neg_neg]

private lemma mul_sub_star_eq_zero_of_add_centralSelfAdjoint {A : Type*} [Ring A] [StarRing A]
    {φ f : A → A} (hsscp : IsStrongSkewCommPreserving φ)
    (hf : ∀ x : A, f x ∈ centralSelfAdjoint A)
    (hφ : (∀ x : A, φ x = x + f x) ∨ (∀ x : A, φ x = -x + f x)) (a b : A) :
    f b * (a - star a) = 0 := by
  have h1 := isStrongSkewCommPreserving_iff.mp hsscp a b
  have hfa_m := mem_centralSelfAdjoint_iff.mp (hf a)
  have hfb_m := mem_centralSelfAdjoint_iff.mp (hf b)
  have hfa_sa : star (f a) = f a := hfa_m.2.star_eq
  have hfa_c : f a * b = b * f a := (hfa_m.1.comm b).eq
  have hfb_c : f b * a = a * f b := (hfb_m.1.comm a).eq
  have hff_c : f a * f b = f b * f a := (hfa_m.1.comm (f b)).eq
  rcases hφ with hpos | hneg
  · rw [hpos a, hpos b, skewLie_def, skewLie_def, star_add, hfa_sa] at h1
    have hdiff : f b * (a - star a) =
        ((a + f a) * (b + f b) - (b + f b) * (star a + f a)) - (a * b - b * star a) := by
      simp only [add_mul, mul_add, mul_sub]
      rw [hfa_c, ← hfb_c, hff_c]
      abel
    rw [hdiff, h1, sub_self]
  · rw [hneg a, hneg b, skewLie_def, skewLie_def, star_add, star_neg, hfa_sa] at h1
    have hdiff : -(f b * (a - star a)) =
        ((-a + f a) * (-b + f b) - (-b + f b) * (-star a + f a)) - (a * b - b * star a) := by
      simp only [add_mul, mul_add, neg_mul, mul_neg, mul_sub]
      rw [hfa_c, ← hfb_c, hff_c]
      abel
    rw [h1, sub_self] at hdiff
    exact neg_eq_zero.mp hdiff

/-- Characterization of surjective SSCP maps on unital prime `*`-algebras with a nontrivial
symmetric idempotent and second-kind involution (valid in all characteristics). -/
theorem isStrongSkewCommPreserving_iff_of_isSecondKindOver {𝔽 A : Type*} [Field 𝔽] [Ring A]
    [IsPrimeRing A] [StarRing A] [Algebra 𝔽 A] {P : A} (hP : IsStarProjection P)
    (hP0 : P ≠ 0) (hP1 : P ≠ 1) (h2nd : IsSecondKindOver 𝔽 A) {φ : A → A}
    (hsurj : Function.Surjective φ) :
    IsStrongSkewCommPreserving φ ↔ (∀ a : A, φ a = a) ∨ (∀ a : A, φ a = -a) := by
  refine ⟨fun hsscp ↦ ?_, isStrongSkewCommPreserving_of_eq_or_neg⟩
  obtain ⟨f, hf_mem, hcases⟩ :=
    exists_map_centralSelfAdjoint_of_sscp hP hP0 hP1 hsurj hsscp
  obtain ⟨a, ha_center, ha_ne⟩ := IsSecondKindOver.exists_mem_center_sub_star_ne_zero h2nd
  have hf0 : ∀ b : A, f b = 0 := fun b ↦
    (PaperLib.IsPrimeRing.eq_zero_or_eq_zero_of_mul_mem_center_eq_zero ha_center
      (mul_sub_star_eq_zero_of_add_centralSelfAdjoint hsscp hf_mem hcases a b)).resolve_right
      ha_ne
  rcases hcases with hpos | hneg
  · exact Or.inl fun x ↦ by rw [hpos x, hf0 x, add_zero]
  · exact Or.inr fun x ↦ by rw [hneg x, hf0 x, add_zero]

private lemma complex_sscp_eq_or_neg {ψ : ℂ → ℂ} (hψ : IsStrongSkewCommPreserving ψ) :
    (∀ z : ℂ, ψ z = z) ∨ (∀ z : ℂ, ψ z = -z) := by
  have hs := isStrongSkewCommPreserving_iff.mp hψ
  have hmul : ∀ a b : ℂ, ψ b * (ψ a - star (ψ a)) = b * (a - star a) := fun a b ↦ by
    have h := hs a b
    rw [skewLie_def, skewLie_def] at h
    calc
      ψ b * (ψ a - star (ψ a)) = ψ a * ψ b - ψ b * star (ψ a) := by ring
      _ = a * b - b * star a := h
      _ = b * (a - star a) := by ring
  let w : ℂ := ψ Complex.I - star (ψ Complex.I)
  have hw_star : star w = -w := by
    simp only [w, star_sub, star_star]
    abel
  have hw_re : w.re = 0 := by
    have hre := congrArg Complex.re hw_star
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  let β : ℝ := w.im / 2
  have hw_eq : w = (β : ℂ) * (2 * Complex.I) := by
    apply Complex.ext
    · simp only [hw_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
      ring
    · simp only [β, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im]
      ring
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  have hI_diff : Complex.I - star Complex.I = 2 * Complex.I := by
    simp only [Complex.star_def, Complex.conj_I]
    ring
  have hβ0 : β ≠ 0 := by
    intro h0
    have h1 := hmul Complex.I 1
    rw [hI_diff, one_mul] at h1
    change ψ 1 * w = 2 * Complex.I at h1
    rw [hw_eq, h0, Complex.ofReal_zero, zero_mul, mul_zero] at h1
    exact h2I h1.symm
  have hψ_eq : ∀ b : ℂ, ψ b = ((β⁻¹ : ℝ) : ℂ) * b := fun b ↦ by
    have hb := hmul Complex.I b
    rw [hI_diff] at hb
    change ψ b * w = b * (2 * Complex.I) at hb
    rw [hw_eq, ← mul_assoc] at hb
    have hcancel : ψ b * (β : ℂ) = b := mul_right_cancel₀ h2I hb
    calc
      ψ b = (ψ b * (β : ℂ)) * ((β⁻¹ : ℝ) : ℂ) := by
        rw [mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hβ0, Complex.ofReal_one, mul_one]
      _ = ((β⁻¹ : ℝ) : ℂ) * b := by rw [hcancel, mul_comm]
  have hγ_sq : (((β⁻¹ : ℝ) : ℂ)) ^ 2 = 1 := by
    have h1 := hmul Complex.I 1
    rw [hψ_eq 1, hψ_eq Complex.I, hI_diff, mul_one, one_mul, star_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I] at h1
    have h1' : (((β⁻¹ : ℝ) : ℂ) ^ 2) * (2 * Complex.I) = 1 * (2 * Complex.I) := by
      calc
        (((β⁻¹ : ℝ) : ℂ) ^ 2) * (2 * Complex.I)
            = ((β⁻¹ : ℝ) : ℂ) * (((β⁻¹ : ℝ) : ℂ) * Complex.I -
                (-Complex.I) * ((β⁻¹ : ℝ) : ℂ)) := by ring
        _ = 1 * (2 * Complex.I) := by simpa only [one_mul] using h1
    exact mul_right_cancel₀ h2I h1'
  rcases sq_eq_one_iff.mp hγ_sq with hpos | hneg
  · exact Or.inl fun z ↦ by rw [hψ_eq z, hpos, one_mul]
  · exact Or.inr fun z ↦ by rw [hψ_eq z, hneg, neg_one_mul]

/-- Characterization of surjective SSCP maps on factor von Neumann algebras, covering degenerate,
one-dimensional, and higher-dimensional factors uniformly. -/
theorem isStrongSkewCommPreserving_iff_of_isFactor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H) (hM : M.IsFactor)
    {φ : M → M} (hsurj : Function.Surjective φ) :
    IsStrongSkewCommPreserving φ ↔ (∀ a : M, φ a = a) ∨ (∀ a : M, φ a = -a) := by
  refine ⟨fun hsscp ↦ ?_, isStrongSkewCommPreserving_of_eq_or_neg⟩
  obtain hH | hH := subsingleton_or_nontrivial H
  · have : Subsingleton M := ⟨fun u v ↦ Subtype.ext (ContinuousLinearMap.ext fun x ↦
      Subsingleton.elim _ _)⟩
    exact Or.inl fun a ↦ Subsingleton.elim _ _
  · have hM_one : (1 : M) ≠ 0 := by
      intro h10
      obtain ⟨v, hv⟩ := exists_ne (0 : H)
      have hv0 := DFunLike.congr_fun (congrArg Subtype.val h10) v
      exact hv (by simpa using hv0)
    have hprime : IsPrimeRing M := VonNeumannAlgebra.isPrimeRing_of_isFactor hM
    have hrr0 : CStarAlgebra.HasRealRankZero M := VonNeumannAlgebra.hasRealRankZero M
    have h2nd : IsSecondKindOver ℂ M := by
      rw [isSecondKindOver_iff]
      refine ⟨Complex.I, fun hstar ↦ ?_⟩
      rw [star_smul, Complex.star_def, Complex.conj_I, star_one, neg_smul] at hstar
      have h2I : (2 * Complex.I) • (1 : M) = 0 := by
        rw [two_mul, add_smul]
        exact eq_neg_iff_add_eq_zero.mp hstar.symm
      rcases smul_eq_zero.mp h2I with h0 | h10
      · have him := congrArg Complex.im h0
        simp at him
      · exact hM_one h10
    by_cases hdim : (⊥ : Subalgebra ℂ M) = ⊤
    · have halg_inj : Function.Injective (algebraMap ℂ M) := by
        intro z₁ z₂ h
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← sub_eq_zero,
          ← sub_smul] at h
        exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hM_one)
      have halg_surj : Function.Surjective (algebraMap ℂ M) := fun x ↦ by
        have hx : x ∈ (⊥ : Subalgebra ℂ M) := by
          rw [hdim]
          exact Algebra.mem_top
        exact Algebra.mem_bot.mp hx
      have halg_star : ∀ z : ℂ, star (algebraMap ℂ M z) = algebraMap ℂ M (star z) := fun z ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one]
      let ψ : ℂ → ℂ := fun z ↦ Classical.choose (halg_surj (φ (algebraMap ℂ M z)))
      have hψ_spec : ∀ z : ℂ, algebraMap ℂ M (ψ z) = φ (algebraMap ℂ M z) :=
        fun z ↦ Classical.choose_spec (halg_surj (φ (algebraMap ℂ M z)))
      have hψ_sscp : IsStrongSkewCommPreserving ψ := isStrongSkewCommPreserving_iff.mpr fun a b ↦
        halg_inj <| by
          have hs := isStrongSkewCommPreserving_iff.mp hsscp (algebraMap ℂ M a)
            (algebraMap ℂ M b)
          calc
            algebraMap ℂ M (skewLie (ψ a) (ψ b))
                = algebraMap ℂ M (ψ a) * algebraMap ℂ M (ψ b) -
                    algebraMap ℂ M (ψ b) * algebraMap ℂ M (star (ψ a)) := by
              rw [skewLie_def, map_sub, map_mul, map_mul]
            _ = skewLie (φ (algebraMap ℂ M a)) (φ (algebraMap ℂ M b)) := by
              rw [← halg_star, hψ_spec a, hψ_spec b, skewLie_def]
            _ = skewLie (algebraMap ℂ M a) (algebraMap ℂ M b) := hs
            _ = algebraMap ℂ M (skewLie a b) := by
              rw [skewLie_def, skewLie_def, map_sub, map_mul, map_mul, halg_star]
      rcases complex_sscp_eq_or_neg hψ_sscp with hpos | hneg
      · left
        intro x
        obtain ⟨z, rfl⟩ := halg_surj x
        rw [← hψ_spec z, hpos z]
      · right
        intro x
        obtain ⟨z, rfl⟩ := halg_surj x
        rw [← hψ_spec z, hneg z, map_neg]
    · obtain ⟨P, hP, hP0, hP1⟩ :=
        CStarAlgebra.HasRealRankZero.exists_nontrivial_isStarProjection hrr0 hdim
      exact (isStrongSkewCommPreserving_iff_of_isSecondKindOver hP hP0 hP1 h2nd hsurj).mp hsscp

end MainTheorems

section Witnesses

/-- Positive witness for the prime-ring and second-kind characterizations on
`Matrix (Fin 2) (Fin 2) ℂ`: `Matrix.single 0 0 (1 : ℂ)` is a nontrivial symmetric idempotent,
the conjugate-transpose involution is of the second kind over `ℂ`, and negation is surjective and
strong skew commutativity preserving. -/
theorem matrix_complex_two_witness :
    IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsSecondKindOver ℂ (Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsStarProjection (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) ∧
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ≠ 0 ∧
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ≠ 1 ∧
      Function.Surjective (fun x : Matrix (Fin 2) (Fin 2) ℂ ↦ -x) ∧
      IsStrongSkewCommPreserving (fun x : Matrix (Fin 2) (Fin 2) ℂ ↦ -x) := by
  have hsimple : IsSimpleRing ℂ := DivisionRing.isSimpleRing ℂ
  have hprime : IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ) := matrix_isPrimeRing_iff.mpr inferInstance
  have h2nd : IsSecondKindOver ℂ (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [isSecondKindOver_iff]
    refine ⟨Complex.I, fun h ↦ ?_⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp only [Matrix.star_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.star_def, Complex.conj_I] at h00
    have him := congrArg Complex.im h00
    rw [Complex.neg_im, Complex.I_im] at him
    norm_num at him
  have hP : IsStarProjection (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) := by
    refine ⟨by rw [IsIdempotentElem, Matrix.single_mul_single_same, mul_one], ?_⟩
    change star (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) =
      Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  have hP0 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h0
    simp at h00
  have hP1 : Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ≠ 1 := fun h1 ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h1
    simp at h11
  exact ⟨hprime, h2nd, hP, hP0, hP1, neg_surjective,
    isStrongSkewCommPreserving_of_eq_or_neg (Or.inr fun _ ↦ rfl)⟩

private noncomputable def coordProjZero :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) (0 : Fin 2)).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).toContinuousLinearMap).smulRight
    (PiLp.single 2 (0 : Fin 2) (1 : ℂ))

/-- Positive witness for the factor characterization on
`⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))` (the non-scalar factor case): it is a factor
with `(⊥ : Subalgebra ℂ _) ≠ ⊤`, and any surjective SSCP map on it is `± id`. -/
theorem top_euclideanSpace_two_factor_witness :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsFactor ∧
      (⊥ : Subalgebra ℂ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ≠ ⊤ ∧
      Function.Surjective (fun x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ↦ -x) ∧
      IsStrongSkewCommPreserving
        (fun x : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) ↦ -x) ∧
      ∀ (φ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →
          (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))),
        Function.Surjective φ → IsStrongSkewCommPreserving φ →
        (∀ x, φ x = x) ∨ (∀ x, φ x = -x) := by
  have hfac : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsFactor :=
    VonNeumannAlgebra.isFactor_top
  have hdim : (⊥ : Subalgebra ℂ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ≠ ⊤ := by
    intro htop
    let e₀ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
      ⟨coordProjZero, VonNeumannAlgebra.mem_top⟩
    have he₀ : e₀ ∈ (⊥ : Subalgebra ℂ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) := by
      rw [htop]
      exact Algebra.mem_top
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp he₀
    have hc' : c • (1 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) = e₀ := hc
    have hv0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0)
      (DFunLike.congr_fun (congrArg Subtype.val hc') (PiLp.single 2 0 (1 : ℂ)))
    have hv1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1)
      (DFunLike.congr_fun (congrArg Subtype.val hc') (PiLp.single 2 1 (1 : ℂ)))
    have hv0' : c = 1 := by
      simpa [e₀, coordProjZero] using hv0
    have hv1' : c = 0 := by
      simpa [e₀, coordProjZero] using hv1
    exact one_ne_zero (hv0'.symm.trans hv1')
  exact ⟨hfac, hdim, neg_surjective,
    isStrongSkewCommPreserving_of_eq_or_neg (Or.inr fun _ ↦ rfl),
    fun φ hsurj hsscp ↦
      (isStrongSkewCommPreserving_iff_of_isFactor _ hfac hsurj).mp hsscp⟩

/-- Positive witness for the one-dimensional factor case on `⊤ : VonNeumannAlgebra ℂ`: it is a
factor with `(⊥ : Subalgebra ℂ _) = ⊤`, and any surjective SSCP map on it is `± id`. -/
theorem top_complex_one_dim_factor_witness :
    (⊤ : VonNeumannAlgebra ℂ).IsFactor ∧
      (⊥ : Subalgebra ℂ (⊤ : VonNeumannAlgebra ℂ)) = ⊤ ∧
      ∀ (φ : (⊤ : VonNeumannAlgebra ℂ) → (⊤ : VonNeumannAlgebra ℂ)),
        Function.Surjective φ → IsStrongSkewCommPreserving φ →
        (∀ x, φ x = x) ∨ (∀ x, φ x = -x) := by
  have hfac : (⊤ : VonNeumannAlgebra ℂ).IsFactor := VonNeumannAlgebra.isFactor_top
  have hdim : (⊥ : Subalgebra ℂ (⊤ : VonNeumannAlgebra ℂ)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Algebra.mem_bot]
    refine ⟨(x : ℂ →L[ℂ] ℂ) 1, Subtype.ext (ContinuousLinearMap.ext fun z ↦ ?_)⟩
    calc
      ((algebraMap ℂ (⊤ : VonNeumannAlgebra ℂ) ((x : ℂ →L[ℂ] ℂ) 1) :
          (⊤ : VonNeumannAlgebra ℂ)) : ℂ →L[ℂ] ℂ) z
          = z * ((x : ℂ →L[ℂ] ℂ) 1) := by
        simp [Algebra.algebraMap_eq_smul_one, mul_comm]
      _ = (x : ℂ →L[ℂ] ℂ) (z • 1) := by
        rw [map_smul, smul_eq_mul]
      _ = (x : ℂ →L[ℂ] ℂ) z := by simp [smul_eq_mul]
  exact ⟨hfac, hdim, fun φ hsurj hsscp ↦
    (isStrongSkewCommPreserving_iff_of_isFactor _ hfac hsurj).mp hsscp⟩

/-- Sharpness witness: primeness (`IsPrimeRing`) cannot be omitted from the prime-ring and
second-kind characterizations. On `M₂(ℂ) × M₂(ℂ)`, the involution is of the second kind over `ℂ`
and nontrivial symmetric idempotents exist, yet `φ (X, Y) = (X, -Y)` is surjective and SSCP
without having the form `± id + f` for any central `f`. -/
theorem not_sscp_form_of_prod_matrix_complex :
    let φ : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →
        Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ := fun p ↦ (p.1, -p.2)
    ¬ IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsSecondKindOver ℂ (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsStarProjection ((1 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 1 ∧
      Function.Surjective φ ∧
      IsStrongSkewCommPreserving φ ∧
      ¬ ∃ f : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ →
          Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ,
        (∀ a, f a ∈ Set.center (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)) ∧
        ((∀ a, φ a = a + f a) ∨ (∀ a, φ a = -a + f a)) := by
  intro φ
  have hnotprime : ¬ IsPrimeRing (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) := by
    intro hprime
    have h0 :=
      ((isPrimeRing_iff_forall_mul_mul_eq_zero
        (R := Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ)).mp hprime).2
        (1, 0) (0, 1) fun r ↦ Prod.ext (by simp) (by simp)
    rcases h0 with h1 | h2
    · exact one_ne_zero (congrArg Prod.fst h1)
    · exact one_ne_zero (congrArg Prod.snd h2)
  have h2nd : IsSecondKindOver ℂ (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [isSecondKindOver_iff]
    refine ⟨Complex.I, fun h ↦ ?_⟩
    have h00 : -Complex.I = Complex.I := by
      simpa using congrArg
        (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦ p.1 0 0) h
    have him : (-1 : ℝ) = 1 := by simpa using congrArg Complex.im h00
    norm_num at him
  have hP : IsStarProjection ((1 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    ⟨Prod.ext (by simp) (by simp), Prod.ext (by simp) (by simp)⟩
  have hP0 : ((1 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 :=
    fun h ↦ one_ne_zero (congrArg Prod.fst h)
  have hP1 : ((1 : Matrix (Fin 2) (Fin 2) ℂ), (0 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 1 :=
    fun h ↦ zero_ne_one (congrArg Prod.snd h)
  have hsurj : Function.Surjective φ := fun p ↦ ⟨(p.1, -p.2), by simp [φ]⟩
  have hsscp : IsStrongSkewCommPreserving φ := isStrongSkewCommPreserving_iff.mpr fun a b ↦
    Prod.ext (by simp [φ]) (by simp [φ])
  refine ⟨hnotprime, h2nd, hP, hP0, hP1, hsurj, hsscp, ?_⟩
  rintro ⟨f, hf_center, hpos | hneg⟩
  · let e₀₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (1 : Fin 2) 1
    let e₁₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (1 : Fin 2) (0 : Fin 2) 1
    have hfa := hpos (0, e₀₁)
    have hsub : f (0, e₀₁) = φ (0, e₀₁) - (0, e₀₁) := eq_sub_of_add_eq' hfa.symm
    have hcomm := ((hf_center (0, e₀₁)).comm (0, e₁₀)).eq
    rw [hsub] at hcomm
    have h00 := congrArg
      (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦ p.2 0 0) hcomm
    have he1 : e₀₁ * e₁₀ = Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
      simp [e₀₁, e₁₀, Matrix.single_mul_single_same]
    have he2 : e₁₀ * e₀₁ = Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
      simp [e₀₁, e₁₀, Matrix.single_mul_single_same]
    simp [φ, sub_mul, mul_sub, he1, he2] at h00
    norm_num at h00
  · let e₀₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (0 : Fin 2) (1 : Fin 2) 1
    let e₁₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single (1 : Fin 2) (0 : Fin 2) 1
    have hfa := hneg (e₀₁, 0)
    have hsub : f (e₀₁, 0) = φ (e₀₁, 0) + (e₀₁, 0) := by
      rw [hfa]
      abel
    have hcomm := ((hf_center (e₀₁, 0)).comm (e₁₀, 0)).eq
    rw [hsub] at hcomm
    have h00 := congrArg
      (fun p : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ ↦ p.1 0 0) hcomm
    have he1 : e₀₁ * e₁₀ = Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) := by
      simp [e₀₁, e₁₀, Matrix.single_mul_single_same]
    have he2 : e₁₀ * e₀₁ = Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℂ) := by
      simp [e₀₁, e₁₀, Matrix.single_mul_single_same]
    simp [φ, add_mul, mul_add, he1, he2] at h00

/-- Sharpness witness: on `ℝ` (a prime `*`-algebra over `ℝ` with first-kind trivial involution
and no nontrivial idempotents), `x ↦ x + 1` is surjective and SSCP, yet not of the form `± id`. -/
theorem not_eq_or_neg_of_real_shift :
    IsPrimeRing ℝ ∧
      IsFirstKindOver ℝ ℝ ∧
      (∀ P : ℝ, IsStarProjection P → P = 0 ∨ P = 1) ∧
      Function.Surjective (fun x : ℝ ↦ x + 1) ∧
      IsStrongSkewCommPreserving (fun x : ℝ ↦ x + 1) ∧
      ¬ ((∀ x : ℝ, x + 1 = x) ∨ (∀ x : ℝ, x + 1 = -x)) := by
  refine ⟨Ring.isPrimeRing_real, isFirstKindOver_iff.mpr fun c ↦ by simp,
    fun P hP ↦ IsIdempotentElem.iff_eq_zero_or_one.mp hP.isIdempotentElem,
    fun y ↦ ⟨y - 1, sub_add_cancel y 1⟩,
    isStrongSkewCommPreserving_iff.mpr fun a b ↦ by simp; ring, ?_⟩
  rintro (h1 | h2)
  · have := h1 0; norm_num at this
  · have := h2 0; norm_num at this

end Witnesses

end Papers.arxiv_1204_1841

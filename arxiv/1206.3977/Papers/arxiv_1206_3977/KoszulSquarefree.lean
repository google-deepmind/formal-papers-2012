module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorin Popescu, "Upper bounds of depth of
   monomial ideals", arXiv:1206.3977, https://arxiv.org/abs/1206.3977v1. Public domain dedication
   under CC Public Domain (https://creativecommons.org/licenses/publicdomain/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.RingTheory.KoszulComplex.Multigraded
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Squarefree Koszul Maps and the Exactness Lemma

Formalization of the degree-`(1, …, 1)` multigraded Koszul subcomplex on squarefree monomial ideal
factors `I / (I ∩ J)` in `S = K[x_1, …, x_n]`, its identification with the finite-dimensional
`K`-linear maps `koszulSquarefreeMap K I J m` between squarefree monomial slices, and the
characteristic-independent Koszul exactness and rank criteria of Lemma `key`, for Dorin Popescu,
*Upper bounds of depth of monomial ideals*, `arXiv:1206.3977v1`
(`https://arxiv.org/abs/1206.3977v1`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_1206_3977`.

- **Multidegree `(1, …, 1)` and coefficients**: `oneMultigrade` (`_def`, `_apply`,
  `oneMultigrade_sub_finsetExpInt`), `complPowersetCard` (`val_complPowersetCard`,
  `complPowersetCard_inj`), and `idealFactorCoeff` (`_mk`, `_mk_squarefreeMonomial`).
- **Squarefree Koszul equivalence and differential**: `koszulSquarefreeEquiv` (`_apply`,
  `_symm_apply`), `koszulSquarefreeEntry` (`_def`, `_mem_sign`, `_eq_zero_of_not_subset`), and
  `koszulSquarefreeMap` (`_def`, `_apply`).
- **Intertwining and vanishing**: `koszulModulePieceCast`,
  `koszulSquarefreeEquiv_koszulSquarefreeMap`, `koszulSquarefreeEquiv_comp_koszulSquarefreeMap`,
  `koszulSquarefreeMap_comp_eq_zero`, and `koszulSquarefreeMap_eq_zero_of_isGeneratedInDegreeGe`.
- **Lemma `\label{key}`**: `koszulSquarefreeSpaceCast`,
  `koszulSquarefree_exact_succ_of_lt_depth`, `koszulSquarefree_exact_of_lt_depth`,
  `squarefreeDiffCount_eq_finrank_add_of_lt_depth`, and `mvPolyGradedDepth_le_of_finrank_add_lt`.

## Source correspondence

- `main.tex` (`arXiv:1206.3977v1`), lines 242–263 and `\label{key}`,
  in `namespace Papers.arxiv_1206_3977`:
  `oneMultigrade`, `complPowersetCard`, `idealFactorCoeff`, `koszulSquarefreeEquiv`,
  `koszulSquarefreeEntry`, `koszulSquarefreeMap`, `koszulSquarefreeEquiv_koszulSquarefreeMap`,
  `koszulSquarefreeMap_comp_eq_zero`, `koszulSquarefreeMap_eq_zero_of_isGeneratedInDegreeGe`,
  `koszulSquarefree_exact_succ_of_lt_depth`, `koszulSquarefree_exact_of_lt_depth`,
  `squarefreeDiffCount_eq_finrank_add_of_lt_depth`, `mvPolyGradedDepth_le_of_finrank_add_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_1206_3977

universe u

open CategoryTheory MvPolynomial TauCeti
open scoped TensorProduct

/-! ### 1. Multidegree `(1, …, 1)`, Complements, and Ideal-Factor Coefficients -/

section MultigradeAndCoeff

/-- The all-ones multidegree `(1, …, 1) : Fin n →₀ ℤ`. -/
noncomputable def oneMultigrade (n : ℕ) : Fin n →₀ ℤ :=
  finsetExpInt (Finset.univ : Finset (Fin n))

/-- Definitional unfolding of `oneMultigrade`. -/
lemma oneMultigrade_def (n : ℕ) :
    oneMultigrade n = finsetExpInt (Finset.univ : Finset (Fin n)) := by rfl

/-- Coordinatewise evaluation of `oneMultigrade n`. -/
@[simp, grind =]
theorem oneMultigrade_apply (n : ℕ) (k : Fin n) : oneMultigrade n k = 1 := by
  simp [oneMultigrade_def]

/-- Subtracting `finsetExpInt s` from `oneMultigrade n` gives
`finsetExpInt (Finset.univ \ s)`. -/
theorem oneMultigrade_sub_finsetExpInt {n : ℕ} (s : Finset (Fin n)) :
    oneMultigrade n - finsetExpInt s = finsetExpInt (Finset.univ \ s) := by
  rw [oneMultigrade_def, finsetExpInt_sdiff (Finset.subset_univ s)]

/-- The complement `Finset.univ \ A` of an `m`-element subset `A : Finset (Fin n)` as a member
of `Set.powersetCard (Fin n) (n - m)`. -/
def complPowersetCard {n m : ℕ} (A : Finset (Fin n)) (hA : A.card = m) :
    Set.powersetCard (Fin n) (n - m) :=
  Set.powersetCard.ofCard (s := Finset.univ \ A) (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      hA])

/-- Underlying `Finset (Fin n)` of `complPowersetCard A hA`. -/
@[simp, grind =]
theorem val_complPowersetCard {n m : ℕ} (A : Finset (Fin n)) (hA : A.card = m) :
    (complPowersetCard A hA).val = Finset.univ \ A := by rfl

/-- `complPowersetCard` is injective on `m`-element subsets of `Fin n`. -/
theorem complPowersetCard_inj {n m : ℕ} {A B : Finset (Fin n)} (hA : A.card = m)
    (hB : B.card = m) :
    complPowersetCard A hA = complPowersetCard B hB ↔ A = B := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext (by subst h; rfl)⟩
  have hval : (complPowersetCard A hA).val = (complPowersetCard B hB).val :=
    congrArg Subtype.val h
  simp only [val_complPowersetCard] at hval
  have hcompl := congrArg (fun s : Finset (Fin n) ↦ Finset.univ \ s) hval
  simpa [Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using hcompl

/-- `K`-linear coefficient functional on `idealFactor I J` extracting the coefficient at
`finsetExp A` whenever `J` is a monomial ideal not containing `squarefreeMonomial K A`. -/
noncomputable def idealFactorCoeff {K : Type u} [CommRing K] {σ : Type*}
    {I J : Ideal (MvPolynomial σ K)} (hJ : IsMonomialIdeal J) (A : Finset σ)
    (hAJ : squarefreeMonomial K A ∉ J) :
    idealFactor I J →ₗ[K] K :=
  let ISub : Submodule (MvPolynomial σ K) (MvPolynomial σ K) := I
  let JSub : Submodule (MvPolynomial σ K) (MvPolynomial σ K) := J
  let f : ↥ISub →ₗ[K] K :=
    { toFun := fun p ↦ p.1.coeff (finsetExp A)
      map_add' := fun p q ↦ by simp
      map_smul' := fun c p ↦ by simp }
  Submodule.liftQ ((Submodule.comap ISub.subtype JSub).restrictScalars K) f fun p hp ↦ by
    rw [LinearMap.mem_ker]
    by_contra hc
    have hsupp : finsetExp A ∈ p.1.support := mem_support_iff.mpr hc
    have hpJ : p.1 ∈ J := Submodule.mem_comap.mp hp
    have hmon : monomial (finsetExp A) (1 : K) ∈ J := hJ.mem_iff.mp hpJ _ hsupp
    rw [← squarefreeMonomial_eq_monomial_finsetExp] at hmon
    exact hAJ hmon

/-- Evaluation of `idealFactorCoeff` on a quotient class `Submodule.Quotient.mk ⟨p, hp⟩`. -/
@[simp, grind =]
theorem idealFactorCoeff_mk {K : Type u} [CommRing K] {σ : Type*}
    {I J : Ideal (MvPolynomial σ K)} (hJ : IsMonomialIdeal J) (A : Finset σ)
    (hAJ : squarefreeMonomial K A ∉ J) {p : MvPolynomial σ K} (hp : p ∈ I) :
    idealFactorCoeff hJ A hAJ (Submodule.Quotient.mk ⟨p, hp⟩) = p.coeff (finsetExp A) := by rfl

/-- `idealFactorCoeff` sends the class of `squarefreeMonomial K A` to `1`. -/
theorem idealFactorCoeff_mk_squarefreeMonomial {K : Type u} [CommRing K] {σ : Type*}
    {I J : Ideal (MvPolynomial σ K)} (hJ : IsMonomialIdeal J) (A : Finset σ)
    (hAJ : squarefreeMonomial K A ∉ J) (hAI : squarefreeMonomial K A ∈ I) :
    idealFactorCoeff hJ A hAJ (Submodule.Quotient.mk ⟨squarefreeMonomial K A, hAI⟩) = 1 := by
  classical
  rw [idealFactorCoeff_mk, squarefreeMonomial_eq_monomial_finsetExp, coeff_monomial]
  simp

end MultigradeAndCoeff

/-! ### 2. Linear Equivalence with the Multidegree-`(1, …, 1)` Koszul Piece -/

section KoszulSquarefreeEquiv

section KoszulSquarefreeAux

variable {K : Type u} [Field K] {n : ℕ}

private lemma idealFactorPiece_finsetExpInt_eq_zero
    {I J : Ideal (MvPolynomial (Fin n) K)} (hI : IsMonomialIdeal I)
    {A : Finset (Fin n)} (hnot : ¬ (squarefreeMonomial K A ∈ I ∧ squarefreeMonomial K A ∉ J))
    {y : idealFactor I J} (hy : y ∈ idealFactorMultigradedPiece K I J (finsetExpInt A)) :
    y = 0 := by
  obtain ⟨x, hxI, hxa, rfl⟩ := mem_idealFactorMultigradedPiece_iff.mp hy
  rw [finsetExpInt_def] at hxa
  have hxm := eq_monomial_of_mem_multigradedPiece hxa
  by_cases hc : x.coeff (finsetExp A) = 0
  · have hx0 : x = 0 := hxm.trans (by simp [hc])
    have hx_sub : (⟨x, hxI⟩ :
        ↥(I : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))) = 0 := Subtype.ext hx0
    rw [hx_sub, Submodule.Quotient.mk_zero]
  · have hmon : monomial (finsetExp A) (1 : K) ∈ I :=
      hI.mem_iff.mp hxI _ (mem_support_iff.mpr hc)
    rw [← squarefreeMonomial_eq_monomial_finsetExp] at hmon
    have hAJ : squarefreeMonomial K A ∈ J := by_contra fun hnotJ ↦ hnot ⟨hmon, hnotJ⟩
    have hxJ : x ∈ J := by
      rw [hxm, ← mul_one (x.coeff (finsetExp A)), ← C_mul_monomial,
        ← squarefreeMonomial_eq_monomial_finsetExp]
      exact J.mul_mem_left _ hAJ
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    exact hxJ

private lemma idealFactorPiece_finsetExpInt_eq_smul
    {I J : Ideal (MvPolynomial (Fin n) K)} (hJ : IsMonomialIdeal J)
    {A : Finset (Fin n)} (hAI : squarefreeMonomial K A ∈ I) (hAJ : squarefreeMonomial K A ∉ J)
    {y : idealFactor I J} (hy : y ∈ idealFactorMultigradedPiece K I J (finsetExpInt A)) :
    y = idealFactorCoeff hJ A hAJ y •
      (Submodule.Quotient.mk ⟨squarefreeMonomial K A, hAI⟩ : idealFactor I J) := by
  obtain ⟨x, hxI, hxa, rfl⟩ := mem_idealFactorMultigradedPiece_iff.mp hy
  rw [finsetExpInt_def] at hxa
  have hxm := eq_monomial_of_mem_multigradedPiece hxa
  rw [idealFactorCoeff_mk, ← Submodule.Quotient.mk_smul]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change x = x.coeff (finsetExp A) • squarefreeMonomial K A
  rw [Algebra.smul_def, algebraMap_eq]
  conv_lhs => rw [hxm]
  rw [squarefreeMonomial_eq_monomial_finsetExp, C_mul_monomial, mul_one]

private lemma squarefreeMonomial_mem_idealFactorMultigradedPiece
    {I J : Ideal (MvPolynomial (Fin n) K)} {A : Finset (Fin n)}
    (hAI : squarefreeMonomial K A ∈ I) :
    (Submodule.Quotient.mk ⟨squarefreeMonomial K A, hAI⟩ : idealFactor I J) ∈
      idealFactorMultigradedPiece K I J (finsetExpInt A) := by
  refine mem_idealFactorMultigradedPiece_iff.mpr ⟨squarefreeMonomial K A, hAI, ?_, rfl⟩
  rw [finsetExpInt_def, squarefreeMonomial_eq_monomial_finsetExp]
  exact monomial_mem_multigradedPiece (finsetExp A) (1 : K)

private lemma complPowersetCard_sdiff_univ {n m : ℕ} (hm : m ≤ n)
    (t : Set.powersetCard (Fin n) (n - m)) :
    complPowersetCard (Finset.univ \ t.val) (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ t.val), Finset.card_univ,
        Fintype.card_fin, t.prop]
      exact Nat.sub_sub_self hm) = t := by
  ext k; simp

end KoszulSquarefreeAux

/-- Canonical `K`-linear equivalence identifying `↥(squarefreeDiffDegFinset K I J m) → K` with
the multidegree-`(1, …, 1)` homogeneous Koszul piece
`koszulModulePiece (idealFactorMultigradedPiece K I J) (n - m) (oneMultigrade n)` for `m ≤ n`. -/
noncomputable def koszulSquarefreeEquiv (K : Type u) [Field K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K))
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    {m : ℕ} (hm : m ≤ n) :
    (↥(squarefreeDiffDegFinset K I J m) → K) ≃ₗ[K]
      koszulModulePiece (idealFactorMultigradedPiece K I J) (n - m) (oneMultigrade n) :=
  let S := MvPolynomial (Fin n) K
  let b := Pi.basisFun S (Fin n)
  let mkGen : ↥(squarefreeDiffDegFinset K I J m) → idealFactor I J := fun A ↦
    Submodule.Quotient.mk
      ⟨squarefreeMonomial K A.1, (mem_squarefreeDiffDegFinset_iff.mp A.2).2.1⟩
  let toFunAux : (↥(squarefreeDiffDegFinset K I J m) → K) →
      ⋀[S]^(n - m) (Fin n → S) ⊗[S] idealFactor I J := fun y ↦
    ∑ A : ↥(squarefreeDiffDegFinset K I J m),
      (b.exteriorPower (n - m)
        (complPowersetCard A.1 (mem_squarefreeDiffDegFinset_iff.mp A.2).1)) ⊗ₜ[S]
        (y A • mkGen A)
  have hmem : ∀ y, toFunAux y ∈
      koszulModulePiece (idealFactorMultigradedPiece K I J) (n - m) (oneMultigrade n) := by
    intro y
    rw [mem_koszulModulePiece_iff]
    intro t
    dsimp only [toFunAux]
    rw [map_sum]
    refine Submodule.sum_mem _ fun A _ ↦ ?_
    rw [koszulCoeffProj_basis_tmul]
    split_ifs with hst
    · have htval : Finset.univ \ t.val = A.1 := by
        rw [← hst, val_complPowersetCard, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
      rw [oneMultigrade_sub_finsetExpInt, htval]
      exact Submodule.smul_mem _ _
        (squarefreeMonomial_mem_idealFactorMultigradedPiece
          (mem_squarefreeDiffDegFinset_iff.mp A.2).2.1)
    · exact Submodule.zero_mem _
  { toFun := fun y ↦ ⟨toFunAux y, hmem y⟩
    map_add' := fun y₁ y₂ ↦ Subtype.ext <| by
      dsimp only [toFunAux]
      rw [Submodule.coe_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun A _ ↦ by rw [Pi.add_apply, add_smul, TensorProduct.tmul_add]
    map_smul' := fun c y ↦ Subtype.ext <| by
      dsimp only [toFunAux, RingHom.id_apply]
      rw [SetLike.val_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun A _ ↦ ?_
      rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← IsScalarTower.algebraMap_smul S c,
        TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul S c]
    invFun := fun z A ↦
      idealFactorCoeff hJ.isMonomialIdeal A.1 (mem_squarefreeDiffDegFinset_iff.mp A.2).2.2
        (koszulCoeffProj K n (idealFactor I J) (n - m)
          (complPowersetCard A.1 (mem_squarefreeDiffDegFinset_iff.mp A.2).1) z.1)
    left_inv := fun y ↦ by
      ext A
      dsimp only [toFunAux]
      rw [map_sum, Finset.sum_eq_single A]
      · rw [koszulCoeffProj_basis_tmul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          map_smul, smul_eq_mul, idealFactorCoeff_mk_squarefreeMonomial, mul_one]
      · intro B _ hBA
        have hne : complPowersetCard B.1 (mem_squarefreeDiffDegFinset_iff.mp B.2).1 ≠
            complPowersetCard A.1 (mem_squarefreeDiffDegFinset_iff.mp A.2).1 := by
          rw [ne_eq, complPowersetCard_inj]; exact fun h ↦ hBA (Subtype.ext h)
        rw [koszulCoeffProj_basis_tmul, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      · intro hnot; exact absurd (Finset.mem_univ A) hnot
    right_inv := fun z ↦ by
      apply Subtype.ext
      apply (koszulCoeffEquiv K n (idealFactor I J) (n - m)).injective
      ext t
      dsimp only [toFunAux]
      rw [koszulCoeffEquiv_apply, koszulCoeffEquiv_apply, map_sum]
      let A : Finset (Fin n) := Finset.univ \ t.val
      have hA_card : A.card = m := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ t.val), Finset.card_univ,
          Fintype.card_fin, t.prop]
        exact Nat.sub_sub_self hm
      have hw_mem : koszulCoeffProj K n (idealFactor I J) (n - m) t z.1 ∈
          idealFactorMultigradedPiece K I J (finsetExpInt A) := by
        rw [← oneMultigrade_sub_finsetExpInt]; exact (mem_koszulModulePiece_iff.mp z.2) t
      by_cases hAmem : A ∈ squarefreeDiffDegFinset K I J m
      · let A' : ↥(squarefreeDiffDegFinset K I J m) := ⟨A, hAmem⟩
        have hcomp : complPowersetCard A'.1 (mem_squarefreeDiffDegFinset_iff.mp A'.2).1 = t :=
          complPowersetCard_sdiff_univ hm t
        rw [Finset.sum_eq_single A']
        · rw [koszulCoeffProj_basis_tmul, ite_eq_left_iff.mpr (fun h ↦ absurd hcomp h)]
          have hcoeff : idealFactorCoeff hJ.isMonomialIdeal A'.1
              (mem_squarefreeDiffDegFinset_iff.mp A'.2).2.2
              (koszulCoeffProj K n (idealFactor I J) (n - m)
                (complPowersetCard A'.1 (mem_squarefreeDiffDegFinset_iff.mp A'.2).1) z.1) =
              idealFactorCoeff hJ.isMonomialIdeal A
                (mem_squarefreeDiffDegFinset_iff.mp hAmem).2.2
                (koszulCoeffProj K n (idealFactor I J) (n - m) t z.1) := by rw [hcomp]
          rw [hcoeff]
          exact (idealFactorPiece_finsetExpInt_eq_smul hJ.isMonomialIdeal
            (mem_squarefreeDiffDegFinset_iff.mp hAmem).2.1
            (mem_squarefreeDiffDegFinset_iff.mp hAmem).2.2 hw_mem).symm
        · intro B _ hBA'
          have hne : complPowersetCard B.1 (mem_squarefreeDiffDegFinset_iff.mp B.2).1 ≠ t :=
            fun h ↦ hBA' (Subtype.ext ((complPowersetCard_inj _ _).mp (h.trans hcomp.symm)))
          rw [koszulCoeffProj_basis_tmul, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
        · intro hnot; exact absurd (Finset.mem_univ A') hnot
      · have hnot_diff : ¬ (squarefreeMonomial K A ∈ I ∧ squarefreeMonomial K A ∉ J) :=
          fun h ↦ hAmem (mem_squarefreeDiffDegFinset_iff.mpr ⟨hA_card, h⟩)
        rw [idealFactorPiece_finsetExpInt_eq_zero hI.isMonomialIdeal hnot_diff hw_mem]
        refine Finset.sum_eq_zero fun B _ ↦ ?_
        have hne : complPowersetCard B.1 (mem_squarefreeDiffDegFinset_iff.mp B.2).1 ≠ t := by
          intro h
          have hBA : B.1 = A := by
            have hc :=
              congrArg (fun s : Finset (Fin n) ↦ Finset.univ \ s) (congrArg Subtype.val h)
            simpa [A, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)] using hc
          exact hAmem (hBA ▸ B.2)
        rw [koszulCoeffProj_basis_tmul, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] }

variable {K : Type u} [Field K] {n : ℕ}

/-- Forward evaluation of `koszulSquarefreeEquiv` on the underlying Koszul tensor element. -/
@[simp]
theorem koszulSquarefreeEquiv_apply {m : ℕ} {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hm : m ≤ n) (y : ↥(squarefreeDiffDegFinset K I J m) → K) :
    (koszulSquarefreeEquiv K I J hI hJ hm y :
        ⋀[MvPolynomial (Fin n) K]^(n - m) (Fin n → MvPolynomial (Fin n) K)
          ⊗[MvPolynomial (Fin n) K] idealFactor I J) =
      ∑ A : ↥(squarefreeDiffDegFinset K I J m),
        ((Pi.basisFun (MvPolynomial (Fin n) K) (Fin n)).exteriorPower (n - m)
          (complPowersetCard A.1 (mem_squarefreeDiffDegFinset_iff.mp A.2).1))
        ⊗ₜ[MvPolynomial (Fin n) K]
          (y A • (Submodule.Quotient.mk
            ⟨squarefreeMonomial K A.1, (mem_squarefreeDiffDegFinset_iff.mp A.2).2.1⟩ :
            idealFactor I J)) := by rfl

/-- Inverse evaluation of `koszulSquarefreeEquiv` at a subset `A`. -/
@[simp]
theorem koszulSquarefreeEquiv_symm_apply {m : ℕ} {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (hm : m ≤ n)
    (z : koszulModulePiece (idealFactorMultigradedPiece K I J) (n - m) (oneMultigrade n))
    (A : ↥(squarefreeDiffDegFinset K I J m)) :
    (koszulSquarefreeEquiv K I J hI hJ hm).symm z A =
      idealFactorCoeff hJ.isMonomialIdeal A.1 (mem_squarefreeDiffDegFinset_iff.mp A.2).2.2
        (koszulCoeffProj K n (idealFactor I J) (n - m)
          (complPowersetCard A.1 (mem_squarefreeDiffDegFinset_iff.mp A.2).1) z.1) := by rfl

private lemma koszulCoeffProj_koszulSquarefreeEquiv_compl {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hm : m ≤ n) (y : ↥(squarefreeDiffDegFinset K I J m) → K)
    (A : Finset (Fin n)) (hA_card : A.card = m) :
    koszulCoeffProj K n (idealFactor I J) (n - m) (complPowersetCard A hA_card)
        (koszulSquarefreeEquiv K I J hI hJ hm y).1 =
      if hAmem : A ∈ squarefreeDiffDegFinset K I J m then
        y ⟨A, hAmem⟩ • (Submodule.Quotient.mk
          ⟨squarefreeMonomial K A, (mem_squarefreeDiffDegFinset_iff.mp hAmem).2.1⟩ :
          idealFactor I J)
      else 0 := by
  rw [koszulSquarefreeEquiv_apply, map_sum]
  split_ifs with hAmem
  · rw [Finset.sum_eq_single ⟨A, hAmem⟩]
    · rw [koszulCoeffProj_basis_tmul, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro B _ hBA
      have hne : complPowersetCard B.1 (mem_squarefreeDiffDegFinset_iff.mp B.2).1 ≠
          complPowersetCard A hA_card := by
        rw [ne_eq, complPowersetCard_inj]; exact fun h ↦ hBA (Subtype.ext h)
      rw [koszulCoeffProj_basis_tmul, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · refine Finset.sum_eq_zero fun B _ ↦ ?_
    have hne : complPowersetCard B.1 (mem_squarefreeDiffDegFinset_iff.mp B.2).1 ≠
        complPowersetCard A hA_card := by
      rw [ne_eq, complPowersetCard_inj]; exact fun h ↦ hAmem (h ▸ B.2)
    rw [koszulCoeffProj_basis_tmul, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]

end KoszulSquarefreeEquiv

/-! ### 3. Squarefree Koszul Matrix Entries and Linear Differential Maps -/

section KoszulSquarefreeMap

/-- Signed incidence entry of the squarefree Koszul map between subsets `A, B : Finset (Fin n)`:
`basisEraseSign j (Finset.univ \ A)` when `j ∉ A` and `insert j A = B`, and `0` otherwise. -/
noncomputable def koszulSquarefreeEntry (K : Type u) [Ring K] {n : ℕ}
    (A B : Finset (Fin n)) : K :=
  if h : ∃ j : Fin n, j ∉ A ∧ insert j A = B then
    ((TauCeti.ExteriorAlgebra.basisEraseSign h.choose (Finset.univ \ A) : ℤ) : K)
  else 0

/-- Definitional unfolding of `koszulSquarefreeEntry`. -/
lemma koszulSquarefreeEntry_def (K : Type u) [Ring K] {n : ℕ} (A B : Finset (Fin n)) :
    koszulSquarefreeEntry K A B =
      if h : ∃ j : Fin n, j ∉ A ∧ insert j A = B then
        ((TauCeti.ExteriorAlgebra.basisEraseSign h.choose (Finset.univ \ A) : ℤ) : K)
      else 0 := by rfl

/-- Every entry `koszulSquarefreeEntry K A B` belongs to `{1, -1, 0}`. -/
theorem koszulSquarefreeEntry_mem_sign (K : Type u) [Ring K] {n : ℕ}
    (A B : Finset (Fin n)) :
    koszulSquarefreeEntry K A B ∈ ({1, -1, 0} : Set K) := by
  rw [koszulSquarefreeEntry_def]
  split_ifs with h
  · rcases Int.units_eq_one_or
        (TauCeti.ExteriorAlgebra.basisEraseSign h.choose (Finset.univ \ A)) with hu | hu <;>
      · rw [hu]; simp
  · simp

/-- `koszulSquarefreeEntry K A B` vanishes whenever `¬ A ⊆ B`. -/
theorem koszulSquarefreeEntry_eq_zero_of_not_subset (K : Type u) [Ring K] {n : ℕ}
    {A B : Finset (Fin n)} (hAB : ¬ A ⊆ B) :
    koszulSquarefreeEntry K A B = 0 := by
  rw [koszulSquarefreeEntry_def, dite_eq_right_iff]
  rintro ⟨j, _, rfl⟩
  exact absurd (Finset.subset_insert j A) hAB

/-- Explicit formula for `koszulSquarefreeEntry K A (insert j A)` when `j ∉ A`. -/
theorem koszulSquarefreeEntry_insert_of_notMem (K : Type u) [Ring K] {n : ℕ}
    {A : Finset (Fin n)} {j : Fin n} (hj : j ∉ A) :
    koszulSquarefreeEntry K A (insert j A) =
      ((TauCeti.ExteriorAlgebra.basisEraseSign j (Finset.univ \ A) : ℤ) : K) := by
  rw [koszulSquarefreeEntry_def]
  split_ifs with hex
  · have hj_eq : hex.choose = j := by
      have hmem : hex.choose ∈ insert j A :=
        (Finset.ext_iff.mp hex.choose_spec.2 hex.choose).mp (Finset.mem_insert_self _ _)
      rcases Finset.mem_insert.mp hmem with h_eq | hA
      · exact h_eq
      · exact absurd hA hex.choose_spec.1
    rw [hj_eq]
  · exact absurd ⟨j, hj, rfl⟩ hex

/-- `K`-linear differential map `h_{n-m} : (P_{I \ J, m} → K) →ₗ[K] (P_{I \ J, m+1} → K)`
acting via the signed incidence matrix `koszulSquarefreeEntry K`. -/
noncomputable def koszulSquarefreeMap (K : Type u) [CommRing K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) (m : ℕ) :
    (↥(squarefreeDiffDegFinset K I J m) → K) →ₗ[K]
      (↥(squarefreeDiffDegFinset K I J (m + 1)) → K) where
  toFun y B := ∑ A : ↥(squarefreeDiffDegFinset K I J m),
    koszulSquarefreeEntry K A.1 B.1 * y A
  map_add' y₁ y₂ := by
    ext B; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c y := by
    ext B; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ ↦ by ring

/-- Definitional unfolding of `koszulSquarefreeMap`. -/
lemma koszulSquarefreeMap_def (K : Type u) [CommRing K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) (m : ℕ) :
    (koszulSquarefreeMap K I J m :
        (↥(squarefreeDiffDegFinset K I J m) → K) →
          (↥(squarefreeDiffDegFinset K I J (m + 1)) → K)) =
      fun y B ↦ ∑ A : ↥(squarefreeDiffDegFinset K I J m),
        koszulSquarefreeEntry K A.1 B.1 * y A := by rfl

/-- Coordinatewise evaluation of `koszulSquarefreeMap K I J m`. -/
@[simp, grind =]
theorem koszulSquarefreeMap_apply (K : Type u) [CommRing K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) (m : ℕ)
    (y : ↥(squarefreeDiffDegFinset K I J m) → K)
    (B : ↥(squarefreeDiffDegFinset K I J (m + 1))) :
    koszulSquarefreeMap K I J m y B =
      ∑ A : ↥(squarefreeDiffDegFinset K I J m), koszulSquarefreeEntry K A.1 B.1 * y A := by rfl

end KoszulSquarefreeMap

/-! ### 4. Intertwining with `koszulMultigradedDifferential` and Vanishing -/

section Intertwining

variable {K : Type u} [Field K] {n : ℕ}

/-- Degree-transport linear equivalence on `koszulModulePiece ℳ _ a` along `p = q`. -/
noncomputable def koszulModulePieceCast
    {N : Type*} [AddCommGroup N] [Module K N] [Module (MvPolynomial (Fin n) K) N]
    [IsScalarTower K (MvPolynomial (Fin n) K) N]
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) (a : Fin n →₀ ℤ) {p q : ℕ} (hpq : p = q) :
    koszulModulePiece ℳ p a ≃ₗ[K] koszulModulePiece ℳ q a := by
  subst hpq; exact LinearEquiv.refl K _

private lemma koszulCoeffProj_koszulModulePieceCast
    {N : Type*} [AddCommGroup N] [Module K N] [Module (MvPolynomial (Fin n) K) N]
    [IsScalarTower K (MvPolynomial (Fin n) K) N]
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) (a : Fin n →₀ ℤ) {p q : ℕ} (hpq : p = q)
    (z : koszulModulePiece ℳ p a) (s : Set.powersetCard (Fin n) p)
    (t : Set.powersetCard (Fin n) q) (hst : s.val = t.val) :
    koszulCoeffProj K n N q t (koszulModulePieceCast ℳ a hpq z).1 =
      koszulCoeffProj K n N p s z.1 := by
  subst hpq
  change koszulCoeffProj K n N p t z.1 = koszulCoeffProj K n N p s z.1
  exact congrArg (fun u ↦ koszulCoeffProj K n N p u z.1) (Subtype.ext hst.symm)

private lemma koszulMultigradedDifferential_koszulModulePieceCast
    {N : Type*} [AddCommGroup N] [Module K N] [Module (MvPolynomial (Fin n) K) N]
    [IsScalarTower K (MvPolynomial (Fin n) K) N]
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) [SetLike.GradedSMul (multigradedPiece K (Fin n)) ℳ]
    (a : Fin n →₀ ℤ) {p q : ℕ} (hpq : p = q) (z : koszulModulePiece ℳ (p + 1) a) :
    koszulMultigradedDifferential ℳ a q
        (koszulModulePieceCast ℳ a (congrArg (· + 1) hpq) z) =
      koszulModulePieceCast ℳ a hpq (koszulMultigradedDifferential ℳ a p z) := by
  subst hpq; rfl

private lemma koszulModulePieceCast_trans
    {N : Type*} [AddCommGroup N] [Module K N] [Module (MvPolynomial (Fin n) K) N]
    [IsScalarTower K (MvPolynomial (Fin n) K) N]
    (ℳ : (Fin n →₀ ℤ) → Submodule K N) (a : Fin n →₀ ℤ) {p q r : ℕ}
    (hpq : p = q) (hqr : q = r) (z : koszulModulePiece ℳ p a) :
    koszulModulePieceCast ℳ a hqr (koszulModulePieceCast ℳ a hpq z) =
      koszulModulePieceCast ℳ a (hpq.trans hqr) z := by
  subst hpq; subst hqr; rfl

private lemma X_mul_squarefreeMonomial_insert {A : Finset (Fin n)} {j : Fin n} (hj : j ∉ A) :
    (MvPolynomial.X j : MvPolynomial (Fin n) K) * squarefreeMonomial K A =
      squarefreeMonomial K (insert j A) := by
  rw [squarefreeMonomial_def, squarefreeMonomial_def, Finset.prod_insert hj]

/-- Intertwining identity identifying `koszulSquarefreeMap K I J m` with
`koszulMultigradedDifferential` in multidegree `oneMultigrade n` when `m + 1 ≤ n`. -/
theorem koszulSquarefreeEquiv_koszulSquarefreeMap {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hm : m + 1 ≤ n) (y : ↥(squarefreeDiffDegFinset K I J m) → K) :
    koszulSquarefreeEquiv K I J hI hJ hm (koszulSquarefreeMap K I J m y) =
      koszulMultigradedDifferential (idealFactorMultigradedPiece K I J) (oneMultigrade n)
        (n - (m + 1))
        (koszulModulePieceCast (idealFactorMultigradedPiece K I J) (oneMultigrade n)
          (by omega : n - m = n - (m + 1) + 1)
          (koszulSquarefreeEquiv K I J hI hJ (Nat.le_of_succ_le hm) y)) := by
  have hp : n - m = n - (m + 1) + 1 := by omega
  apply (koszulSquarefreeEquiv K I J hI hJ hm).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  ext B
  let hB := mem_squarefreeDiffDegFinset_iff.mp B.2
  let t : Set.powersetCard (Fin n) (n - (m + 1)) := complPowersetCard B.1 hB.1
  let z := koszulSquarefreeEquiv K I J hI hJ (Nat.le_of_succ_le hm) y
  let z' := koszulModulePieceCast (idealFactorMultigradedPiece K I J) (oneMultigrade n) hp z
  rw [koszulSquarefreeEquiv_symm_apply, koszulMultigradedDifferential_apply,
    koszulCoeffProj_koszulModuleDifferential, map_sum]
  have hLHS : (∑ j : Fin n, idealFactorCoeff hJ.isMonomialIdeal B.1 hB.2.2
      (if hj : j ∈ t.val then (0 : idealFactor I J) else
        (TauCeti.ExteriorAlgebra.basisEraseSign j (insert j t.val) : ℤ) •
          ((MvPolynomial.X j : MvPolynomial (Fin n) K) •
            koszulCoeffProj K n (idealFactor I J) (n - (m + 1) + 1)
              (Set.powersetCard.ofCard (s := insert j t.val)
                (by rw [Finset.card_insert_of_notMem hj, t.prop])) z'.1))) =
      ∑ j : Fin n,
        if hjB : j ∈ B.1 then
          if hAmem : B.1.erase j ∈ squarefreeDiffDegFinset K I J m then
            koszulSquarefreeEntry K (B.1.erase j) B.1 * y ⟨B.1.erase j, hAmem⟩
          else 0
        else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_iff : j ∈ t.val ↔ j ∉ B.1 := by simp [t]
    by_cases hjB : j ∈ B.1
    · have hj : j ∉ t.val := fun h ↦ (hj_iff.mp h) hjB
      simp only [hjB, hj, ↓reduceDIte]
      have hA_card : (B.1.erase j).card = m := by
        rw [Finset.card_erase_of_mem hjB, hB.1]; omega
      let sA : Set.powersetCard (Fin n) (n - m) := complPowersetCard (B.1.erase j) hA_card
      have hsval : sA.val = insert j t.val := by
        ext k
        simp only [sA, val_complPowersetCard, t, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_erase, not_and]
        by_cases hkj : k = j <;> simp [hkj, hjB]
      rw [koszulCoeffProj_koszulModulePieceCast _ _ hp z sA _ hsval,
        koszulCoeffProj_koszulSquarefreeEquiv_compl hI hJ (Nat.le_of_succ_le hm) y _ hA_card]
      split_ifs with hAmem
      · have hsmul : (MvPolynomial.X j : MvPolynomial (Fin n) K) •
            (y ⟨B.1.erase j, hAmem⟩ • (Submodule.Quotient.mk ⟨squarefreeMonomial K (B.1.erase j),
              (mem_squarefreeDiffDegFinset_iff.mp hAmem).2.1⟩ : idealFactor I J)) =
            y ⟨B.1.erase j, hAmem⟩ •
              (Submodule.Quotient.mk ⟨squarefreeMonomial K B.1, hB.2.1⟩ : idealFactor I J) := by
          rw [smul_comm (MvPolynomial.X j : MvPolynomial (Fin n) K) (y ⟨B.1.erase j, hAmem⟩)]
          congr 1; rw [← Submodule.Quotient.mk_smul]
          refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
          change (MvPolynomial.X j : MvPolynomial (Fin n) K) *
            squarefreeMonomial K (B.1.erase j) = squarefreeMonomial K B.1
          rw [X_mul_squarefreeMonomial_insert (Finset.notMem_erase j B.1),
            Finset.insert_erase hjB]
        rw [hsmul, map_zsmul, map_smul, smul_eq_mul, idealFactorCoeff_mk_squarefreeMonomial,
          mul_one, zsmul_eq_mul]
        have hentry : koszulSquarefreeEntry K (B.1.erase j) B.1 =
            ((TauCeti.ExteriorAlgebra.basisEraseSign j (insert j t.val) : ℤ) : K) := by
          have h1 := koszulSquarefreeEntry_insert_of_notMem K (Finset.notMem_erase j B.1)
          rw [Finset.insert_erase hjB] at h1
          rw [h1, ← hsval, val_complPowersetCard]
        rw [hentry]
      · rw [smul_zero, smul_zero, map_zero]
    · simp only [hjB, hj_iff.mpr hjB, ↓reduceDIte, map_zero]
  rw [hLHS, koszulSquarefreeMap_apply]
  have hRHS_expand : ∀ A : ↥(squarefreeDiffDegFinset K I J m),
      koszulSquarefreeEntry K A.1 B.1 * y A =
        ∑ j : Fin n, if j ∈ B.1 ∧ A.1 = B.1.erase j then
          koszulSquarefreeEntry K (B.1.erase j) B.1 * y A else 0 := by
    intro A
    by_cases hex : ∃ j : Fin n, j ∈ B.1 ∧ A.1 = B.1.erase j
    · obtain ⟨j₀, hj₀B, hj₀eq⟩ := hex
      rw [Finset.sum_eq_single j₀]
      · simp [hj₀B, hj₀eq]
      · intro j _ hjj₀
        rw [ite_eq_right_iff]
        rintro ⟨_, hj_eq⟩
        have hmem : j₀ ∈ B.1.erase j₀ :=
          hj₀eq ▸ hj_eq.symm ▸ Finset.mem_erase.mpr ⟨hjj₀.symm, hj₀B⟩
        exact absurd hmem (Finset.notMem_erase j₀ B.1)
      · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
    · rw [Finset.sum_eq_zero]
      · have hzero : koszulSquarefreeEntry K A.1 B.1 = 0 := by
          rw [koszulSquarefreeEntry_def]
          split_ifs with h'
          · obtain ⟨j, hjA, hjB'⟩ := h'
            exact absurd ⟨j, hjB' ▸ Finset.mem_insert_self j A.1,
              by rw [← hjB', Finset.erase_insert hjA]⟩ hex
          · rfl
        rw [hzero, zero_mul]
      · intro j _; rw [ite_eq_right_iff]; exact fun h ↦ absurd ⟨j, h⟩ hex
  simp_rw [hRHS_expand]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjB : j ∈ B.1
  · simp only [hjB, true_and, ↓reduceDIte]
    by_cases hAmem : B.1.erase j ∈ squarefreeDiffDegFinset K I J m
    · simp only [hAmem, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨B.1.erase j, hAmem⟩]
      · simp
      · intro A _ hAne; rw [ite_eq_right_iff]; exact fun hAeq ↦ absurd (Subtype.ext hAeq) hAne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hAmem, ↓reduceDIte]
      refine Finset.sum_eq_zero fun A _ ↦ ?_
      rw [ite_eq_right_iff]; exact fun hAeq ↦ absurd (hAeq ▸ A.2) hAmem
  · simp [hjB]

/-- Linear-map formulation of the intertwining identity between `koszulSquarefreeMap K I J m`
and `koszulMultigradedDifferential` in multidegree `oneMultigrade n`. -/
theorem koszulSquarefreeEquiv_comp_koszulSquarefreeMap {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hm : m + 1 ≤ n) :
    (koszulSquarefreeEquiv K I J hI hJ hm).toLinearMap ∘ₗ koszulSquarefreeMap K I J m =
      koszulMultigradedDifferential (idealFactorMultigradedPiece K I J) (oneMultigrade n)
        (n - (m + 1)) ∘ₗ
        (koszulModulePieceCast (idealFactorMultigradedPiece K I J) (oneMultigrade n)
          (by omega : n - m = n - (m + 1) + 1)).toLinearMap ∘ₗ
        (koszulSquarefreeEquiv K I J hI hJ (Nat.le_of_succ_le hm)).toLinearMap :=
  LinearMap.ext fun y ↦ koszulSquarefreeEquiv_koszulSquarefreeMap hI hJ hm y

private lemma koszulSquarefree_ladder {m : ℕ} {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (hm : m + 2 ≤ n) :
    let ℳ := idealFactorMultigradedPiece K I J
    let k := n - (m + 2)
    let e₁ : (↥(squarefreeDiffDegFinset K I J m) → K) ≃ₗ[K]
        koszulModulePiece ℳ (k + 2) (oneMultigrade n) :=
      (koszulSquarefreeEquiv K I J hI hJ (Nat.le_of_succ_le (Nat.le_of_succ_le hm))).trans
        (koszulModulePieceCast ℳ (oneMultigrade n) (by omega : n - m = k + 2))
    let e₂ : (↥(squarefreeDiffDegFinset K I J (m + 1)) → K) ≃ₗ[K]
        koszulModulePiece ℳ (k + 1) (oneMultigrade n) :=
      (koszulSquarefreeEquiv K I J hI hJ (Nat.le_of_succ_le hm)).trans
        (koszulModulePieceCast ℳ (oneMultigrade n) (by omega : n - (m + 1) = k + 1))
    let e₃ : (↥(squarefreeDiffDegFinset K I J (m + 2)) → K) ≃ₗ[K]
        koszulModulePiece ℳ k (oneMultigrade n) :=
      koszulSquarefreeEquiv K I J hI hJ hm
    (koszulMultigradedDifferential ℳ (oneMultigrade n) (k + 1) ∘ₗ e₁.toLinearMap =
        e₂.toLinearMap ∘ₗ koszulSquarefreeMap K I J m) ∧
      (koszulMultigradedDifferential ℳ (oneMultigrade n) k ∘ₗ e₂.toLinearMap =
        e₃.toLinearMap ∘ₗ koszulSquarefreeMap K I J (m + 1)) := by
  intro ℳ k e₁ e₂ e₃
  refine ⟨LinearMap.ext fun y ↦ ?_, LinearMap.ext fun y ↦ ?_⟩
  · have hp0 : n - m = n - (m + 1) + 1 := by omega
    have hp1 : n - (m + 1) = k + 1 := by omega
    have h1 := congrArg (koszulModulePieceCast ℳ (oneMultigrade n) hp1)
      (koszulSquarefreeEquiv_koszulSquarefreeMap hI hJ (Nat.le_of_succ_le hm) y)
    dsimp only [e₁, e₂, ℳ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply] at h1 ⊢
    refine Eq.trans ?_ h1.symm
    rw [← koszulModulePieceCast_trans (idealFactorMultigradedPiece K I J) (oneMultigrade n)
        hp0 (congrArg (· + 1) hp1)]
    exact koszulMultigradedDifferential_koszulModulePieceCast
      (idealFactorMultigradedPiece K I J) (oneMultigrade n) hp1 _
  · dsimp only [e₂, e₃, ℳ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.trans_apply]
    exact (koszulSquarefreeEquiv_koszulSquarefreeMap hI hJ hm y).symm

/-- Consecutive `koszulSquarefreeMap` differentials compose to zero when `m + 2 ≤ n`. -/
theorem koszulSquarefreeMap_comp_eq_zero {m : ℕ} {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hm : m + 2 ≤ n) :
    koszulSquarefreeMap K I J (m + 1) ∘ₗ koszulSquarefreeMap K I J m = 0 := by
  obtain ⟨h12, h23⟩ := koszulSquarefree_ladder hI hJ hm
  refine LinearMap.ext fun y ↦ (koszulSquarefreeEquiv K I J hI hJ hm).injective ?_
  have h12y := LinearMap.congr_fun h12 y
  have h23y := LinearMap.congr_fun h23 (koszulSquarefreeMap K I J m y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h12y h23y
  rw [LinearMap.comp_apply, LinearMap.zero_apply,
    LinearEquiv.map_zero (koszulSquarefreeEquiv K I J hI hJ hm), ← h23y, ← h12y]
  exact koszulMultigradedDifferential_koszulMultigradedDifferential
    (idealFactorMultigradedPiece K I J) (oneMultigrade n) (n - (m + 2)) _

end Intertwining

/-- When `I` is generated in degrees `≥ d` with `1 ≤ d`, `koszulSquarefreeMap K I J (d - 1)` is
the zero map. -/
theorem koszulSquarefreeMap_eq_zero_of_isGeneratedInDegreeGe {K : Type u} [CommRing K]
    {n d : ℕ} {I J : Ideal (MvPolynomial (Fin n) K)}
    (hd : IsGeneratedInDegreeGe I d) (hd_pos : 1 ≤ d) :
    koszulSquarefreeMap K I J (d - 1) = 0 := by
  refine LinearMap.ext fun y ↦ ?_
  ext B
  rw [koszulSquarefreeMap_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  exfalso
  obtain ⟨hcard, hAI, _⟩ := mem_squarefreeDiffDegFinset_iff.mp A.2
  rw [squarefreeMonomial_eq_monomial_finsetExp] at hAI
  have hdeg := isGeneratedInDegreeGe_iff.mp hd (finsetExp A.1) hAI
  have hcard_deg : (finsetExp A.1).degree = A.1.card := by
    rw [finsetExp_def, map_sum Finsupp.degree,
      Finset.sum_congr rfl fun i _ ↦ Finsupp.degree_single i 1, Finset.card_eq_sum_ones]
  omega

/-! ### 5. Lemma `\label{key}`: Exactness, Rank Identity, and Depth Upper Bound -/

section LemmaKey

/-- Degree-transport linear equivalence on the squarefree cochain space
`↥(squarefreeDiffDegFinset K I J _) → K` along an equality of degrees `p = q`. -/
noncomputable def koszulSquarefreeSpaceCast (K : Type u) [CommRing K] {n : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) {p q : ℕ} (hpq : p = q) :
    (↥(squarefreeDiffDegFinset K I J p) → K) ≃ₗ[K]
      (↥(squarefreeDiffDegFinset K I J q) → K) := by
  subst hpq; exact LinearEquiv.refl K _

@[simp]
private lemma koszulSquarefreeSpaceCast_rfl {K : Type u} [CommRing K] {n p : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) K)) :
    koszulSquarefreeSpaceCast K I J (rfl : p = p) = LinearEquiv.refl K _ := by rfl

variable {K : Type u} [Field K] {n : ℕ}

private lemma exact_koszulSquarefreeMap_iff_exactAt {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (hm : m + 2 ≤ n) :
    Function.Exact (koszulSquarefreeMap K I J m) (koszulSquarefreeMap K I J (m + 1)) ↔
      (koszulMultigradedComplex (idealFactorMultigradedPiece K I J) (oneMultigrade n)).ExactAt
        (n - (m + 2) + 1) := by
  obtain ⟨h12, h23⟩ := koszulSquarefree_ladder hI hJ hm
  rw [MvPolynomial.koszulMultigradedComplex.exactAt_succ_iff]
  exact (Function.Exact.iff_of_ladder_linearEquiv h12 h23).symm

private lemma finrank_range_add_of_exact_succ {m : ℕ} {I J : Ideal (MvPolynomial (Fin n) K)}
    (hex : Function.Exact (koszulSquarefreeMap K I J m)
      (koszulSquarefreeMap K I J (m + 1))) :
    squarefreeDiffCount K I J (m + 1) =
      Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J m)) +
        Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (m + 1))) := by
  have hker : LinearMap.ker (koszulSquarefreeMap K I J (m + 1)) =
      LinearMap.range (koszulSquarefreeMap K I J m) := LinearMap.exact_iff.mp hex
  have hrn := LinearMap.finrank_range_add_finrank_ker (koszulSquarefreeMap K I J (m + 1))
  rw [hker, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, ← squarefreeDiffCount_def,
    add_comm] at hrn
  exact hrn.symm

/-- **Lemma `\label{key}` (1), successor form**: for `m + 2 ≤ n`, if
`m + 1 < mvPolyGradedDepth K (Fin n) (idealFactor I J)`, then the squarefree Koszul pair at
degree `m + 1` is exact. -/
theorem koszulSquarefree_exact_succ_of_lt_depth {m : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J) (hm : m + 2 ≤ n)
    (hdepth : ((m + 1 : ℕ) : ℕ∞) < mvPolyGradedDepth K (Fin n) (idealFactor I J)) :
    Function.Exact (koszulSquarefreeMap K I J m) (koszulSquarefreeMap K I J (m + 1)) := by
  rw [exact_koszulSquarefreeMap_iff_exactAt hI hJ hm]
  have hsub := (lt_mvPolyGradedDepth_iff_subsingleton_koszulHomology
    (by omega : m + 1 ≤ n)).mp hdepth (n - (m + 2) + 1) (by omega)
  rw [← ModuleCat.isZero_iff_subsingleton, ← HomologicalComplex.exactAt_iff_isZero_homology]
    at hsub
  let _ : DirectSum.Decomposition (idealFactorMultigradedPiece K I J) :=
    idealFactorDecomposition hI.isMonomialIdeal hJ.isMonomialIdeal
  exact (exactAt_koszulModuleComplex_iff_forall_exactAt_koszulMultigradedComplex
    (idealFactorMultigradedPiece K I J) (n - (m + 2))).mp hsub (oneMultigrade n)

private lemma koszulSquarefree_exact_of_pos_of_lt {k : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hk1 : 1 ≤ k) (hkn : k < n) (hcast : k - 1 + 1 = k)
    (hdepth : ((k : ℕ) : ℕ∞) < mvPolyGradedDepth K (Fin n) (idealFactor I J)) :
    Function.Exact
      ((koszulSquarefreeSpaceCast K I J hcast).toLinearMap ∘ₗ
        koszulSquarefreeMap K I J (k - 1))
      (koszulSquarefreeMap K I J k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  change Function.Exact
    ((koszulSquarefreeSpaceCast K I J (rfl : m + 1 = m + 1)).toLinearMap ∘ₗ
      koszulSquarefreeMap K I J m)
    (koszulSquarefreeMap K I J (m + 1))
  rw [koszulSquarefreeSpaceCast_rfl, LinearEquiv.refl_toLinearMap, LinearMap.id_comp]
  exact koszulSquarefree_exact_succ_of_lt_depth hI hJ (by omega : m + 2 ≤ n) hdepth

/-- **Lemma `\label{key}` (1)**: for `1 ≤ d` and `i < n - d`, if
`d + i < mvPolyGradedDepth K (Fin n) (idealFactor I J)`, then the squarefree Koszul maps
`h_{n-d-i+1}` and `h_{n-d-i}` form an exact pair. -/
theorem koszulSquarefree_exact_of_lt_depth {d i : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hd : 1 ≤ d) (hi : i < n - d)
    (hdepth : ((d + i : ℕ) : ℕ∞) < mvPolyGradedDepth K (Fin n) (idealFactor I J)) :
    Function.Exact
      ((koszulSquarefreeSpaceCast K I J (by omega : d + i - 1 + 1 = d + i)).toLinearMap ∘ₗ
        koszulSquarefreeMap K I J (d + i - 1))
      (koszulSquarefreeMap K I J (d + i)) :=
  koszulSquarefree_exact_of_pos_of_lt hI hJ (by omega) (by omega) (by omega) hdepth

private lemma squarefreeDiffCount_eq_finrank_add_of_pos_of_lt {k : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hk1 : 1 ≤ k) (hkn : k < n)
    (hdepth : ((k : ℕ) : ℕ∞) < mvPolyGradedDepth K (Fin n) (idealFactor I J)) :
    squarefreeDiffCount K I J k =
      Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (k - 1))) +
        Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact finrank_range_add_of_exact_succ
    (koszulSquarefree_exact_succ_of_lt_depth hI hJ (by omega : m + 2 ≤ n) hdepth)

/-- **Lemma `\label{key}` (2)**: for `1 ≤ d` and `i < n - d`, if
`d + i < mvPolyGradedDepth K (Fin n) (idealFactor I J)`, then
`ρ_{d+i}(I \ J) = rank(h_{n-d-i+1}) + rank(h_{n-d-i})`. -/
theorem squarefreeDiffCount_eq_finrank_add_of_lt_depth {d i : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hd : 1 ≤ d) (hi : i < n - d)
    (hdepth : ((d + i : ℕ) : ℕ∞) < mvPolyGradedDepth K (Fin n) (idealFactor I J)) :
    squarefreeDiffCount K I J (d + i) =
      Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + i - 1))) +
        Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + i))) :=
  squarefreeDiffCount_eq_finrank_add_of_pos_of_lt hI hJ (by omega) (by omega) hdepth

private lemma mvPolyGradedDepth_le_of_finrank_add_lt_of_pos {k : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hk1 : 1 ≤ k) (hkn : k < n)
    (hlt : Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (k - 1))) +
        Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J k)) <
      squarefreeDiffCount K I J k) :
    mvPolyGradedDepth K (Fin n) (idealFactor I J) ≤ ((k : ℕ) : ℕ∞) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : m + 2 ≤ n := by omega
  have hnot_exact :
      ¬ Function.Exact (koszulSquarefreeMap K I J m) (koszulSquarefreeMap K I J (m + 1)) := by
    intro hex
    have hrn := finrank_range_add_of_exact_succ hex
    change Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J m)) +
        Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (m + 1))) <
      squarefreeDiffCount K I J (m + 1) at hlt
    omega
  have hnot_at : ¬ (koszulMultigradedComplex (idealFactorMultigradedPiece K I J)
      (oneMultigrade n)).ExactAt (n - (m + 2) + 1) := by
    rwa [← exact_koszulSquarefreeMap_iff_exactAt hI hJ hm]
  let _ : DirectSum.Decomposition (idealFactorMultigradedPiece K I J) :=
    idealFactorDecomposition hI.isMonomialIdeal hJ.isMonomialIdeal
  have hnt := nontrivial_koszulHomology_succ_of_not_exactAt
    (idealFactorMultigradedPiece K I J) hnot_at
  rw [show n - (m + 2) + 1 = n - (m + 1) by omega] at hnt
  exact mvPolyGradedDepth_le_of_nontrivial_koszulHomology (by omega : m + 1 ≤ n) hnt

/-- **Lemma `\label{key}` (3)**: for `1 ≤ d` and `i < n - d`, if
`rank(h_{n-d-i+1}) + rank(h_{n-d-i}) < ρ_{d+i}(I \ J)`, then
`mvPolyGradedDepth K (Fin n) (idealFactor I J) ≤ d + i`. -/
theorem mvPolyGradedDepth_le_of_finrank_add_lt {d i : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : IsSquarefreeMonomialIdeal I) (hJ : IsSquarefreeMonomialIdeal J)
    (hd : 1 ≤ d) (hi : i < n - d)
    (hlt : Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + i - 1))) +
        Module.finrank K (LinearMap.range (koszulSquarefreeMap K I J (d + i))) <
      squarefreeDiffCount K I J (d + i)) :
    mvPolyGradedDepth K (Fin n) (idealFactor I J) ≤ ((d + i : ℕ) : ℕ∞) :=
  mvPolyGradedDepth_le_of_finrank_add_lt_of_pos hI hJ (by omega) (by omega) hlt

end LemmaKey

end Papers.arxiv_1206_3977

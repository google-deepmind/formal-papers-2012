module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Song, Zhihui Li, "An ideal multi-secret
   sharing scheme based on minimal privileged coalitions", arXiv:1212.5983v1,
   https://arxiv.org/abs/1212.5983v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1212_5983.Defs

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Characterization of Admissible Tracks and Privileged Coalitions

Proves the algebraic characterizations in Section 2 and Section 3.1 of Yun Song and Zhihui Li,
*"An ideal multi-secret sharing scheme based on minimal privileged coalitions"* (`arXiv:1212.5983`,
`main.tex`).

## Main results

- `Papers.arxiv_1212_5983.canReconstructCoeff_iff_ker` and
  `Papers.arxiv_1212_5983.canReconstructCoeff_iff_poly`: linear-kernel and polynomial-root
  characterizations of `CanReconstructCoeff`.
- `Papers.arxiv_1212_5983.canReconstructCoeff_of_card_ge`: Property (i) (`main.tex:204`), every
  coalition of size at least `t` reconstructs every coefficient `a_j`.
- `Papers.arxiv_1212_5983.isAdmissibleTrack_iff_minor_det_ne_zero`: Property (ii) and
  Definition 2.1 (`main.tex:206-215`), a nonzero track is `(t, j)`-admissible iff every
  `(t - 1) × (t - 1)` submatrix of `A(L)` with column `j` removed is non-singular.
- `Papers.arxiv_1212_5983.privilegedCoalition_iff_esymm_zero` (**Theorem 2.5**,
  `main.tex:234-237`): characterization of `(t, j)`-privileged coalitions by the vanishing of
  elementary symmetric polynomials `τ_ω(L) = 0` for `ω ∈ {r - j, ..., t - 1 - j}`.
- `Papers.arxiv_1212_5983.privilegedCoalition_bounds_of_nonzero`: parameter bounds
  `t - r ≤ j ≤ r - 1` and `t + 1 ≤ 2 * r` used by Algorithm 1 (`main.tex:246`).
- `Papers.arxiv_1212_5983.imsssAccessStructure_authorized_iff` and
  `Papers.arxiv_1212_5983.imsssAccessStructure_isMinimalAuthorized_iff` (Section 3.1,
  `main.tex:231, 300-312`): `Γ_j` consists precisely of coalitions able to reconstruct `a_j`, and
  `(Γ_j)_min` (using minimal privileged coalitions) is its exact family of minimal authorized sets.
-/

public section

namespace Papers.arxiv_1212_5983

open Cslib.Crypto.Protocols.SecretSharing
open Polynomial

/-! ### Linear-Kernel and Polynomial Characterizations of Reconstruction -/

section BasicReconstruct

variable {F : Type*} [CommRing F] {ι ι' : Type*}

/-- Reconstruction of coefficient `a_j` holds iff every kernel vector of `A(L)` has `j`-th
coordinate zero. -/
theorem canReconstructCoeff_iff_ker (t : ℕ) (j : Fin t) (L : ι → F) :
    CanReconstructCoeff t j L ↔ ∀ a : Fin t → F, (trackMatrix L t).mulVec a = 0 → a j = 0 := by
  rw [canReconstructCoeff_iff]
  constructor
  · intro h a ha
    have h0 : (trackMatrix L t).mulVec (0 : Fin t → F) = 0 := Matrix.mulVec_zero _
    simpa using h a 0 (ha.trans h0.symm)
  · intro h a b hab
    have hsub : (trackMatrix L t).mulVec (a - b) = 0 := by
      rw [Matrix.mulVec_sub, hab, sub_self]
    have hj := h (a - b) hsub
    exact sub_eq_zero.mp hj

/-- Reconstruction of coefficient `a_j` holds iff every polynomial `f` of degree `< t` vanishing on
all entries of `L` has `j`-th coefficient zero. -/
theorem canReconstructCoeff_iff_poly (t : ℕ) (j : Fin t) (L : ι → F) :
    CanReconstructCoeff t j L ↔
      ∀ f : F[X], f.degree < t → (∀ i : ι, f.eval (L i) = 0) → f.coeff (j : ℕ) = 0 := by
  rw [canReconstructCoeff_iff_ker]
  constructor
  · intro h f hdeg heval
    obtain ⟨a, rfl⟩ := exists_schemePoly_of_degree_lt hdeg
    have hmul : (trackMatrix L t).mulVec a = 0 := by
      ext i
      rw [trackMatrix_mulVec_apply]
      exact heval i
    simpa [coeff_schemePoly_fin] using h a hmul
  · intro h a ha
    have heval : ∀ i : ι, (schemePoly a).eval (L i) = 0 := fun i ↦ by
      rw [← trackMatrix_mulVec_apply]
      exact congrFun ha i
    simpa [coeff_schemePoly_fin] using h (schemePoly a) (degree_schemePoly_lt a) heval

/-- Reconstruction ability is preserved under any reindexing equivalence `e : ι' ≃ ι`. -/
theorem canReconstructCoeff_comp_equiv (t : ℕ) (j : Fin t) (L : ι → F) (e : ι' ≃ ι) :
    CanReconstructCoeff t j (L ∘ e) ↔ CanReconstructCoeff t j L := by
  simp only [canReconstructCoeff_iff_poly, Function.comp_apply]
  constructor
  · intro h f hf heval
    exact h f hf fun i' ↦ heval (e i')
  · intro h f hf heval
    refine h f hf fun i ↦ ?_
    simpa using heval (e.symm i)

/-- Monotonicity of reconstruction: if coalition `B ⊆ A` can reconstruct `a_j`, so can `A`. -/
theorem canReconstructCoeff_mono {P : Type*} (t : ℕ) (j : Fin t) (L : P → F)
    {B A : Finset P} (hBA : B ⊆ A)
    (hB : CanReconstructCoeff t j (fun i : B ↦ L i.1)) :
    CanReconstructCoeff t j (fun i : A ↦ L i.1) := by
  rw [canReconstructCoeff_iff_poly] at hB ⊢
  intro f hdeg heval
  exact hB f hdeg fun i ↦ heval ⟨i.1, hBA i.2⟩

/-- Equivalence between `CanReconstructCoeff` on a coalition `A` and on any enumeration
`e : Fin A.card ≃ A`. -/
theorem canReconstructCoeff_fin_equiv {P : Type*} (t : ℕ) (j : Fin t) (L : P → F)
    (A : Finset P) (e : Fin A.card ≃ A) :
    CanReconstructCoeff t j (fun k : Fin A.card ↦ L (e k).1) ↔
      CanReconstructCoeff t j (fun i : A ↦ L i.1) :=
  canReconstructCoeff_comp_equiv t j (fun i : A ↦ L i.1) e

end BasicReconstruct

/-! ### Vanishing Polynomial and Elementary Symmetric Polynomials -/

section VanishingPoly

variable {F : Type*} [Field F]

/-- Monic vanishing polynomial `P_L(X) = ∏ i, (X - L_i)` of a finite tuple `L : Fin r → F`. -/
noncomputable def vanishingPoly {r : ℕ} (L : Fin r → F) : F[X] :=
  ∏ i : Fin r, (X - C (L i))

/-- Multiset-product form of `vanishingPoly L`. -/
theorem vanishingPoly_eq_multiset_prod {r : ℕ} (L : Fin r → F) :
    vanishingPoly L = ((Finset.univ.val.map L).map fun a ↦ X - C a).prod := by
  simp [vanishingPoly, Finset.prod_eq_multiset_prod, Function.comp_def]

/-- `vanishingPoly L` is monic. -/
theorem monic_vanishingPoly {r : ℕ} (L : Fin r → F) : (vanishingPoly L).Monic := by
  rw [vanishingPoly]
  exact Polynomial.monic_prod_X_sub_C L Finset.univ

/-- `vanishingPoly L` has natural degree `r`. -/
theorem natDegree_vanishingPoly {r : ℕ} (L : Fin r → F) : (vanishingPoly L).natDegree = r := by
  rw [vanishingPoly, Polynomial.natDegree_prod_of_monic _ _ (fun i _ ↦ Polynomial.monic_X_sub_C _)]
  simp

/-- `vanishingPoly L` has degree `r`. -/
theorem degree_vanishingPoly {r : ℕ} (L : Fin r → F) : (vanishingPoly L).degree = r := by
  rw [Polynomial.degree_eq_natDegree (monic_vanishingPoly L).ne_zero, natDegree_vanishingPoly]

/-- Vieta coefficient formula for `vanishingPoly L`: for `d ≤ r`,
`[X^d] P_L(X) = (-1)^(r - d) * τ_{r - d}(L)`. -/
theorem coeff_vanishingPoly {r : ℕ} (L : Fin r → F) {d : ℕ} (hd : d ≤ r) :
    (vanishingPoly L).coeff d = (-1 : F) ^ (r - d) * trackEsymm L (r - d) := by
  rw [vanishingPoly_eq_multiset_prod]
  have hcard : ((Finset.univ : Finset (Fin r)).val.map L).card = r := by simp
  have hd' : d ≤ ((Finset.univ : Finset (Fin r)).val.map L).card := by rwa [hcard]
  simpa only [hcard, trackEsymm_eq_esymm] using
    Multiset.prod_X_sub_C_coeff ((Finset.univ : Finset (Fin r)).val.map L) hd'

/-- For an injective tuple `L : Fin r → F` over a field, a polynomial vanishes on all `L i` iff it
is divisible by `vanishingPoly L`. -/
theorem vanishingPoly_dvd_iff {r : ℕ} {L : Fin r → F} (hL : IsTrack L) (f : F[X]) :
    vanishingPoly L ∣ f ↔ ∀ i : Fin r, f.eval (L i) = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ i
    have hroot : (vanishingPoly L).eval (L i) = 0 := by
      rw [vanishingPoly, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    simp [hroot]
  · intro heval
    rw [vanishingPoly]
    refine Fintype.prod_dvd_of_coprime ?_ fun i ↦ Polynomial.dvd_iff_isRoot.mpr (heval i)
    intro i i' hne
    refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub ?_
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun hEq ↦ hne (hL.injective hEq)))

/-- Property (i) (`main.tex:204`): any `t`-track over a field reconstructs every coefficient `a_j`,
because its square Vandermonde matrix is non-singular. -/
theorem canReconstructCoeff_of_injective_fin {t : ℕ} {L : Fin t → F} (hL : IsTrack L)
    (j : Fin t) : CanReconstructCoeff t j L := by
  rw [canReconstructCoeff_iff_ker]
  intro a ha
  rw [trackMatrix_eq_vandermonde] at ha
  have hdet : (Matrix.vandermonde L).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hL.injective
  have hzero : a = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨a, hne, ha⟩)
  simp [hzero]

/-- Any coalition `A` of size at least `t` with injective identities reconstructs every coefficient
`a_j` (`main.tex:204`). -/
theorem canReconstructCoeff_of_card_ge {P : Type*} {t : ℕ} {L : P → F} {A : Finset P}
    (hInj : Set.InjOn L A) (hcard : t ≤ A.card) (j : Fin t) :
    CanReconstructCoeff t j (fun i : A ↦ L i.1) := by
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hcard
  refine canReconstructCoeff_mono t j L hBA ?_
  let e : Fin t ≃ B := (Fintype.equivFinOfCardEq (by simp [hBcard])).symm
  have hTrack : IsTrack (fun k : Fin t ↦ L (e k).1) := (isTrack_iff _).mpr fun k₁ k₂ hEq ↦
    e.injective (Subtype.ext (hInj (hBA (e k₁).2) (hBA (e k₂).2) hEq))
  have hRec := canReconstructCoeff_of_injective_fin hTrack j
  exact (canReconstructCoeff_comp_equiv t j (fun i : B ↦ L i.1) e).mp hRec

end VanishingPoly

/-! ### Theorem 2.5: Elementary Symmetric Polynomial Characterization -/

section Theorem25

variable {F : Type*} [Field F]

/-- No track of length `r ≤ j` can reconstruct coefficient `a_j` (when `j < t`). -/
theorem not_canReconstructCoeff_of_le {t r : ℕ} {j : Fin t} {L : Fin r → F}
    (hL : IsTrack L) (hrj : r ≤ (j : ℕ)) : ¬ CanReconstructCoeff t j L := by
  rw [canReconstructCoeff_iff_poly]
  push Not
  refine ⟨X ^ ((j : ℕ) - r) * vanishingPoly L, ?_, ?_, ?_⟩
  · rw [Polynomial.degree_mul, Polynomial.degree_X_pow, degree_vanishingPoly]
    norm_cast
    omega
  · intro i
    have hroot : (vanishingPoly L).eval (L i) = 0 :=
      (vanishingPoly_dvd_iff hL (vanishingPoly L)).mp dvd_rfl i
    simp [hroot]
  · rw [Polynomial.coeff_X_pow_mul']
    have hle : (j : ℕ) - r ≤ (j : ℕ) := Nat.sub_le _ _
    simp only [hle, ↓reduceIte]
    have hsub : (j : ℕ) - ((j : ℕ) - r) = (vanishingPoly L).natDegree := by
      rw [natDegree_vanishingPoly]
      omega
    rw [hsub, (monic_vanishingPoly L).coeff_natDegree]
    exact one_ne_zero

/-- Algebraic characterization of `CanReconstructCoeff` for any injective track `L : Fin r → F`
with `j < r < t`: `L` can reconstruct `a_j` iff `τ_ω(L) = 0` for all `ω ∈ {r - j, ..., t - 1 - j}`.
-/
theorem canReconstructCoeff_fin_iff_esymm_zero {t r : ℕ} {j : Fin t} {L : Fin r → F}
    (hL : IsTrack L) (hrt : r < t) (hjr : (j : ℕ) < r) :
    CanReconstructCoeff t j L ↔
      ∀ ω ∈ Finset.Icc (r - (j : ℕ)) (t - 1 - (j : ℕ)), trackEsymm L ω = 0 := by
  rw [canReconstructCoeff_iff_poly]
  have hPmonic := monic_vanishingPoly L
  have hPdeg := degree_vanishingPoly L
  constructor
  · intro hrec ω hω
    rw [Finset.mem_Icc] at hω
    by_cases hωr : r < ω
    · exact trackEsymm_eq_zero_of_gt L hωr
    · push Not at hωr
      set k := ω - (r - (j : ℕ))
      have hk_le : k ≤ (j : ℕ) := by omega
      have hdeg : (X ^ k * vanishingPoly L).degree < (t : WithBot ℕ) := by
        rw [Polynomial.degree_mul, Polynomial.degree_X_pow, hPdeg]
        norm_cast
        omega
      have heval : ∀ i : Fin r, (X ^ k * vanishingPoly L).eval (L i) = 0 := by
        intro i
        have hroot : (vanishingPoly L).eval (L i) = 0 :=
          (vanishingPoly_dvd_iff hL _).mp dvd_rfl i
        simp [hroot]
      have hcoeff := hrec (X ^ k * vanishingPoly L) hdeg heval
      rw [Polynomial.coeff_X_pow_mul'] at hcoeff
      simp only [hk_le, ↓reduceIte] at hcoeff
      have hd_le : (j : ℕ) - k ≤ r := by omega
      rw [coeff_vanishingPoly L hd_le] at hcoeff
      have hsub : r - ((j : ℕ) - k) = ω := by omega
      rw [hsub] at hcoeff
      have hsign : (-1 : F) ^ ω ≠ 0 := pow_ne_zero ω (by norm_num)
      exact (mul_eq_zero.mp hcoeff).resolve_left hsign
  · intro hesymm f hdeg heval
    obtain ⟨q, rfl⟩ := (vanishingPoly_dvd_iff hL f).mpr heval
    by_cases hq : q = 0
    · simp [hq]
    · have hqdeg : q.degree < ((t - r : ℕ) : WithBot ℕ) := by
        have hmul : (vanishingPoly L).degree + q.degree < t := by
          rwa [← Polynomial.degree_mul]
        rw [hPdeg, Polynomial.degree_eq_natDegree hq] at hmul
        rw [Polynomial.degree_eq_natDegree hq]
        norm_cast at hmul ⊢
        omega
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : t - r ≤ x.2
      · have hq0 : q.coeff x.2 = 0 :=
          (Polynomial.degree_lt_iff_coeff_zero q (t - r)).mp hqdeg _ hx2
        simp [hq0]
      · push Not at hx2
        have hx1_le : x.1 ≤ r := by omega
        rw [coeff_vanishingPoly L hx1_le]
        have hmem : r - x.1 ∈ Finset.Icc (r - (j : ℕ)) (t - 1 - (j : ℕ)) := by
          rw [Finset.mem_Icc]
          omega
        simp [hesymm (r - x.1) hmem]

/-- **Theorem 2.5** (`main.tex:234-237`, Spiez et al. [20]): Assume `0 < j < t - 1`,
`j < r ≤ t - 1`, and `L : Fin r → F` is a track over a field `F` (generalizing the finite-field
condition `t ≤ q`). Then `L` is a `(t, j)`-privileged coalition if and only if `τ_ω(L) = 0` for all
`ω ∈ {r - j, ..., t - 1 - j}`. -/
theorem privilegedCoalition_iff_esymm_zero {t r : ℕ} {j : Fin t} {L : Fin r → F}
    (hj0 : 0 < (j : ℕ)) (hjt : (j : ℕ) < t - 1) (hjr : (j : ℕ) < r) (hrt : r ≤ t - 1)
    (hL : IsTrack L) :
    IsPrivilegedCoalition t r j L ↔
      ∀ ω ∈ Finset.Icc (r - (j : ℕ)) (t - 1 - (j : ℕ)), trackEsymm L ω = 0 := by
  have hrt' : r < t := by omega
  rw [isPrivilegedCoalition_iff]
  simp only [hrt', hj0, hjt, hL, true_and]
  exact canReconstructCoeff_fin_iff_esymm_zero hL hrt' hjr

/-- Participant-subset form of Theorem 2.5 (`main.tex:234-237`): for a coalition `A : Finset P`
with `j < |A| ≤ t - 1` and injective identities on `A`, `A` is a `(t, j)`-privileged subset iff
`(A.val.map L).esymm ω = 0` for all `ω ∈ {A.card - j, ..., t - 1 - j}`. -/
theorem privilegedSubset_iff_esymm_zero {P : Type*} {t : ℕ} {j : Fin t} {L : P → F}
    {A : Finset P} (hj0 : 0 < (j : ℕ)) (hjt : (j : ℕ) < t - 1)
    (hjr : (j : ℕ) < A.card) (hrt : A.card ≤ t - 1) (hInj : Set.InjOn L A) :
    IsPrivilegedSubset t j L A ↔
      ∀ ω ∈ Finset.Icc (A.card - (j : ℕ)) (t - 1 - (j : ℕ)), (A.val.map L).esymm ω = 0 := by
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
  let L' : Fin A.card → F := fun k ↦ L (e k).1
  have hTrack : IsTrack L' := (isTrack_iff L').mpr fun k₁ k₂ hEq ↦
    e.injective (Subtype.ext (hInj (e k₁).2 (e k₂).2 hEq))
  have hMult : (Finset.univ : Finset (Fin A.card)).val.map L' = A.val.map L := by
    have hEquivMap : (Finset.univ : Finset (Fin A.card)).val.map (fun k ↦ (e k).1) = A.val := by
      have h1 : (Finset.univ : Finset (Fin A.card)).val.map e = (Finset.univ : Finset A).val := by
        have h2 := congrArg Finset.val (Finset.map_univ_equiv e)
        simpa only [Finset.map_val, Equiv.coe_toEmbedding] using h2
      calc
        (Finset.univ : Finset (Fin A.card)).val.map (fun k ↦ (e k).1)
            = ((Finset.univ : Finset (Fin A.card)).val.map e).map Subtype.val := by
                rw [Multiset.map_map]; rfl
        _ = (Finset.univ : Finset A).val.map Subtype.val := by rw [h1]
        _ = A.val := Multiset.attach_map_val A.val
    calc
      (Finset.univ : Finset (Fin A.card)).val.map L'
          = ((Finset.univ : Finset (Fin A.card)).val.map (fun k ↦ (e k).1)).map L := by
              rw [Multiset.map_map]; rfl
      _ = A.val.map L := by rw [hEquivMap]
  have hRec : CanReconstructCoeff t j L' ↔ CanReconstructCoeff t j (fun i : A ↦ L i.1) :=
    canReconstructCoeff_fin_equiv t j L A e
  have hrt' : A.card < t := by omega
  rw [isPrivilegedSubset_iff]
  simp only [hrt', hj0, hjt, hInj, true_and, ← hRec]
  rw [canReconstructCoeff_fin_iff_esymm_zero hTrack hrt' hjr]
  simp only [trackEsymm_eq_esymm, hMult]

/-- No track of length `r ≤ j` is a `(t, j)`-privileged coalition. -/
theorem not_privilegedCoalition_of_le {t r : ℕ} {j : Fin t} {L : Fin r → F}
    (hrj : r ≤ (j : ℕ)) : ¬ IsPrivilegedCoalition t r j L := by
  intro h
  rw [isPrivilegedCoalition_iff] at h
  exact not_canReconstructCoeff_of_le h.2.2.2.1 hrj h.2.2.2.2

/-- For any nonzero `(t, j)`-privileged coalition of length `r`, the parameters satisfy the bounds
`t - r ≤ j`, `j ≤ r - 1`, and `t + 1 ≤ 2 * r` (justifying the parameter domain of Algorithm 1,
`main.tex:246`). -/
theorem privilegedCoalition_bounds_of_nonzero {t r : ℕ} {j : Fin t} {L : Fin r → F}
    (hPriv : IsPrivilegedCoalition t r j L) (hNe : ∀ i : Fin r, L i ≠ 0) :
    t - r ≤ (j : ℕ) ∧ (j : ℕ) ≤ r - 1 ∧ t + 1 ≤ 2 * r := by
  have hPriv' := (isPrivilegedCoalition_iff t r j L).mp hPriv
  obtain ⟨hrt, hj0, hjt, hTrack, hRec⟩ := hPriv'
  have hjr : (j : ℕ) < r := by
    by_contra hle
    exact not_canReconstructCoeff_of_le hTrack (Nat.le_of_not_lt hle) hRec
  have hesymm := (canReconstructCoeff_fin_iff_esymm_zero hTrack hrt hjr).mp hRec
  have htr : t - r ≤ (j : ℕ) := by
    by_contra hlt
    have hmem : r ∈ Finset.Icc (r - (j : ℕ)) (t - 1 - (j : ℕ)) := by
      rw [Finset.mem_Icc]
      omega
    have hzero : trackEsymm L r = 0 := hesymm r hmem
    rw [trackEsymm_self] at hzero
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hNe i) hzero
  refine ⟨htr, by omega, by omega⟩

end Theorem25

/-! ### Property (ii) and Definition 2.1: Admissible Track Characterization -/

section AdmissibleTracks

variable {F : Type*} [Field F]

/-- For a track `L : Fin k → F` of length `k` and threshold `t = k + 1`, `L` can reconstruct
coefficient `a_j` iff the `k × k` submatrix of `A(L)` obtained by removing column `j` is singular
(`main.tex:206-215`). -/
theorem canReconstructCoeff_fin_pred_iff_det_eq_zero {k : ℕ} {L : Fin k → F}
    (hL : IsTrack L) (j : Fin (k + 1)) :
    CanReconstructCoeff (k + 1) j L ↔
      (genVandermonde (fun ν : Fin k ↦ (j.succAbove ν : ℕ)) L).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  have hPmonic := monic_vanishingPoly L
  have hPdeg := degree_vanishingPoly L
  have hPne : vanishingPoly L ≠ 0 := hPmonic.ne_zero
  -- Every polynomial of degree < k + 1 vanishing on L is a scalar multiple of `vanishingPoly L`.
  have hker_poly : ∀ f : F[X], f.degree < (k + 1 : ℕ) → (∀ i : Fin k, f.eval (L i) = 0) →
      ∃ c : F, f = C c * vanishingPoly L := by
    intro f hdeg heval
    obtain ⟨q, rfl⟩ := (vanishingPoly_dvd_iff hL f).mpr heval
    by_cases hq : q = 0
    · exact ⟨0, by simp [hq]⟩
    · have hqdeg : q.degree < ((1 : ℕ) : WithBot ℕ) := by
        have hmul : (vanishingPoly L).degree + q.degree < (k + 1 : ℕ) := by
          rwa [← Polynomial.degree_mul]
        rw [hPdeg, Polynomial.degree_eq_natDegree hq] at hmul
        rw [Polynomial.degree_eq_natDegree hq]
        norm_cast at hmul ⊢
        omega
      have hqnat : q.natDegree = 0 := by
        rw [Polynomial.degree_eq_natDegree hq] at hqdeg
        norm_cast at hqdeg
        omega
      refine ⟨q.coeff 0, ?_⟩
      calc
        vanishingPoly L * q = vanishingPoly L * C (q.coeff 0) :=
          congrArg (vanishingPoly L * ·) (Polynomial.eq_C_of_natDegree_eq_zero hqnat)
        _ = C (q.coeff 0) * vanishingPoly L := mul_comm _ _
  constructor
  · intro hrec
    have hcoeff0 : (vanishingPoly L).coeff (j : ℕ) = 0 := by
      have hdeg : (vanishingPoly L).degree < (k + 1 : ℕ) := by
        rw [hPdeg]; norm_cast; omega
      exact (canReconstructCoeff_iff_poly (k + 1) j L).mp hrec (vanishingPoly L) hdeg
        ((vanishingPoly_dvd_iff hL _).mp dvd_rfl)
    refine ⟨fun ν : Fin k ↦ (vanishingPoly L).coeff (j.succAbove ν : ℕ), ?_, ?_⟩
    · intro hv0
      have hzero : ∀ d : Fin (k + 1), (vanishingPoly L).coeff (d : ℕ) = 0 := by
        intro d
        by_cases hdj : d = j
        · exact hdj ▸ hcoeff0
        · obtain ⟨ν, rfl⟩ := Fin.exists_succAbove_eq hdj
          exact congrFun hv0 ν
      have hP0 : vanishingPoly L = 0 := by
        ext n
        by_cases hn : n < k + 1
        · exact hzero ⟨n, hn⟩
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDegree_vanishingPoly]; omega)
      exact hPne hP0
    · ext i
      have hroot : (vanishingPoly L).eval (L i) = 0 :=
        (vanishingPoly_dvd_iff hL _).mp dvd_rfl i
      have hdeg : (vanishingPoly L).degree < (k + 1 : ℕ) := by
        rw [hPdeg]; norm_cast; omega
      obtain ⟨a, ha⟩ := exists_schemePoly_of_degree_lt hdeg
      have ha_coeff : ∀ d : Fin (k + 1), a d = (vanishingPoly L).coeff (d : ℕ) := fun d ↦ by
        rw [← ha, coeff_schemePoly_fin]
      have hsum : ∑ d : Fin (k + 1), a d * L i ^ (d : ℕ) = 0 := by
        rw [← eval_schemePoly, ha, hroot]
      rw [Fin.sum_univ_succAbove _ j] at hsum
      have haj : a j = 0 := by rw [ha_coeff, hcoeff0]
      simp only [haj, zero_mul, zero_add] at hsum
      rw [Matrix.mulVec, dotProduct]
      calc
        ∑ ν : Fin k,
            genVandermonde (fun ν : Fin k ↦ (j.succAbove ν : ℕ)) L i ν *
              (vanishingPoly L).coeff (j.succAbove ν : ℕ)
            = ∑ ν : Fin k, a (j.succAbove ν) * L i ^ (j.succAbove ν : ℕ) := by
                refine Finset.sum_congr rfl fun ν _ ↦ ?_
                rw [ha_coeff, genVandermonde_apply, mul_comm]
        _ = 0 := hsum
  · rintro ⟨v, hvne, hMv⟩
    let a : Fin (k + 1) → F := j.insertNth 0 v
    have ha_j : a j = 0 := by simp [a]
    have ha_ne : a ≠ 0 := by
      intro ha0
      apply hvne
      ext ν
      have h := congrFun ha0 (j.succAbove ν)
      simpa [a] using h
    have ha_eval : ∀ i : Fin k, (schemePoly a).eval (L i) = 0 := by
      intro i
      rw [eval_schemePoly, Fin.sum_univ_succAbove _ j, ha_j, zero_mul, zero_add]
      have hrow := congrFun hMv i
      rw [Matrix.mulVec, dotProduct] at hrow
      calc
        ∑ ν : Fin k, a (j.succAbove ν) * L i ^ (j.succAbove ν : ℕ)
            = ∑ ν : Fin k,
                genVandermonde (fun ν : Fin k ↦ (j.succAbove ν : ℕ)) L i ν * v ν := by
                refine Finset.sum_congr rfl fun ν _ ↦ ?_
                simp [a, mul_comm]
        _ = 0 := hrow
    obtain ⟨c, hc⟩ := hker_poly (schemePoly a) (degree_schemePoly_lt a) ha_eval
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply ha_ne
      apply schemePoly_injective
      rw [hc, hc0, map_zero, zero_mul]
      ext d
      simp [coeff_schemePoly]
    have hPcoeff0 : (vanishingPoly L).coeff (j : ℕ) = 0 := by
      have h := congrArg (fun p : F[X] ↦ p.coeff (j : ℕ)) hc
      simp only [coeff_schemePoly_fin, ha_j, Polynomial.coeff_C_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hc_ne
    rw [canReconstructCoeff_iff_poly]
    intro f hdeg heval
    obtain ⟨d, rfl⟩ := hker_poly f hdeg heval
    simp [Polynomial.coeff_C_mul, hPcoeff0]

/-- **Definition 2.1 / Condition (ii) characterization** (`main.tex:206-215`): For a nonzero track
`L : P → F` with `k ≤ |P|`, `L` is `(k + 1, j)`-admissible if and only if every `k × k` submatrix
of `A(L)` obtained by removing column `j` is non-singular. -/
theorem isAdmissibleTrack_iff_minor_det_ne_zero {P : Type*} [Fintype P] {k : ℕ}
    (hkP : k ≤ Fintype.card P) {L : P → F} (hL : IsNonzeroTrack L) (j : Fin (k + 1)) :
    IsAdmissibleTrack (k + 1) j L ↔
      ∀ f : Fin k ↪ P, (genVandermonde (fun ν : Fin k ↦ (j.succAbove ν : ℕ)) (L ∘ f)).det ≠ 0 := by
  classical
  rw [isAdmissibleTrack_iff]
  simp only [hL, true_and]
  constructor
  · intro hadm f hdet0
    have hTrack : IsTrack (L ∘ f) := (isTrack_iff _).mpr (hL.injective.comp f.injective)
    have hRec : CanReconstructCoeff (k + 1) j (L ∘ f) :=
      (canReconstructCoeff_fin_pred_iff_det_eq_zero hTrack j).mpr hdet0
    let A : Finset P := Finset.univ.map f
    have hAcard : A.card < k + 1 := by simp [A]
    have hnot := hadm A hAcard
    let e : Fin k ≃ A :=
      Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
        ⟨fun _ _ h ↦ f.injective (congrArg Subtype.val h),
          fun a ↦ let ⟨i, _, hi⟩ := Finset.mem_map.mp a.2; ⟨i, Subtype.ext hi⟩⟩
    have hEq : (L ∘ f) = (fun a : A ↦ L a.1) ∘ e := rfl
    rw [hEq, canReconstructCoeff_comp_equiv] at hRec
    exact hnot hRec
  · intro hdet A hAcard hRec
    have hA_le : A.card ≤ k := Nat.lt_succ_iff.mp hAcard
    obtain ⟨B, hAB, hBcard⟩ : ∃ B : Finset P, A ⊆ B ∧ B.card = k := by
      obtain ⟨C, hCsub, hCcard⟩ :=
        Finset.exists_subset_card_eq (s := Finset.univ \ A) (n := k - A.card) (by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          omega)
      refine ⟨A ∪ C, Finset.subset_union_left, ?_⟩
      have hdisj : Disjoint A C := Finset.disjoint_of_subset_right hCsub Finset.disjoint_sdiff
      rw [Finset.card_union_of_disjoint hdisj, hCcard]
      omega
    have hBrec := canReconstructCoeff_mono (k + 1) j L hAB hRec
    let e : Fin k ≃ B := (Fintype.equivFinOfCardEq (by simp [hBcard])).symm
    let f : Fin k ↪ P := ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
    have hTrack : IsTrack (L ∘ f) := (isTrack_iff _).mpr (hL.injective.comp f.injective)
    have hfRec : CanReconstructCoeff (k + 1) j (L ∘ f) :=
      (canReconstructCoeff_comp_equiv (k + 1) j (fun i : B ↦ L i.1) e).mpr hBrec
    exact hdet f ((canReconstructCoeff_fin_pred_iff_det_eq_zero hTrack j).mp hfRec)

/-- Every nonzero track is `(t, 0)`-admissible (`main.tex:214, 303`). -/
theorem isAdmissibleTrack_zero {P : Type*} {t : ℕ} (ht : 1 ≤ t) {L : P → F}
    (hL : IsNonzeroTrack L) : IsAdmissibleTrack t ⟨0, ht⟩ L := by
  rw [isAdmissibleTrack_iff]
  refine ⟨hL, fun A hAcard hRec ↦ ?_⟩
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
  let L' : Fin A.card → F := fun i ↦ L (e i).1
  have hTrack : IsTrack L' := (isTrack_iff L').mpr fun i₁ i₂ hEq ↦
    e.injective (Subtype.ext (hL.injective hEq))
  have hRec' : CanReconstructCoeff t ⟨0, ht⟩ L' :=
    (canReconstructCoeff_fin_equiv t ⟨0, ht⟩ L A e).mpr hRec
  have hdeg : (vanishingPoly L').degree < t := by
    rw [degree_vanishingPoly]
    exact_mod_cast hAcard
  have hzero := (canReconstructCoeff_iff_poly t ⟨0, ht⟩ L').mp hRec' (vanishingPoly L') hdeg
    ((vanishingPoly_dvd_iff hTrack _).mp dvd_rfl)
  rw [coeff_vanishingPoly L' (Nat.zero_le _), Nat.sub_zero, trackEsymm_self] at hzero
  have hsign : (-1 : F) ^ A.card ≠ 0 := pow_ne_zero _ (by norm_num)
  have hprod0 := (mul_eq_zero.mp hzero).resolve_left hsign
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hL.ne_zero (e i).1) hprod0

/-- Every nonzero track is `(t, t - 1)`-admissible. -/
theorem isAdmissibleTrack_last {P : Type*} {t : ℕ} (ht : 1 ≤ t) {L : P → F}
    (hL : IsNonzeroTrack L) : IsAdmissibleTrack t ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ L := by
  rw [isAdmissibleTrack_iff]
  refine ⟨hL, fun A hAcard hRec ↦ ?_⟩
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
  let L' : Fin A.card → F := fun i ↦ L (e i).1
  have hTrack : IsTrack L' := (isTrack_iff L').mpr fun i₁ i₂ hEq ↦
    e.injective (Subtype.ext (hL.injective hEq))
  have hRec' : CanReconstructCoeff t ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ L' :=
    (canReconstructCoeff_fin_equiv t ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ L A e).mpr hRec
  exact not_canReconstructCoeff_of_le hTrack (Nat.le_sub_one_of_lt hAcard) hRec'

end AdmissibleTracks

/-! ### Section 3.1: Access Structure Characterizations -/

section AccessStructures

variable {F : Type*} [Field F] {P : Type*}

/-- For a nonzero track `L : P → F` and any secret index `j : Fin (t - 1)` (`t ≥ 2`), a coalition
`A : Finset P` is authorized in `imsssAccessStructure t L j` iff `A` can reconstruct coefficient
`a_j` (`main.tex:231, 300-312`). -/
theorem imsssAccessStructure_authorized_iff {t : ℕ} (ht : 2 ≤ t) {L : P → F}
    (hL : IsNonzeroTrack L) (j : Fin (t - 1)) (A : Finset P) :
    (imsssAccessStructure t L j).authorized A ↔
      CanReconstructCoeff t (liftSecretIdx j) (fun i : A ↦ L i.1) := by
  rw [imsssAccessStructure_authorized_iff_exists]
  by_cases hj0 : j.1 = 0
  · constructor
    · rintro ⟨B, hBmem, hBA⟩
      rw [mem_imsssMinimalSets_zero L hj0] at hBmem
      exact canReconstructCoeff_of_card_ge (hL.injective.injOn)
        (hBmem ▸ Finset.card_le_card hBA) _
    · intro hRec
      have hcard : t ≤ A.card := by
        by_contra hlt
        push Not at hlt
        have hjEq : liftSecretIdx j = ⟨0, by omega⟩ := Fin.ext (by simp [hj0])
        rw [hjEq] at hRec
        exact ((isAdmissibleTrack_iff t ⟨0, by omega⟩ L).mp
          (isAdmissibleTrack_zero (by omega) hL)).2 A hlt hRec
      obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hcard
      exact ⟨B, (mem_imsssMinimalSets_zero L hj0 B).mpr hBcard, hBA⟩
  · have hj_pos : 0 < (liftSecretIdx j : ℕ) := by
      rw [liftSecretIdx_val]
      exact Nat.pos_of_ne_zero hj0
    have hj_lt : (liftSecretIdx j : ℕ) < t - 1 := by
      rw [liftSecretIdx_val]
      exact j.2
    constructor
    · rintro ⟨B, hBmem, hBA⟩
      rw [mem_imsssMinimalSets_pos L hj0] at hBmem
      rcases hBmem with hUnext | hMinPriv
      · have hBcard := ((isUnextendedSubset_iff t _ L B).mp hUnext).1
        exact canReconstructCoeff_of_card_ge (hL.injective.injOn)
          (hBcard ▸ Finset.card_le_card hBA) _
      · have hBrec := ((isMinimalPrivilegedSubset_iff t _ L B).mp hMinPriv).1
        exact canReconstructCoeff_mono t _ L hBA
          ((isPrivilegedSubset_iff t _ L B).mp hBrec).2.2.2.2
    · intro hRec
      have hMin : ∃ B ⊆ A, CanReconstructCoeff t (liftSecretIdx j) (fun i : B ↦ L i.1) ∧
          ∀ C ⊂ B, ¬ CanReconstructCoeff t (liftSecretIdx j) (fun i : C ↦ L i.1) := by
        induction A using Finset.strongInduction with
        | H S ih =>
          by_cases hprop : ∀ C ⊂ S, ¬ CanReconstructCoeff t (liftSecretIdx j) (fun i : C ↦ L i.1)
          · exact ⟨S, Finset.Subset.rfl, hRec, hprop⟩
          · push Not at hprop
            obtain ⟨C, hCS, hCrec⟩ := hprop
            obtain ⟨B, hBC, hBrec, hBmin⟩ := ih C hCS hCrec
            exact ⟨B, hBC.trans hCS.subset, hBrec, hBmin⟩
      obtain ⟨B, hBA, hBrec, hBmin⟩ := hMin
      refine ⟨B, ?_, hBA⟩
      rw [mem_imsssMinimalSets_pos L hj0]
      by_cases hBcard : B.card < t
      · right
        rw [isMinimalPrivilegedSubset_iff, isPrivilegedSubset_iff]
        exact ⟨⟨hBcard, hj_pos, hj_lt, hL.injective.injOn, hBrec⟩, hBmin⟩
      · left
        have hBeq : B.card = t := by
          have hge : t ≤ B.card := Nat.le_of_not_lt hBcard
          by_contra hne
          have hgt : t < B.card := lt_of_le_of_ne hge (Ne.symm hne)
          obtain ⟨C, hCB, hCcard⟩ := Finset.exists_subset_card_eq hge
          have hCss : C ⊂ B := Finset.ssubset_iff_subset_ne.mpr
            ⟨hCB, fun hEq ↦ by rw [hEq] at hCcard; omega⟩
          exact hBmin C hCss (canReconstructCoeff_of_card_ge (hL.injective.injOn) (by omega) _)
        rw [isUnextendedSubset_iff]
        exact ⟨hBeq, hj_pos, hj_lt, hL.injective.injOn, hBmin⟩

/-- Every element of `imsssMinimalSets t L j` is genuinely a minimal authorized set of
`imsssAccessStructure t L j`, and conversely (`main.tex:231, 300-310`). -/
theorem imsssAccessStructure_isMinimalAuthorized_iff {t : ℕ} (ht : 2 ≤ t) {L : P → F}
    (hL : IsNonzeroTrack L) (j : Fin (t - 1)) (A : Finset P) :
    (imsssAccessStructure t L j).IsMinimalAuthorized A ↔ A ∈ imsssMinimalSets t L j := by
  rw [AccessStructure.IsMinimalAuthorized]
  simp only [imsssAccessStructure_authorized_iff ht hL j]
  by_cases hj0 : j.1 = 0
  · rw [mem_imsssMinimalSets_zero L hj0]
    have hjEq : liftSecretIdx j = ⟨0, by omega⟩ := Fin.ext (by simp [hj0])
    constructor
    · rintro ⟨hRec, hMin⟩
      have hge : t ≤ A.card := by
        by_contra hlt
        push Not at hlt
        rw [hjEq] at hRec
        exact ((isAdmissibleTrack_iff t ⟨0, by omega⟩ L).mp
          (isAdmissibleTrack_zero (by omega) hL)).2 A hlt hRec
      by_contra hne
      have hgt : t < A.card := lt_of_le_of_ne hge (Ne.symm hne)
      obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hge
      have hBss : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr
        ⟨hBA, fun hEq ↦ by rw [hEq] at hBcard; omega⟩
      exact hMin B hBss (canReconstructCoeff_of_card_ge (hL.injective.injOn) (by omega) _)
    · intro hcard
      refine ⟨canReconstructCoeff_of_card_ge (hL.injective.injOn) (by omega) _,
        fun B hBA hBrec ↦ ?_⟩
      have hBlt : B.card < t := hcard ▸ Finset.card_lt_card hBA
      rw [hjEq] at hBrec
      exact ((isAdmissibleTrack_iff t ⟨0, by omega⟩ L).mp
        (isAdmissibleTrack_zero (by omega) hL)).2 B hBlt hBrec
  · rw [mem_imsssMinimalSets_pos L hj0]
    have hj_pos : 0 < (liftSecretIdx j : ℕ) := by
      rw [liftSecretIdx_val]
      exact Nat.pos_of_ne_zero hj0
    have hj_lt : (liftSecretIdx j : ℕ) < t - 1 := by
      rw [liftSecretIdx_val]
      exact j.2
    constructor
    · rintro ⟨hRec, hMin⟩
      by_cases hlt : A.card < t
      · right
        rw [isMinimalPrivilegedSubset_iff, isPrivilegedSubset_iff]
        exact ⟨⟨hlt, hj_pos, hj_lt, hL.injective.injOn, hRec⟩, hMin⟩
      · left
        have hge : t ≤ A.card := Nat.le_of_not_lt hlt
        have heq : A.card = t := by
          by_contra hne
          have hgt : t < A.card := lt_of_le_of_ne hge (Ne.symm hne)
          obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq hge
          have hBss : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr
            ⟨hBA, fun hEq ↦ by rw [hEq] at hBcard; omega⟩
          exact hMin B hBss (canReconstructCoeff_of_card_ge (hL.injective.injOn) (by omega) _)
        rw [isUnextendedSubset_iff]
        exact ⟨heq, hj_pos, hj_lt, hL.injective.injOn, hMin⟩
    · rintro (hUnext | hMinPriv)
      · obtain ⟨hcard, _, _, _, hMin⟩ := (isUnextendedSubset_iff t _ L A).mp hUnext
        exact ⟨canReconstructCoeff_of_card_ge (hL.injective.injOn) (by omega) _, hMin⟩
      · obtain ⟨hPriv, hMin⟩ := (isMinimalPrivilegedSubset_iff t _ L A).mp hMinPriv
        exact ⟨((isPrivilegedSubset_iff t _ L A).mp hPriv).2.2.2.2, hMin⟩

/-- The literal generating family `imsssLiteralMinimalSets` (`main.tex:305-307`) generates the
exact same monotone access structure as `imsssMinimalSets`. -/
theorem ofSets_imsssLiteralMinimalSets_eq {t : ℕ} (ht : 2 ≤ t) {L : P → F}
    (hL : IsNonzeroTrack L) (j : Fin (t - 1)) :
    AccessStructure.ofSets (imsssLiteralMinimalSets t L j) = imsssAccessStructure t L j := by
  ext A
  rw [AccessStructure.ofSets_authorized_iff, imsssAccessStructure_authorized_iff ht hL j]
  by_cases hj0 : j.1 = 0
  · rw [← imsssAccessStructure_authorized_iff ht hL j, imsssAccessStructure_authorized_iff_exists]
    simp only [mem_imsssLiteralMinimalSets_zero L hj0, mem_imsssMinimalSets_zero L hj0]
  · constructor
    · rintro ⟨B, hBmem, hBA⟩
      rw [mem_imsssLiteralMinimalSets_pos L hj0] at hBmem
      rcases hBmem with hUnext | hPriv
      · have hBcard := ((isUnextendedSubset_iff t _ L B).mp hUnext).1
        exact canReconstructCoeff_of_card_ge (hL.injective.injOn)
          (hBcard ▸ Finset.card_le_card hBA) _
      · exact canReconstructCoeff_mono t _ L hBA
          ((isPrivilegedSubset_iff t _ L B).mp hPriv).2.2.2.2
    · intro hRec
      have hAuth : (imsssAccessStructure t L j).authorized A :=
        (imsssAccessStructure_authorized_iff ht hL j A).mpr hRec
      obtain ⟨B, hBmem, hBA⟩ := (imsssAccessStructure_authorized_iff_exists t L j A).mp hAuth
      refine ⟨B, ?_, hBA⟩
      rw [mem_imsssMinimalSets_pos L hj0] at hBmem
      rw [mem_imsssLiteralMinimalSets_pos L hj0]
      exact hBmem.imp id fun hMin ↦ ((isMinimalPrivilegedSubset_iff t _ L B).mp hMin).1

end AccessStructures

end Papers.arxiv_1212_5983

end

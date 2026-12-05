module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afonso S. Bandeira, Edgar Dobriban, Dustin
   G. Mixon, William F. Sawin, "Certifying the restricted isometry property is hard",
   arXiv:1204.1580 (v2), https://arxiv.org/abs/1204.1580, DOI:
   https://doi.org/10.1109/TIT.2013.2248414. Public domain dedication under CC Public Domain
   (https://creativecommons.org/licenses/publicdomain/), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Computability.Complexity.Partition
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_1204_1580.BinaryArithPolyTime
public import Papers.arxiv_1204_1580.Defs
public import Papers.arxiv_1204_1580.OneInThreeSATSpark

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Eval.Subring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Khachiyan Vandermonde Reduction from `Partition` to Bounded-Entry `Spark`

Formalizes Khachiyan's (1995) Vandermonde reduction cited in Section 2 (`Problem 3`) of
`rip_np_hard.tex`:

- `sumVandermondeMatrix`: `m × m` Vandermonde-type matrix whose `(r, j)` entry is `t_j ^ r` for
  `r < m - 1` and `t_j ^ m` for `r = m - 1`, satisfying
  `det (sumVandermondeMatrix t) = (∑ j, t j) * det (vandermonde t)`.
- `padIdentityMatrix`: direct-sum padding with `I_L` preserving `K`-column linear dependence and
  bounding `maxEntryAbs`.
- `khachiyanNode`, `partitionToSpark`: explicit deterministic map sending positive two-way
  `Partition` instances `ds` to `SparkInstance`s with polynomial entry bit-length.
- `partitionToSpark_mem_sparkLanguage_iff`, `partitionToSpark_mem_boundedSparkLanguage_iff`:
  exact reduction correctness for every polynomial `p` with `∀ x, x ≤ p.eval x`.

## Main declarations

- `Papers.arxiv_1204_1580.sumVandermondeMatrix`
- `Papers.arxiv_1204_1580.det_sumVandermondeMatrix`
- `Papers.arxiv_1204_1580.padIdentityMatrix`
- `Papers.arxiv_1204_1580.khachiyanNode`
- `Papers.arxiv_1204_1580.partitionToSpark`
- `Papers.arxiv_1204_1580.partitionToSpark_mem_boundedSparkLanguage_iff`

## Source correspondence

- `rip_np_hard.tex`:
  - `\label{prob.spark}` (`Problem 3`, lines 96--106): Khachiyan's subset-sum to integer-matrix
    `Spark` reduction with polynomial entry bit-length.
-/

@[expose] public section

namespace Papers.arxiv_1204_1580

open scoped Matrix BigOperators
open Computability

/-! ### Section 1: Sum-Plus-Vandermonde Determinant Identity -/

/-- `m × m` Vandermonde matrix with exponent `m - 1` replaced by `m` in the final row:
entry `(r, j)` is `t j ^ r` for `r < m - 1` and `t j ^ m` for `r = m - 1`. -/
def sumVandermondeMatrix {R : Type*} [CommRing R] {m : ℕ} (t : Fin m → R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun r j ↦ (t j) ^ (if r.1 + 1 = m then m else r.1)

@[simp] lemma sumVandermondeMatrix_apply {R : Type*} [CommRing R] {m : ℕ} (t : Fin m → R)
    (r j : Fin m) :
    sumVandermondeMatrix t r j = (t j) ^ (if r.1 + 1 = m then m else r.1) := rfl

private lemma monic_linear_prod_coeffs {R : Type*} [CommRing R] {m : ℕ} (t : Fin m → R)
    (s : Finset (Fin m)) :
    let P : Polynomial R := ∏ j ∈ s, (Polynomial.X - Polynomial.C (t j))
    (∀ d > s.card, P.coeff d = 0) ∧
    P.coeff s.card = 1 ∧
    (1 ≤ s.card → P.coeff (s.card - 1) = - ∑ j ∈ s, t j) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun d hd ↦ ?_, by simp, fun h ↦ by simp at h⟩
    simp only [Finset.prod_empty, Finset.card_empty] at hd ⊢
    rw [Polynomial.coeff_one, ite_eq_right (by omega)]
  | insert a s ha ih =>
    obtain ⟨hdeg, hlead, hsub⟩ := ih
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hmul_coeff : ∀ d, ((Polynomial.X - Polynomial.C (t a)) *
        ∏ j ∈ s, (Polynomial.X - Polynomial.C (t j))).coeff d =
        (if d = 0 then 0 else (∏ j ∈ s, (Polynomial.X - Polynomial.C (t j))).coeff (d - 1)) -
        t a * (∏ j ∈ s, (Polynomial.X - Polynomial.C (t j))).coeff d := by
      intro d
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases d with
      | zero => simp
      | succ d => simp
    refine ⟨fun d hd ↦ ?_, ?_, fun _ ↦ ?_⟩
    · rw [hmul_coeff, ite_eq_right (by omega), hdeg (d - 1) (by omega), hdeg d (by omega)]
      ring
    · rw [hmul_coeff, ite_eq_right (by omega), Nat.add_sub_cancel, hlead,
        hdeg (s.card + 1) (by omega)]
      ring
    · rw [Nat.add_sub_cancel, hmul_coeff, Finset.sum_insert ha]
      rcases eq_or_ne s.card 0 with h0 | hpos
      · rw [h0, ite_eq_left rfl]
        have hs0 : s = ∅ := Finset.card_eq_zero.mp h0
        subst hs0
        simp
      · rw [ite_eq_right hpos, hsub (by omega), hlead]
        ring

/-- Determinant of `sumVandermondeMatrix t` equals `(∑ j, t j) * (Matrix.vandermonde t).det`. -/
theorem det_sumVandermondeMatrix {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (t : Fin m → R) :
    (sumVandermondeMatrix t).det = (∑ j : Fin m, t j) * (Matrix.vandermonde t).det := by
  let last : Fin m := ⟨m - 1, by omega⟩
  let P : Polynomial R := ∏ j : Fin m, (Polynomial.X - Polynomial.C (t j))
  obtain ⟨hdeg, hlead, hsub⟩ := monic_linear_prod_coeffs t Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hdeg hlead hsub
  have hrow_eq :
      sumVandermondeMatrix t =
        (Matrix.vandermonde t)ᵀ.updateRow last
          ((∑ j : Fin m, t j) • (Matrix.vandermonde t)ᵀ last +
            ∑ r ∈ Finset.univ.erase last, (-P.coeff r.1) • (Matrix.vandermonde t)ᵀ r) := by
    ext r j
    by_cases hrl : r = last
    · subst hrl
      rw [Matrix.updateRow_self]
      have hlast_cond : (last.1 + 1 = m) := by dsimp only [last]; omega
      simp only [sumVandermondeMatrix_apply, hlast_cond, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
        Matrix.transpose_apply, Matrix.vandermonde_apply, smul_eq_mul, Finset.sum_apply, neg_mul]
      have heval0 : Polynomial.eval (t j) P = 0 := by
        dsimp only [P]
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      have hexpand : Polynomial.eval (t j) P =
          ∑ k ∈ Finset.range (m + 1), P.coeff k * (t j) ^ k := by
        rw [Polynomial.eval_eq_sum]
        refine Finset.sum_subset (fun d hd ↦ Finset.mem_range.mpr ?_) (fun d _ hd ↦ by
          simp [Polynomial.notMem_support_iff.mp hd])
        by_contra hge
        exact Polynomial.mem_support_iff.mp hd (hdeg d (by omega))
      rw [hexpand, Finset.sum_range_succ, hlead, one_mul] at heval0
      have hsplit_range : ∑ k ∈ Finset.range m, P.coeff k * (t j) ^ k =
          P.coeff (m - 1) * (t j) ^ (m - 1) +
            ∑ r ∈ Finset.univ.erase last, P.coeff r.1 * (t j) ^ r.1 := by
        have hsum_fin : ∑ k ∈ Finset.range m, P.coeff k * (t j) ^ k =
            ∑ r : Fin m, P.coeff r.1 * (t j) ^ r.1 :=
          (Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff k * (t j) ^ k) m).symm
        rw [hsum_fin, ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
      rw [hsplit_range, hsub hm, neg_mul] at heval0
      rw [Finset.sum_neg_distrib]
      have hgoal : (t j) ^ m = (∑ i : Fin m, t i) * (t j) ^ last.1 -
          ∑ r ∈ Finset.univ.erase last, P.coeff r.1 * (t j) ^ r.1 := by
        dsimp only [last]
        linear_combination heval0
      simpa only [sub_eq_add_neg] using hgoal
    · rw [Matrix.updateRow_ne hrl]
      have hnot_last : r.1 + 1 ≠ m := by
        intro heq
        apply hrl
        ext
        exact Nat.eq_sub_of_add_eq heq
      simp [sumVandermondeMatrix_apply, hnot_last, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hdet_aux : ∀ (s : Finset (Fin m)), last ∉ s →
      ((Matrix.vandermonde t)ᵀ.updateRow last
        ((∑ j : Fin m, t j) • (Matrix.vandermonde t)ᵀ last +
          ∑ r ∈ s, (-P.coeff r.1) • (Matrix.vandermonde t)ᵀ r)).det =
      (∑ j : Fin m, t j) * (Matrix.vandermonde t).det := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      simp [Matrix.det_updateRow_smul, Matrix.det_transpose]
    | @insert r s hr_not ih =>
      intro hlast_not
      have hrl : last ≠ r := fun h ↦ hlast_not (h ▸ Finset.mem_insert_self r s)
      have hlast_s : last ∉ s := fun h ↦ hlast_not (Finset.mem_insert_of_mem h)
      rw [Finset.sum_insert hr_not, ← add_assoc, add_right_comm]
      have hstep := Matrix.det_updateRow_add_smul_self
        ((Matrix.vandermonde t)ᵀ.updateRow last
          ((∑ j : Fin m, t j) • (Matrix.vandermonde t)ᵀ last +
            ∑ k ∈ s, (-P.coeff k.1) • (Matrix.vandermonde t)ᵀ k))
        hrl (-P.coeff r.1)
      rw [Matrix.updateRow_idem, Matrix.updateRow_self, Matrix.updateRow_ne hrl.symm] at hstep
      exact hstep.trans (ih hlast_s)
  rw [hrow_eq]
  exact hdet_aux (Finset.univ.erase last) (Finset.univ.notMem_erase last)

/-- When `t : Fin m → ℚ` has pairwise distinct entries (`1 ≤ m`), the columns of
`sumVandermondeMatrix t` are linearly dependent if and only if `∑ j, t j = 0`. -/
theorem sumVandermonde_not_linearIndependent_iff {m : ℕ} (hm : 1 ≤ m) {t : Fin m → ℚ}
    (hinj : Function.Injective t) :
    ¬ LinearIndependent ℚ (sumVandermondeMatrix t).col ↔ ∑ j : Fin m, t j = 0 := by
  have hli_det : LinearIndependent ℚ (sumVandermondeMatrix t).col ↔
      (sumVandermondeMatrix t).det ≠ 0 := by
    rw [Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [hli_det, det_sumVandermondeMatrix hm, not_ne_iff, mul_eq_zero]
  have hvand : (Matrix.vandermonde t).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  exact ⟨fun h ↦ h.resolve_right hvand, fun h ↦ Or.inl h⟩

/-! ### Section 2: Direct-Sum Identity Padding Invariance -/

/-- Pad an integer matrix `Ψ₀ : Matrix (Fin M₀) (Fin N₀) ℤ` by `L` extra rows and `L` extra
columns forming an identity block `I_L`. -/
def padIdentityMatrix {M₀ N₀ : ℕ} (Ψ₀ : Matrix (Fin M₀) (Fin N₀) ℤ) (L : ℕ) :
    Matrix (Fin (M₀ + L)) (Fin (N₀ + L)) ℤ :=
  Matrix.of fun r j ↦
    if hr : r.1 < M₀ then
      if hj : j.1 < N₀ then Ψ₀ ⟨r.1, hr⟩ ⟨j.1, hj⟩ else 0
    else
      if _hj : j.1 < N₀ then 0 else if r.1 - M₀ = j.1 - N₀ then 1 else 0

/-- Definitional unfolding of `padIdentityMatrix`. -/
lemma padIdentityMatrix_def {M₀ N₀ : ℕ} (Ψ₀ : Matrix (Fin M₀) (Fin N₀) ℤ) (L : ℕ) :
    padIdentityMatrix Ψ₀ L =
      Matrix.of fun r j ↦
        if hr : r.1 < M₀ then
          if hj : j.1 < N₀ then Ψ₀ ⟨r.1, hr⟩ ⟨j.1, hj⟩ else 0
        else
          if _hj : j.1 < N₀ then 0 else if r.1 - M₀ = j.1 - N₀ then 1 else 0 := rfl

lemma maxEntryAbs_padIdentityMatrix_le {M₀ N₀ : ℕ} (Ψ₀ : Matrix (Fin M₀) (Fin N₀) ℤ) (L : ℕ) :
    maxEntryAbs (padIdentityMatrix Ψ₀ L) ≤ max (maxEntryAbs Ψ₀) 1 := by
  apply Finset.sup_le
  rintro ⟨r, j⟩ _
  dsimp only [padIdentityMatrix, Matrix.of_apply]
  split_ifs
  · exact (natAbs_le_maxEntryAbs Ψ₀ _ _).trans (le_max_left _ _)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact le_max_right _ _
  · exact Nat.zero_le _

/-- Padding by `I_L` preserves existence of `K` linearly dependent columns (`1 ≤ K ≤ N₀`). -/
theorem padIdentity_exists_dep_iff {M₀ N₀ : ℕ} (Ψ₀ : Matrix (Fin M₀) (Fin N₀) ℤ) (L K : ℕ)
    (hK1 : 1 ≤ K) (hKN₀ : K ≤ N₀) :
    (∃ S : Finset (Fin (N₀ + L)), S.card = K ∧
      ¬ LinearIndependent ℚ
        (fun j : S ↦ ((padIdentityMatrix Ψ₀ L).map (Int.cast : ℤ → ℚ)).col j.1)) ↔
    (∃ S₀ : Finset (Fin N₀), S₀.card = K ∧
      ¬ LinearIndependent ℚ (fun j : S₀ ↦ (Ψ₀.map (Int.cast : ℤ → ℚ)).col j.1)) := by
  constructor
  · rintro ⟨S, hScard, hdep⟩
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨c, hsum, j₀, hj₀⟩ := hdep
    have hkill_high : ∀ j : S, N₀ ≤ j.1.1 → c j = 0 := by
      intro j hjN
      have hr : M₀ + (j.1.1 - N₀) < M₀ + L := by omega
      have hrow := congr_fun hsum ⟨M₀ + (j.1.1 - N₀), hr⟩
      rw [Finset.sum_apply, Finset.sum_eq_single j] at hrow
      · simp only [Pi.smul_apply, Matrix.col_apply, Matrix.map_apply, padIdentityMatrix,
          Matrix.of_apply, show ¬ M₀ + (j.1.1 - N₀) < M₀ by omega, dite_false,
          show ¬ j.1.1 < N₀ by omega, Nat.add_sub_cancel_left, ↓reduceIte, Int.cast_one,
          smul_eq_mul, mul_one] at hrow
        exact hrow
      · intro k _ hkj
        simp only [Pi.smul_apply, Matrix.col_apply, Matrix.map_apply, padIdentityMatrix,
          Matrix.of_apply, show ¬ M₀ + (j.1.1 - N₀) < M₀ by omega, dite_false,
          Nat.add_sub_cancel_left, smul_eq_mul]
        by_cases hkN : k.1.1 < N₀
        · simp [hkN]
        · have hne : j.1.1 - N₀ ≠ k.1.1 - N₀ := by
            intro heq
            apply hkj
            ext
            omega
          simp [hkN, hne]
      · intro hnot; exact (hnot (Finset.mem_univ j)).elim
    have hj₀_lt : j₀.1.1 < N₀ := by
      by_contra hge
      exact hj₀ (hkill_high j₀ (by omega))
    let Slow : Finset S := Finset.univ.filter fun j : S ↦ j.1.1 < N₀
    let toN₀ : S → Fin N₀ := fun j ↦ if hj : j.1.1 < N₀ then ⟨j.1.1, hj⟩ else ⟨0, by omega⟩
    let S₀ : Finset (Fin N₀) := Slow.image toN₀
    have htoN₀_inj : Set.InjOn toN₀ (Slow : Set S) := by
      intro a ha b hb hab
      have ha' : a.1.1 < N₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
      have hb' : b.1.1 < N₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
      simp only [toN₀, ha', hb', dite_true, Fin.mk.injEq] at hab
      ext
      exact hab
    have hS₀_card : S₀.card ≤ K := by
      calc S₀.card ≤ Slow.card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset S).card := Finset.card_filter_le _ _
        _ = Fintype.card S := Finset.card_univ
        _ = S.card := Fintype.card_coe S
        _ = K := hScard
    have hS₀_dep : ¬ LinearIndependent ℚ (fun j : S₀ ↦ (Ψ₀.map (Int.cast : ℤ → ℚ)).col j.1) := by
      rw [Fintype.not_linearIndependent_iff]
      let lift : S₀ → S := fun k ↦
        ⟨⟨k.1.1, by omega⟩, by
          obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp k.2
          have hj' : j.1.1 < N₀ := (Finset.mem_filter.mp hj).2
          simp only [toN₀, hj', dite_true] at hjk
          have heq : (⟨k.1.1, by omega⟩ : Fin (N₀ + L)) = j.1 := by
            ext; exact (congrArg Fin.val hjk).symm
          rw [heq]; exact j.2⟩
      have hlift_toN₀ : ∀ (j : S) (hj : j ∈ Slow),
          lift ⟨toN₀ j, Finset.mem_image_of_mem toN₀ hj⟩ = j := by
        intro j hj
        have hj' : j.1.1 < N₀ := (Finset.mem_filter.mp hj).2
        ext
        simp [lift, toN₀, hj']
      let k₀ : S₀ := ⟨toN₀ j₀, Finset.mem_image_of_mem toN₀
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_lt⟩)⟩
      refine ⟨fun k ↦ c (lift k), ?_, k₀, ?_⟩
      · ext r
        have hrow := congr_fun hsum ⟨r.1, by omega⟩
        rw [Finset.sum_apply] at hrow ⊢
        have hsum_low : ∑ j ∈ Slow,
            (c j • ((padIdentityMatrix Ψ₀ L).map (Int.cast : ℤ → ℚ)).col j.1) ⟨r.1, by omega⟩ =
            ∑ j : S,
              (c j • ((padIdentityMatrix Ψ₀ L).map (Int.cast : ℤ → ℚ)).col j.1)
                ⟨r.1, by omega⟩ := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
          have hjN : N₀ ≤ j.1.1 := by
            simp only [Slow, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
          rw [hkill_high j hjN, zero_smul, Pi.zero_apply]
        have hsum_img : ∑ k : S₀, (c (lift k) • (Ψ₀.map (Int.cast : ℤ → ℚ)).col k.1) r =
            ∑ j ∈ Slow,
              (c j • ((padIdentityMatrix Ψ₀ L).map (Int.cast : ℤ → ℚ)).col j.1)
                ⟨r.1, by omega⟩ := by
          symm
          refine Finset.sum_bij (fun (j : S) (hj : j ∈ Slow) ↦
              (⟨toN₀ j, Finset.mem_image_of_mem toN₀ hj⟩ : S₀))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun a ha b hb h ↦ htoN₀_inj ha hb (congrArg Subtype.val h))
            (fun k _ ↦ by
              obtain ⟨j, hj, hjk⟩ := Finset.mem_image.mp k.2
              exact ⟨j, hj, Subtype.ext hjk⟩)
            (fun j hj ↦ by
              have hj' : j.1.1 < N₀ := (Finset.mem_filter.mp hj).2
              have hlj : lift ⟨toN₀ j, Finset.mem_image_of_mem toN₀ hj⟩ = j := hlift_toN₀ j hj
              rw [hlj]
              simp only [Pi.smul_apply, Matrix.col_apply, Matrix.map_apply, padIdentityMatrix,
                Matrix.of_apply, r.2, hj', dite_true, smul_eq_mul, toN₀])
        rw [hsum_img, hsum_low, hrow]
        rfl
      · dsimp only
        have hlk₀ : lift k₀ = j₀ :=
          hlift_toN₀ j₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_lt⟩)
        rw [hlk₀]; exact hj₀
    obtain ⟨T₀, hS₀T₀, hT₀card⟩ :=
      Finset.exists_superset_card_eq hS₀_card (by rw [Fintype.card_fin]; exact hKN₀)
    refine ⟨T₀, hT₀card, fun hT₀li ↦ hS₀_dep ?_⟩
    let emb : S₀ → T₀ := fun j ↦ ⟨j.1, hS₀T₀ j.2⟩
    exact hT₀li.comp emb fun a b hab ↦ Subtype.ext (Subtype.mk.inj hab)
  · rintro ⟨S₀, hS₀card, hdep⟩
    let emb : Fin N₀ ↪ Fin (N₀ + L) := ⟨fun j ↦ ⟨j.1, by omega⟩, fun a b h ↦ by
      ext; exact Fin.mk.inj h⟩
    refine ⟨S₀.map emb, by simp [hS₀card], fun hli ↦ ?_⟩
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨c, hsum, k₀, hk₀⟩ := hdep
    let e : S₀ ≃ ↥(S₀.map emb) :=
      { toFun := fun k ↦ ⟨emb k.1, Finset.mem_map_of_mem emb k.2⟩
        invFun := fun j ↦ ⟨⟨j.1.1, by
          obtain ⟨a, _, haj⟩ := Finset.mem_map.mp j.2
          have ha_lt : a.1 < N₀ := a.2
          have : a.1 = j.1.1 := congrArg Fin.val haj
          omega⟩, by
          obtain ⟨a, ha, haj⟩ := Finset.mem_map.mp j.2
          have ha_lt : a.1 < N₀ := a.2
          have : a.1 = j.1.1 := congrArg Fin.val haj
          have ha_eq : (⟨j.1.1, by omega⟩ : Fin N₀) = a := by
            ext; exact this.symm
          rw [ha_eq]; exact ha⟩
        left_inv := fun k ↦ by ext; rfl
        right_inv := fun j ↦ by ext; rfl }
    have hdep' : ¬ LinearIndependent ℚ
        (fun j : ↥(S₀.map emb) ↦ ((padIdentityMatrix Ψ₀ L).map (Int.cast : ℤ → ℚ)).col j.1) := by
      rw [Fintype.not_linearIndependent_iff]
      refine ⟨fun j ↦ c (e.symm j), ?_, e k₀, ?_⟩
      · ext r
        rw [Finset.sum_apply, ← Equiv.sum_comp e]
        by_cases hr : r.1 < M₀
        · have hrow := congr_fun hsum ⟨r.1, hr⟩
          rw [Finset.sum_apply] at hrow
          convert hrow using 2 with k
          have hlt : (e k).1.1 < N₀ := k.1.2
          simp only [Equiv.symm_apply_apply, Matrix.col_apply, Matrix.map_apply,
            padIdentityMatrix, Matrix.of_apply, hr, hlt, ↓reduceDIte, Pi.smul_apply,
            smul_eq_mul, mul_eq_mul_left_iff]
          left
          rfl
        · refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hlt : (e k).1.1 < N₀ := k.1.2
          simp only [Equiv.symm_apply_apply, Matrix.col_apply, Matrix.map_apply,
            padIdentityMatrix, Matrix.of_apply, hr, hlt, ↓reduceDIte, Int.cast_zero,
            Pi.smul_apply, smul_eq_mul, mul_zero]
      · simpa only [Equiv.symm_apply_apply] using hk₀
    exact hdep' hli

/-! ### Section 3: Khachiyan Vandermonde Reduction from `posPartitionLanguage` -/

/-- Khachiyan's `2 * n` integer nodes for a positive weight list `ds : List ℕ` (`n = ds.length`):
- For `i < n - 1`: `t_{i, 0} = B ^ (i + 1) - d_i` and `t_{i, 1} = B ^ (i + 1) + d_i`,
- For `i = n - 1`: `t_{n - 1, 0} = -S_off - d_{n - 1}` and `t_{n - 1, 1} = -S_off + d_{n - 1}`,
where `B = 2 * ds.sum + 2` and `S_off = ∑_{k=0}^{n-2} B ^ (k + 1)`. -/
def khachiyanNode (ds : List ℕ) (i : Fin ds.length) (b : Fin 2) : ℤ :=
  let n := ds.length
  let B : ℤ := 2 * (ds.sum : ℤ) + 2
  let sOff : ℤ := ∑ k ∈ Finset.range (n - 1), B ^ (k + 1)
  let d : ℤ := (ds[i.1] : ℤ)
  if i.1 + 1 < n then
    B ^ (i.1 + 1) + (if b.1 = 0 then -d else d)
  else
    -sOff + (if b.1 = 0 then -d else d)

/-- Definitional unfolding of `khachiyanNode`. -/
lemma khachiyanNode_def (ds : List ℕ) (i : Fin ds.length) (b : Fin 2) :
    khachiyanNode ds i b =
      let n := ds.length
      let B : ℤ := 2 * (ds.sum : ℤ) + 2
      let sOff : ℤ := ∑ k ∈ Finset.range (n - 1), B ^ (k + 1)
      let d : ℤ := (ds[i.1] : ℤ)
      if i.1 + 1 < n then
        B ^ (i.1 + 1) + (if b.1 = 0 then -d else d)
      else
        -sOff + (if b.1 = 0 then -d else d) := rfl

/-- Unpadded `n × (2 * n)` sum-Vandermonde integer matrix on `khachiyanNode ds`. -/
def khachiyanCoreMatrix (ds : List ℕ) : Matrix (Fin ds.length) (Fin (2 * ds.length)) ℤ :=
  Matrix.of fun r j ↦
    if hj : j.1 < 2 * ds.length then
      let node := khachiyanNode ds ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt j.1 (by decide)⟩
      node ^ (if r.1 + 1 = ds.length then ds.length else r.1)
    else 0

/-- Definitional unfolding of `khachiyanCoreMatrix`. -/
lemma khachiyanCoreMatrix_def (ds : List ℕ) :
    khachiyanCoreMatrix ds =
      Matrix.of fun r j ↦
        if hj : j.1 < 2 * ds.length then
          let node := khachiyanNode ds ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt j.1 (by decide)⟩
          node ^ (if r.1 + 1 = ds.length then ds.length else r.1)
        else 0 := rfl

/-- Padding size `L = (2 * (encodeBinaryNatList ds).length + 2) * ds.length ^ 2 + 1` ensuring
every entry of `partitionToSpark ds` is bounded by `2 ^ (M + N)`. -/
def khachiyanPadSize (ds : List ℕ) : ℕ :=
  (2 * (encodeBinaryNatList ds).length + 2) * ds.length ^ 2 + 1

/-- Definitional unfolding of `khachiyanPadSize`. -/
lemma khachiyanPadSize_def (ds : List ℕ) :
    khachiyanPadSize ds = (2 * (encodeBinaryNatList ds).length + 2) * ds.length ^ 2 + 1 := rfl

/-- Deterministic polynomial-time reduction `partitionToSpark : List ℕ → SparkInstance`
reducing `posPartitionLanguage` to `boundedSparkLanguage p`. -/
def partitionToSpark (ds : List ℕ) : SparkInstance :=
  if decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) then
    let n := ds.length
    let L := khachiyanPadSize ds
    { M := n + L
      N := 2 * n + L
      Ψ := padIdentityMatrix (khachiyanCoreMatrix ds) L
      K := n }
  else
    noSparkInstance

/-- Definitional unfolding of `partitionToSpark`. -/
lemma partitionToSpark_def (ds : List ℕ) :
    partitionToSpark ds =
      if decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d) then
        let n := ds.length
        let L := khachiyanPadSize ds
        { M := n + L
          N := 2 * n + L
          Ψ := padIdentityMatrix (khachiyanCoreMatrix ds) L
          K := n }
      else
        noSparkInstance := rfl

private lemma khachiyanNode_injective {ds : List ℕ} (hn2 : 2 ≤ ds.length)
    (hpos : ∀ d ∈ ds, 1 ≤ d) :
    Function.Injective fun j : Fin (2 * ds.length) ↦
      khachiyanNode ds ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt j.1 (by decide)⟩ := by
  let n := ds.length
  let W : ℤ := (ds.sum : ℤ)
  let B : ℤ := 2 * W + 2
  have hW_pos : 1 ≤ W := by
    have h0 : ds[0] ∈ ds := List.getElem_mem (by omega)
    have hd0 : 1 ≤ ds[0] := hpos _ h0
    have hle : ds[0] ≤ ds.sum := List.le_sum_of_mem h0
    dsimp only [W]; omega
  have hB_ge : 4 ≤ B := by dsimp only [B]; omega
  have hd_bounds : ∀ i : Fin n, 1 ≤ (ds[i.1] : ℤ) ∧ (ds[i.1] : ℤ) ≤ W := by
    intro i
    have hi : ds[i.1] ∈ ds := List.getElem_mem i.2
    exact ⟨Nat.cast_le.mpr (hpos _ hi), Nat.cast_le.mpr (List.le_sum_of_mem hi)⟩
  have hpow_mono : ∀ a b : ℕ, a ≤ b → B ^ a ≤ B ^ b := fun a b hab ↦
    pow_le_pow_right₀ (by omega) hab
  have hpow_gap : ∀ k : ℕ, B ^ (k + 1) + W < B ^ (k + 2) - W := by
    intro k
    have h1 : B ≤ B ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ B) (by omega : 1 ≤ k + 1)
    have hexp : B ^ (k + 2) = B * B ^ (k + 1) := by rw [pow_succ']
    rw [hexp]
    nlinarith
  have hsOff_ge : B ≤ ∑ k ∈ Finset.range (n - 1), B ^ (k + 1) := by
    have hmem : 0 ∈ Finset.range (n - 1) := Finset.mem_range.mpr (by dsimp only [n]; omega)
    calc B = B ^ (0 + 1) := by ring
      _ ≤ ∑ k ∈ Finset.range (n - 1), B ^ (k + 1) :=
        Finset.single_le_sum (f := fun k ↦ B ^ (k + 1))
          (fun k _ ↦ pow_nonneg (by omega) (k + 1)) hmem
  have hne_of_lt : ∀ j₁ j₂ : Fin (2 * ds.length), j₁ < j₂ →
      khachiyanNode ds ⟨j₁.1 / 2, by omega⟩ ⟨j₁.1 % 2, Nat.mod_lt j₁.1 (by decide)⟩ ≠
      khachiyanNode ds ⟨j₂.1 / 2, by omega⟩ ⟨j₂.1 % 2, Nat.mod_lt j₂.1 (by decide)⟩ := by
    intro j₁ j₂ hlt
    have hlt_val : j₁.1 < j₂.1 := hlt
    set i₁ := j₁.1 / 2
    set b₁ := j₁.1 % 2
    set i₂ := j₂.1 / 2
    set b₂ := j₂.1 % 2
    have hi_le : i₁ ≤ i₂ := Nat.div_le_div_right (le_of_lt hlt_val)
    rcases eq_or_lt_of_le hi_le with hieq | hilt
    · apply ne_of_lt
      have hb_lt : b₁ < b₂ := by omega
      have hb1 : b₁ = 0 := by omega
      have hb2 : b₂ = 1 := by omega
      have hd_pos : 1 ≤ (ds[j₂.1 / 2] : ℤ) := by
        exact_mod_cast hpos _ (List.getElem_mem (by omega))
      dsimp only [khachiyanNode, i₁, b₁, i₂, b₂] at hieq hb1 hb2 ⊢
      simp only [hieq, hb1, hb2, ↓reduceIte, one_ne_zero]
      split_ifs <;> omega
    · have hlast_neg : ∀ (b : Fin 2),
          khachiyanNode ds ⟨n - 1, by omega⟩ b ≤ -W - 2 := by
        intro b
        dsimp only [khachiyanNode]
        have hnot : ¬ (n - 1 + 1 < n) := by dsimp only [n]; omega
        rw [ite_eq_right hnot]
        have hd_le := (hd_bounds ⟨n - 1, by omega⟩).2
        split_ifs <;> dsimp only [B, W, n] at hsOff_ge hd_le ⊢ <;> omega
      have hlow_range : ∀ (i : Fin n) (hi : i.1 + 1 < n) (b : Fin 2),
          B ^ (i.1 + 1) - W ≤ khachiyanNode ds i b ∧ khachiyanNode ds i b ≤ B ^ (i.1 + 1) + W := by
        intro i hi b
        dsimp only [khachiyanNode]
        rw [ite_eq_left hi]
        have hd_b := hd_bounds i
        split_ifs <;> dsimp only [B, W] at hd_b ⊢ <;> omega
      by_cases hi₂_last : i₂ + 1 < n
      · apply ne_of_lt
        have hi₁_last : i₁ + 1 < n := by omega
        have h1 := (hlow_range ⟨i₁, by omega⟩ hi₁_last ⟨b₁, Nat.mod_lt _ (by decide)⟩).2
        have h2 := (hlow_range ⟨i₂, by omega⟩ hi₂_last ⟨b₂, Nat.mod_lt _ (by decide)⟩).1
        have hgap := hpow_gap i₁
        have hmon : B ^ (i₁ + 2) ≤ B ^ (i₂ + 1) := hpow_mono (i₁ + 2) (i₂ + 1) (by omega)
        change khachiyanNode ds ⟨i₁, by omega⟩ ⟨b₁, Nat.mod_lt _ (by decide)⟩ <
          khachiyanNode ds ⟨i₂, by omega⟩ ⟨b₂, Nat.mod_lt _ (by decide)⟩
        dsimp only [B, W] at h1 h2 hmon hgap ⊢
        omega
      · apply ne_of_gt
        have hi₂_eq : i₂ = n - 1 := by dsimp only [n] at hi₂_last ⊢; omega
        have hi₁_last : i₁ + 1 < n := by dsimp only [n] at hi₂_last ⊢; omega
        have h1 := (hlow_range ⟨i₁, by omega⟩ hi₁_last ⟨b₁, Nat.mod_lt _ (by decide)⟩).1
        have h2 : khachiyanNode ds ⟨i₂, by omega⟩ ⟨b₂, Nat.mod_lt _ (by decide)⟩ ≤ -W - 2 := by
          convert hlast_neg ⟨b₂, Nat.mod_lt _ (by decide)⟩ using 2
          ext; exact hi₂_eq
        have hB1 : B ≤ B ^ (i₁ + 1) := by
          simpa using pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ B) (by omega : 1 ≤ i₁ + 1)
        calc khachiyanNode ds ⟨i₂, by omega⟩ ⟨b₂, Nat.mod_lt _ (by decide)⟩
            ≤ -W - 2 := h2
          _ < 0 := by dsimp only [W] at hW_pos ⊢; linarith
          _ < B ^ (i₁ + 1) - W := by dsimp only [B, W] at hW_pos hB1 ⊢; linarith
          _ ≤ khachiyanNode ds ⟨i₁, by omega⟩ ⟨b₁, Nat.mod_lt _ (by decide)⟩ := h1
  intro j₁ j₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hne_of_lt j₁ j₂ hlt heq
  · exact hne_of_lt j₂ j₁ hgt heq.symm

private lemma khachiyan_subset_sum_iff {ds : List ℕ} (hn2 : 2 ≤ ds.length)
    (hpos : ∀ d ∈ ds, 1 ≤ d) :
    (∃ S : Finset (Fin (2 * ds.length)), S.card = ds.length ∧
      ∑ j ∈ S,
        (khachiyanNode ds ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt j.1 (by decide)⟩ : ℚ) = 0) ↔
    ds ∈ posPartitionLanguage := by
  let n := ds.length
  let W : ℤ := (ds.sum : ℤ)
  let B : ℤ := 2 * W + 2
  have hW_pos : 1 ≤ W := by
    have h0 : ds[0] ∈ ds := List.getElem_mem (by omega)
    have hd0 : 1 ≤ ds[0] := hpos _ h0
    have hle : ds[0] ≤ ds.sum := List.le_sum_of_mem h0
    dsimp only [W]; omega
  have hB_ge : 4 ≤ B := by dsimp only [B]; omega
  constructor
  · rintro ⟨S, hScard, hsumQ⟩
    have hsumZ : ∑ j ∈ S, khachiyanNode ds ⟨j.1 / 2, by omega⟩
        ⟨j.1 % 2, Nat.mod_lt j.1 (by decide)⟩ = 0 := by
      rw [← Int.cast_sum, Int.cast_eq_zero] at hsumQ
      exact hsumQ
    let c (i : ℕ) : ℤ :=
      (if h0 : 2 * i < 2 * n then if ⟨2 * i, h0⟩ ∈ S then 1 else 0 else 0) +
      (if h1 : 2 * i + 1 < 2 * n then if ⟨2 * i + 1, h1⟩ ∈ S then 1 else 0 else 0)
    let s (i : ℕ) : ℤ :=
      (if h1 : 2 * i + 1 < 2 * n then
        if ⟨2 * i + 1, h1⟩ ∈ S then (ds.getD i 0 : ℤ) else 0 else 0) -
      (if h0 : 2 * i < 2 * n then
        if ⟨2 * i, h0⟩ ∈ S then (ds.getD i 0 : ℤ) else 0 else 0)
    have hc_range : ∀ i < n, 0 ≤ c i ∧ c i ≤ 2 := fun i hi ↦ by
      dsimp only [c]; split_ifs <;> omega
    have hs_range : ∀ i < n, -(ds.getD i 0 : ℤ) ≤ s i ∧ s i ≤ (ds.getD i 0 : ℤ) := fun i hi ↦ by
      dsimp only [s]; split_ifs <;> omega
    have hpair_split : ∀ (f : Fin (2 * n) → ℤ),
        ∑ j ∈ S, f j = ∑ i ∈ Finset.range n,
          ((if h0 : 2 * i < 2 * n then if ⟨2 * i, h0⟩ ∈ S then f ⟨2 * i, h0⟩ else 0 else 0) +
           (if h1 : 2 * i + 1 < 2 * n then
             if ⟨2 * i + 1, h1⟩ ∈ S then f ⟨2 * i + 1, h1⟩ else 0 else 0)) := by
      intro f
      have hpair_ind : ∀ m : ℕ,
          (∑ j ∈ Finset.range (2 * m),
            if h : j < 2 * n then if ⟨j, h⟩ ∈ S then f ⟨j, h⟩ else 0 else 0) =
          ∑ i ∈ Finset.range m,
            ((if h0 : 2 * i < 2 * n then if ⟨2 * i, h0⟩ ∈ S then f ⟨2 * i, h0⟩ else 0 else 0) +
             (if h1 : 2 * i + 1 < 2 * n then
               if ⟨2 * i + 1, h1⟩ ∈ S then f ⟨2 * i + 1, h1⟩ else 0 else 0)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ihm, Finset.sum_range_succ]
          ring
      have hfull : ∑ j : Fin (2 * n), (if j ∈ S then f j else 0) =
          ∑ i ∈ Finset.range n,
            ((if h0 : 2 * i < 2 * n then if ⟨2 * i, h0⟩ ∈ S then f ⟨2 * i, h0⟩ else 0 else 0) +
             (if h1 : 2 * i + 1 < 2 * n then
               if ⟨2 * i + 1, h1⟩ ∈ S then f ⟨2 * i + 1, h1⟩ else 0 else 0)) := by
        have hcongr : (∑ j : Fin (2 * n), (if j ∈ S then f j else 0)) =
            ∑ j : Fin (2 * n),
              (if h : j.1 < 2 * n then if ⟨j.1, h⟩ ∈ S then f ⟨j.1, h⟩ else 0 else 0) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
        rw [hcongr, Fin.sum_univ_eq_sum_range
          (fun j ↦ if h : j < 2 * n then if ⟨j, h⟩ ∈ S then f ⟨j, h⟩ else 0 else 0)]
        exact hpair_ind n
      have hite : ∑ j : Fin (2 * n), (if j ∈ S then f j else 0) = ∑ j ∈ S, f j := by
        simp only [Finset.sum_ite_mem, Finset.univ_inter]
        rfl
      exact hite.symm.trans hfull
    have hc_sum : ∑ i ∈ Finset.range n, c i = (n : ℤ) := by
      have h1 := hpair_split (fun _ ↦ (1 : ℤ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hScard] at h1
      convert h1.symm using 2 with i
    have hs_sum_bound : -W ≤ ∑ i ∈ Finset.range n, s i ∧ ∑ i ∈ Finset.range n, s i ≤ W := by
      have hsum_d : ∑ i ∈ Finset.range n, (ds.getD i 0 : ℤ) = W := by
        dsimp only [W, n]
        have hlist : ∀ l : List ℕ, ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
          intro l
          induction l with
          | nil => simp
          | cons x xs ih =>
            rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            omega
        exact_mod_cast hlist ds
      refine ⟨?_, ?_⟩
      · calc -W = -(∑ i ∈ Finset.range n, (ds.getD i 0 : ℤ)) := by rw [hsum_d]
          _ = ∑ i ∈ Finset.range n, -(ds.getD i 0 : ℤ) := by simp [Finset.sum_neg_distrib]
          _ ≤ ∑ i ∈ Finset.range n, s i :=
            Finset.sum_le_sum fun i hi ↦ (hs_range i (Finset.mem_range.mp hi)).1
      · calc ∑ i ∈ Finset.range n, s i ≤ ∑ i ∈ Finset.range n, (ds.getD i 0 : ℤ) :=
            Finset.sum_le_sum fun i hi ↦ (hs_range i (Finset.mem_range.mp hi)).2
          _ = W := hsum_d
    have hdecomp : ∑ j ∈ S, khachiyanNode ds ⟨j.1 / 2, by omega⟩
        ⟨j.1 % 2, Nat.mod_lt j.1 (by decide)⟩ =
        (∑ i ∈ Finset.range (n - 1), (c i - c (n - 1)) * B ^ (i + 1)) +
        ∑ i ∈ Finset.range n, s i := by
      rw [hpair_split]
      have hn_eq : n = (n - 1) + 1 := by dsimp only [n]; omega
      conv_lhs => arg 1; rw [hn_eq]
      rw [Finset.sum_range_succ]
      conv_rhs => arg 2; arg 1; rw [hn_eq]
      rw [Finset.sum_range_succ]
      have hlast_term :
          (let i := n - 1
           (if h0 : 2 * i < 2 * n then
             if ⟨2 * i, h0⟩ ∈ S then
               khachiyanNode ds ⟨(2 * i) / 2, by omega⟩ ⟨(2 * i) % 2, Nat.mod_lt _ (by decide)⟩
             else 0 else 0) +
           (if h1 : 2 * i + 1 < 2 * n then
             if ⟨2 * i + 1, h1⟩ ∈ S then
               khachiyanNode ds ⟨(2 * i + 1) / 2, by omega⟩
                 ⟨(2 * i + 1) % 2, Nat.mod_lt _ (by decide)⟩
             else 0 else 0)) =
          -(c (n - 1) * ∑ k ∈ Finset.range (n - 1), B ^ (k + 1)) + s (n - 1) := by
        dsimp only [khachiyanNode, c, s]
        have h0lt : 2 * (n - 1) < 2 * n := by dsimp only [n]; omega
        have h1lt : 2 * (n - 1) + 1 < 2 * n := by dsimp only [n]; omega
        have hdiv0 : (2 * (n - 1)) / 2 = n - 1 := by omega
        have hmod0 : (2 * (n - 1)) % 2 = 0 := by omega
        have hdiv1 : (2 * (n - 1) + 1) / 2 = n - 1 := by omega
        have hmod1 : (2 * (n - 1) + 1) % 2 = 1 := by omega
        have hnot : ¬ (n - 1 + 1 < n) := by dsimp only [n]; omega
        have hget : (ds[n - 1]'(by dsimp only [n]; omega) : ℤ) = (ds.getD (n - 1) 0 : ℤ) := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by dsimp only [n]; omega : n - 1 < ds.length)]
        simp only [h0lt, h1lt, dite_true, hdiv0, hmod0, hdiv1, hmod1, ↓reduceIte,
          one_ne_zero, hget]
        split_ifs <;> dsimp only [B, W] <;> ring
      rw [hlast_term, Finset.mul_sum]
      have hsub_sum :
          (∑ i ∈ Finset.range (n - 1), (c i * B ^ (i + 1) + s i)) +
            (-(∑ x ∈ Finset.range (n - 1), c (n - 1) * B ^ (x + 1)) + s (n - 1)) =
          (∑ i ∈ Finset.range (n - 1), (c i - c (n - 1)) * B ^ (i + 1)) +
            ((∑ i ∈ Finset.range (n - 1), s i) + s (n - 1)) := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      have hterm_eq : ∀ i ∈ Finset.range (n - 1),
          (if h0 : 2 * i < 2 * n then
            if ⟨2 * i, h0⟩ ∈ S then
              khachiyanNode ds ⟨(2 * i) / 2, by omega⟩ ⟨(2 * i) % 2, Nat.mod_lt _ (by decide)⟩
            else 0 else 0) +
          (if h1 : 2 * i + 1 < 2 * n then
            if ⟨2 * i + 1, h1⟩ ∈ S then
              khachiyanNode ds ⟨(2 * i + 1) / 2, by omega⟩
                ⟨(2 * i + 1) % 2, Nat.mod_lt _ (by decide)⟩
            else 0 else 0) =
          c i * B ^ (i + 1) + s i := by
        intro i hi
        have hilt : i < n - 1 := Finset.mem_range.mp hi
        dsimp only [khachiyanNode, c, s]
        have h0lt : 2 * i < 2 * n := by dsimp only [n] at hilt ⊢; omega
        have h1lt : 2 * i + 1 < 2 * n := by dsimp only [n] at hilt ⊢; omega
        have hdiv0 : (2 * i) / 2 = i := by omega
        have hmod0 : (2 * i) % 2 = 0 := by omega
        have hdiv1 : (2 * i + 1) / 2 = i := by omega
        have hmod1 : (2 * i + 1) % 2 = 1 := by omega
        have hlt_n : i + 1 < ds.length := by dsimp only [n] at hilt ⊢; omega
        have hget : (ds[i]'(by dsimp only [n] at hilt ⊢; omega) : ℤ) = (ds.getD i 0 : ℤ) := by
          simp [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by dsimp only [n] at hilt ⊢; omega : i < ds.length)]
        simp only [h0lt, h1lt, dite_true, hdiv0, hmod0, hdiv1, hmod1, hlt_n, ↓reduceIte,
          one_ne_zero, hget]
        split_ifs <;> dsimp only [B, W] <;> ring
      rw [Finset.sum_congr rfl hterm_eq]
      exact hsub_sum
    rw [hdecomp] at hsumZ
    have hcoeff_zero : ∀ k < n - 1, c k - c (n - 1) = 0 := by
      by_contra hnot_all
      push Not at hnot_all
      let S_ne : Finset ℕ := Finset.filter (fun k ↦ c k - c (n - 1) ≠ 0) (Finset.range (n - 1))
      have hex_set : S_ne.Nonempty := by
        obtain ⟨k, hk, hne⟩ := hnot_all
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hne⟩⟩
      let k := S_ne.max' hex_set
      have hk_mem := Finset.max'_mem S_ne hex_set
      have hk_lt : k < n - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
      have hk_ne : c k - c (n - 1) ≠ 0 := (Finset.mem_filter.mp hk_mem).2
      have habove_zero : ∀ i ∈ Finset.range (n - 1), k < i → c i - c (n - 1) = 0 := by
        intro i hi hki
        by_contra hne
        have hle := Finset.le_max' S_ne i (Finset.mem_filter.mpr ⟨hi, hne⟩)
        omega
      have hgeom_bound : 2 * ∑ i ∈ Finset.range k, B ^ (i + 1) ≤ B ^ (k + 1) - B := by
        have hgeom : ∀ r : ℕ, (B - 1) * ∑ i ∈ Finset.range r, B ^ (i + 1) = B ^ (r + 1) - B := by
          intro r
          induction r with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, mul_add, ihm, pow_succ']
            ring
        have hpos_m : ∀ r : ℕ, 0 < ∑ i ∈ Finset.range (r + 1), B ^ (i + 1) := by
          intro r
          have h0mem : 0 ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
          calc (0 : ℤ) < B := by omega
            _ = B ^ (0 + 1) := by ring
            _ ≤ ∑ i ∈ Finset.range (r + 1), B ^ (i + 1) :=
              Finset.single_le_sum (f := fun i ↦ B ^ (i + 1))
                (fun i _ ↦ pow_nonneg (by omega) (i + 1)) h0mem
        have hB4 : 4 ≤ B := hB_ge
        cases k with
        | zero => simp
        | succ m =>
          have hgm := hgeom (m + 1)
          have hpm := hpos_m m
          nlinarith
      have hWB : W < B := by dsimp only [B]; omega
      have hsplit_top : ∑ i ∈ Finset.range (n - 1), (c i - c (n - 1)) * B ^ (i + 1) =
          (c k - c (n - 1)) * B ^ (k + 1) +
            ∑ i ∈ Finset.range k, (c i - c (n - 1)) * B ^ (i + 1) := by
        have hsub_range : Finset.range (k + 1) ⊆ Finset.range (n - 1) :=
          Finset.range_mono (by omega)
        rw [← Finset.sum_subset hsub_range (fun i hi hnot ↦ by
          have hki : k < i := by simp only [Finset.mem_range, not_lt] at hnot; omega
          rw [habove_zero i hi hki, zero_mul]), Finset.sum_range_succ]
        ring
      have hdiff_bounds : ∀ i < n, -2 ≤ c i - c (n - 1) ∧ c i - c (n - 1) ≤ 2 := fun i hi ↦ by
        have h1 := hc_range i hi
        have h2 := hc_range (n - 1) (by dsimp only [n]; omega)
        omega
      rw [hsplit_top] at hsumZ
      rcases lt_or_gt_of_ne hk_ne with hneg | hpos_diff
      · have hlow_sum : ∑ i ∈ Finset.range k, (c i - c (n - 1)) * B ^ (i + 1) ≤
            2 * ∑ i ∈ Finset.range k, B ^ (i + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hdb := (hdiff_bounds i (by
            have := Finset.mem_range.mp hi; dsimp only [n] at hk_lt ⊢; omega)).2
          exact mul_le_mul_of_nonneg_right hdb (pow_nonneg (by omega) (i + 1))
        have hlead_le : (c k - c (n - 1)) * B ^ (k + 1) ≤ -B ^ (k + 1) := by
          have : c k - c (n - 1) ≤ -1 := by omega
          nlinarith [pow_nonneg (by omega : (0 : ℤ) ≤ B) (k + 1)]
        linarith [hs_sum_bound.2]
      · have hlow_sum : -(2 * ∑ i ∈ Finset.range k, B ^ (i + 1)) ≤
            ∑ i ∈ Finset.range k, (c i - c (n - 1)) * B ^ (i + 1) := by
          have hneg_eq : -(2 * ∑ i ∈ Finset.range k, B ^ (i + 1)) =
              ∑ i ∈ Finset.range k, (-2) * B ^ (i + 1) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hneg_eq]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hdb := (hdiff_bounds i (by
            have := Finset.mem_range.mp hi; dsimp only [n] at hk_lt ⊢; omega)).1
          have hbp := pow_nonneg (by omega : (0 : ℤ) ≤ B) (i + 1)
          nlinarith
        have hlead_ge : B ^ (k + 1) ≤ (c k - c (n - 1)) * B ^ (k + 1) := by
          have : 1 ≤ c k - c (n - 1) := by omega
          nlinarith [pow_nonneg (by omega : (0 : ℤ) ≤ B) (k + 1)]
        linarith [hs_sum_bound.1]
    have hc_all_eq : ∀ i < n, c i = c (n - 1) := fun i hi ↦ by
      by_cases hil : i < n - 1
      · have := hcoeff_zero i hil; omega
      · have hieq : i = n - 1 := by dsimp only [n] at hi hil ⊢; omega
        rw [hieq]
    have hc_one : ∀ i < n, c i = 1 := by
      have hmul : ∑ i ∈ Finset.range n, c i = (n : ℤ) * c (n - 1) := by
        rw [Finset.sum_congr rfl fun i hi ↦ hc_all_eq i (Finset.mem_range.mp hi)]
        simp
      rw [hc_sum] at hmul
      have hn_ne : (n : ℤ) ≠ 0 := by dsimp only [n]; omega
      have hlast1 : c (n - 1) = 1 := mul_left_cancel₀ hn_ne (by linarith)
      intro i hi
      rw [hc_all_eq i hi, hlast1]
    have hs_zero : ∑ i ∈ Finset.range n, s i = 0 := by
      have hzero_poly : ∑ i ∈ Finset.range (n - 1), (c i - c (n - 1)) * B ^ (i + 1) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [hcoeff_zero i (Finset.mem_range.mp hi), zero_mul]
      omega
    rw [mem_posPartitionLanguage_iff, mem_partitionLanguage_iff]
    refine ⟨hn2, hpos, ?_⟩
    let mask : List Bool := (List.range n).map fun i ↦
      if h1 : 2 * i + 1 < 2 * n then decide (⟨2 * i + 1, h1⟩ ∈ S) else false
    refine ⟨mask, by simp [mask, n], ?_⟩
    have hmasked_eq : ∀ (l : List ℕ) (offset : ℕ),
        offset + l.length ≤ n →
        (∀ k < l.length, l.getD k 0 = ds.getD (offset + k) 0) →
        (maskedSum l ((List.range l.length).map fun k ↦
          if h1 : 2 * (offset + k) + 1 < 2 * n then
            decide (⟨2 * (offset + k) + 1, h1⟩ ∈ S) else false) true : ℤ) -
        (maskedSum l ((List.range l.length).map fun k ↦
          if h1 : 2 * (offset + k) + 1 < 2 * n then
            decide (⟨2 * (offset + k) + 1, h1⟩ ∈ S) else false) false : ℤ) =
        ∑ k ∈ Finset.range l.length, s (offset + k) := by
      intro l
      induction l with
      | nil => intro offset _ _; simp
      | cons d xs ih =>
        intro offset hoff hlist
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, maskedSum_cons,
          maskedSum_cons, Finset.sum_range_succ']
        have hih := ih (offset + 1) (by simp at hoff; omega) fun k hk ↦ by
          have := hlist (k + 1) (by simp; omega)
          rwa [List.getD_cons_succ, show offset + (k + 1) = offset + 1 + k by omega] at this
        have hd0 : (d : ℤ) = (ds.getD offset 0 : ℤ) := by
          have := hlist 0 (by simp)
          simpa using this
        have hshift_map :
            ((List.range xs.length).map (fun x ↦ x + 1)).map
              (fun k ↦ if h1 : 2 * (offset + k) + 1 < 2 * n then
                decide (⟨2 * (offset + k) + 1, h1⟩ ∈ S) else false) =
            (List.range xs.length).map
              (fun k ↦ if h1 : 2 * (offset + 1 + k) + 1 < 2 * n then
                decide (⟨2 * (offset + 1 + k) + 1, h1⟩ ∈ S) else false) := by
          rw [List.map_map]
          refine List.map_congr_left fun k _ ↦ ?_
          simp only [Function.comp_def, show offset + (k + 1) = offset + 1 + k by omega]
        rw [hshift_map]
        have hc_off := hc_one offset (by simp at hoff; omega)
        have h0lt : 2 * offset < 2 * n := by simp at hoff; omega
        have h1lt : 2 * offset + 1 < 2 * n := by simp at hoff; omega
        have hsum_shift : ∑ k ∈ Finset.range xs.length, s (offset + (k + 1)) =
            ∑ k ∈ Finset.range xs.length, s (offset + 1 + k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [show offset + (k + 1) = offset + 1 + k by omega]
        rw [hsum_shift]
        dsimp only [c, s] at hc_off ⊢
        simp only [Nat.add_zero, h0lt, h1lt, dite_true] at hc_off ⊢
        by_cases hm1 : (⟨2 * offset + 1, h1lt⟩ : Fin (2 * n)) ∈ S
        · have hm0 : (⟨2 * offset, h0lt⟩ : Fin (2 * n)) ∉ S := by
            intro hm0; simp [hm1, hm0] at hc_off
          simp only [hm1, hm0, decide_true, ↓reduceIte]
          push_cast
          rw [hd0]
          linarith
        · have hm0 : (⟨2 * offset, h0lt⟩ : Fin (2 * n)) ∈ S := by
            by_contra hm0; simp [hm1, hm0] at hc_off
          simp only [hm1, hm0, decide_false, ↓reduceIte, Bool.false_eq_true]
          push_cast
          rw [hd0]
          linarith
    have hfull := hmasked_eq ds 0 (by simp [n]) (fun k _ ↦ by simp)
    simp only [Nat.zero_add] at hfull
    dsimp only [mask, n] at hfull hs_zero ⊢
    omega
  · rw [mem_posPartitionLanguage_iff, mem_partitionLanguage_iff]
    rintro ⟨_, _, mask, hml, hmeq⟩
    let pick : Fin n → Fin (2 * n) := fun i ↦
      ⟨2 * i.1 + (if mask.getD i.1 false then 1 else 0), by split_ifs <;> omega⟩
    have hpick_inj : Function.Injective pick := by
      intro i₁ i₂ h
      have hv := congrArg Fin.val h
      dsimp only [pick] at hv
      split_ifs at hv <;> ext <;> omega
    refine ⟨Finset.univ.image pick, by rw [Finset.card_image_of_injective _ hpick_inj,
      Finset.card_univ, Fintype.card_fin], ?_⟩
    rw [← Int.cast_sum, Int.cast_eq_zero, Finset.sum_image (fun a _ b _ h ↦ hpick_inj h)]
    have hsplit_n : Finset.univ = insert (⟨n - 1, by dsimp only [n]; omega⟩ : Fin n)
        (Finset.univ.erase (⟨n - 1, by dsimp only [n]; omega⟩ : Fin n)) :=
      (Finset.insert_erase (Finset.mem_univ _)).symm
    rw [hsplit_n, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hlast_eq : khachiyanNode ds ⟨(pick ⟨n - 1, by dsimp only [n]; omega⟩).1 / 2, by omega⟩
        ⟨(pick ⟨n - 1, by dsimp only [n]; omega⟩).1 % 2, Nat.mod_lt _ (by decide)⟩ =
        -(∑ k ∈ Finset.range (n - 1), B ^ (k + 1)) +
          (if mask.getD (n - 1) false then
            (ds.getD (n - 1) 0 : ℤ) else -(ds.getD (n - 1) 0 : ℤ)) := by
      have hdiv : (pick ⟨n - 1, by dsimp only [n]; omega⟩).1 / 2 = n - 1 := by
        dsimp only [pick]; split_ifs <;> omega
      have hmod : (pick ⟨n - 1, by dsimp only [n]; omega⟩).1 % 2 =
          if mask.getD (n - 1) false then 1 else 0 := by
        dsimp only [pick]; split_ifs <;> omega
      have hget : (ds[(pick ⟨n - 1, by dsimp only [n]; omega⟩).1 / 2]'(by omega) : ℤ) =
          (ds.getD (n - 1) 0 : ℤ) := by
        have hidx : (pick ⟨n - 1, by dsimp only [n]; omega⟩).1 / 2 = n - 1 := hdiv
        simp only [hidx, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by dsimp only [n]; omega : n - 1 < ds.length), Option.getD_some]
      dsimp only [khachiyanNode]
      have hnot : ¬ ((pick ⟨n - 1, by dsimp only [n]; omega⟩).1 / 2 + 1 < n) := by
        dsimp only [n] at hdiv ⊢; omega
      rw [ite_eq_right hnot, hget]
      simp only [hmod]
      cases mask.getD (n - 1) false <;> simp [B, W, n]
    have herase_eq : ∑ i ∈ Finset.univ.erase (⟨n - 1, by dsimp only [n]; omega⟩ : Fin n),
        khachiyanNode ds ⟨(pick i).1 / 2, by omega⟩ ⟨(pick i).1 % 2, Nat.mod_lt _ (by decide)⟩ =
        (∑ k ∈ Finset.range (n - 1), B ^ (k + 1)) +
        ∑ i ∈ Finset.univ.erase (⟨n - 1, by dsimp only [n]; omega⟩ : Fin n),
          (if mask.getD i.1 false then (ds.getD i.1 0 : ℤ) else -(ds.getD i.1 0 : ℤ)) := by
      have hterm : ∀ i ∈ Finset.univ.erase (⟨n - 1, by dsimp only [n]; omega⟩ : Fin n),
          khachiyanNode ds ⟨(pick i).1 / 2, by omega⟩ ⟨(pick i).1 % 2, Nat.mod_lt _ (by decide)⟩ =
          B ^ (i.1 + 1) +
            (if mask.getD i.1 false then (ds.getD i.1 0 : ℤ) else -(ds.getD i.1 0 : ℤ)) := by
        intro i hi
        have hne : i.1 ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have hlt : i.1 + 1 < n := by dsimp only [n] at hne ⊢; omega
        have hdiv : (pick i).1 / 2 = i.1 := by dsimp only [pick]; split_ifs <;> omega
        have hmod : (pick i).1 % 2 = if mask.getD i.1 false then 1 else 0 := by
          dsimp only [pick]; split_ifs <;> omega
        have hget : (ds[(pick i).1 / 2]'(by omega) : ℤ) = (ds.getD i.1 0 : ℤ) := by
          have hidx : (pick i).1 / 2 = i.1 := hdiv
          simp only [hidx, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : i.1 < ds.length), Option.getD_some]
        dsimp only [khachiyanNode]
        have hlt' : (pick i).1 / 2 + 1 < n := by omega
        rw [ite_eq_left hlt', hget, hdiv]
        simp only [hmod]
        cases mask.getD i.1 false <;> simp [B, W]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      have hrange_eq : Finset.range (n - 1) =
          (Finset.univ.erase (⟨n - 1, by dsimp only [n]; omega⟩ : Fin n)).image Fin.val := by
        ext k
        simp only [Finset.mem_range, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun hk ↦ ⟨⟨k, by dsimp only [n] at hk ⊢; omega⟩,
            fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega, rfl⟩,
          fun ⟨i, hne, hk⟩ ↦ by
            have : i.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h); dsimp only [n] at this ⊢; omega⟩
      rw [hrange_eq, Finset.sum_image (fun a _ b _ h ↦ Fin.ext h)]
    rw [hlast_eq, herase_eq]
    have htotal_s :
        (if mask.getD (n - 1) false then (ds.getD (n - 1) 0 : ℤ) else -(ds.getD (n - 1) 0 : ℤ)) +
        ∑ i ∈ Finset.univ.erase (⟨n - 1, by dsimp only [n]; omega⟩ : Fin n),
          (if mask.getD i.1 false then (ds.getD i.1 0 : ℤ) else -(ds.getD i.1 0 : ℤ)) =
        (maskedSum ds mask true : ℤ) - (maskedSum ds mask false : ℤ) := by
      have her := Finset.add_sum_erase Finset.univ
        (fun i : Fin n ↦ if mask.getD i.1 false then (ds.getD i.1 0 : ℤ) else -(ds.getD i.1 0 : ℤ))
        (Finset.mem_univ (⟨n - 1, by dsimp only [n]; omega⟩ : Fin n))
      rw [her, Fin.sum_univ_eq_sum_range
        (fun i ↦ if mask.getD i false then (ds.getD i 0 : ℤ) else -(ds.getD i 0 : ℤ))]
      dsimp only [n]
      have hmask_sum : ∀ (l : List ℕ) (m : List Bool), m.length = l.length →
          ∑ i ∈ Finset.range l.length,
            (if m.getD i false then (l.getD i 0 : ℤ) else -(l.getD i 0 : ℤ)) =
          (maskedSum l m true : ℤ) - (maskedSum l m false : ℤ) := by
        intro l
        induction l with
        | nil => intro m _; simp
        | cons d xs ih =>
          intro m hml
          cases m with
          | nil => simp at hml
          | cons b bs =>
            rw [List.length_cons, Finset.sum_range_succ', maskedSum_cons, maskedSum_cons]
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            rw [ih bs (by simpa using hml)]
            cases b <;> simp <;> ring
      exact hmask_sum ds mask hml
    linarith

/-- Exact `sparkLanguage` reduction correctness for `partitionToSpark`. -/
theorem partitionToSpark_mem_sparkLanguage_iff (ds : List ℕ) :
    partitionToSpark ds ∈ sparkLanguage ↔ ds ∈ posPartitionLanguage := by
  dsimp only [partitionToSpark]
  by_cases hv : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · have hcond : (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hv.1, decide_eq_true hv.2⟩
    rw [ite_eq_left hcond]
    let n := ds.length
    let L := khachiyanPadSize ds
    rw [mem_sparkLanguage_iff]
    have hcore_iff :
        (∃ S₀ : Finset (Fin (2 * n)), S₀.card = n ∧
          ¬ LinearIndependent ℚ
            (fun j : S₀ ↦ ((khachiyanCoreMatrix ds).map (Int.cast : ℤ → ℚ)).col j.1)) ↔
        (∃ S : Finset (Fin (2 * n)), S.card = n ∧
          ∑ j ∈ S,
            (khachiyanNode ds ⟨j.1 / 2, by omega⟩
              ⟨j.1 % 2, Nat.mod_lt j.1 (by decide)⟩ : ℚ) = 0) := by
      constructor
      · rintro ⟨S₀, hS₀card, hdep⟩
        let e : Fin n ≃ S₀ := (Fintype.equivFinOfCardEq (by simp [hS₀card])).symm
        let t : Fin n → ℚ := fun k ↦
          (khachiyanNode ds ⟨(e k).1.1 / 2, by omega⟩
            ⟨(e k).1.1 % 2, Nat.mod_lt _ (by decide)⟩ : ℚ)
        have hinj : Function.Injective t := by
          intro a b hab
          have hq : khachiyanNode ds ⟨(e a).1.1 / 2, by omega⟩
              ⟨(e a).1.1 % 2, Nat.mod_lt _ (by decide)⟩ =
              khachiyanNode ds ⟨(e b).1.1 / 2, by omega⟩
              ⟨(e b).1.1 % 2, Nat.mod_lt _ (by decide)⟩ := Int.cast_inj.mp hab
          exact e.injective (Subtype.ext (khachiyanNode_injective hv.1 hv.2 hq))
        have hmat : (sumVandermondeMatrix t).col =
            (fun j : S₀ ↦ ((khachiyanCoreMatrix ds).map (Int.cast : ℤ → ℚ)).col j.1) ∘ e := by
          ext k r
          simp only [Matrix.col_apply, sumVandermondeMatrix_apply, Function.comp_apply,
            Matrix.map_apply, khachiyanCoreMatrix, Matrix.of_apply, (e k).1.2, dite_true, t, n]
          rw [Int.cast_pow]
        have hdep' : ¬ LinearIndependent ℚ (sumVandermondeMatrix t).col := by
          rw [hmat]
          exact fun hli ↦ hdep (by
            have h := hli.comp e.symm e.symm.injective
            simpa [Function.comp_def] using h)
        rw [sumVandermonde_not_linearIndependent_iff (by dsimp only [n]; omega) hinj] at hdep'
        refine ⟨S₀, hS₀card, ?_⟩
        rw [← Finset.sum_coe_sort S₀, ← Equiv.sum_comp e]
        exact hdep'
      · rintro ⟨S₀, hS₀card, hsum⟩
        let e : Fin n ≃ S₀ := (Fintype.equivFinOfCardEq (by simp [hS₀card])).symm
        let t : Fin n → ℚ := fun k ↦
          (khachiyanNode ds ⟨(e k).1.1 / 2, by omega⟩
            ⟨(e k).1.1 % 2, Nat.mod_lt _ (by decide)⟩ : ℚ)
        have hinj : Function.Injective t := by
          intro a b hab
          have hq : khachiyanNode ds ⟨(e a).1.1 / 2, by omega⟩
              ⟨(e a).1.1 % 2, Nat.mod_lt _ (by decide)⟩ =
              khachiyanNode ds ⟨(e b).1.1 / 2, by omega⟩
              ⟨(e b).1.1 % 2, Nat.mod_lt _ (by decide)⟩ := Int.cast_inj.mp hab
          exact e.injective (Subtype.ext (khachiyanNode_injective hv.1 hv.2 hq))
        have hsum_t : ∑ k : Fin n, t k = 0 := by
          have heq_sum : ∑ k : Fin n, t k =
              ∑ x : S₀, (khachiyanNode ds ⟨x.1.1 / 2, by omega⟩
                ⟨x.1.1 % 2, Nat.mod_lt _ (by decide)⟩ : ℚ) :=
            Equiv.sum_comp e (fun x : S₀ ↦
              (khachiyanNode ds ⟨x.1.1 / 2, by omega⟩ ⟨x.1.1 % 2, Nat.mod_lt _ (by decide)⟩ : ℚ))
          rw [heq_sum, Finset.sum_coe_sort S₀ (fun j : Fin (2 * n) ↦
            (khachiyanNode ds ⟨j.1 / 2, by omega⟩ ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩ : ℚ))]
          exact hsum
        have hdep' : ¬ LinearIndependent ℚ (sumVandermondeMatrix t).col :=
          (sumVandermonde_not_linearIndependent_iff (by dsimp only [n]; omega) hinj).mpr hsum_t
        have hmat : (sumVandermondeMatrix t).col =
            (fun j : S₀ ↦ ((khachiyanCoreMatrix ds).map (Int.cast : ℤ → ℚ)).col j.1) ∘ e := by
          ext k r
          simp only [Matrix.col_apply, sumVandermondeMatrix_apply, Function.comp_apply,
            Matrix.map_apply, khachiyanCoreMatrix, Matrix.of_apply, (e k).1.2, dite_true, t, n]
          rw [Int.cast_pow]
        refine ⟨S₀, hS₀card, fun hli ↦ hdep' ?_⟩
        rw [hmat]
        exact hli.comp e e.injective
    have hpad := padIdentity_exists_dep_iff (khachiyanCoreMatrix ds) L n
      (by dsimp only [n]; omega) (by dsimp only [n]; omega)
    constructor
    · rintro ⟨_, hex⟩
      exact (hcore_iff.trans (khachiyan_subset_sum_iff hv.1 hv.2)).mp (hpad.mp hex)
    · intro hmem
      refine ⟨by dsimp only [n]; omega, ?_⟩
      exact hpad.mpr ((hcore_iff.trans (khachiyan_subset_sum_iff hv.1 hv.2)).mpr hmem)
  · have hcond : (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hv (by simpa using ht)
    rw [ite_eq_right (by rw [hcond]; decide), mem_posPartitionLanguage_iff]
    refine ⟨fun h ↦ (noSparkInstance_not_mem_boundedSparkLanguage 0
        ⟨h, by rw [noSparkInstance_def, maxEntryAbs_def]; simp⟩).elim,
      fun h ↦ (hv ⟨h.1, h.2.1⟩).elim⟩

lemma bitsToNat_lt_two_pow_length (bs : List Bool) :
    bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [bitsToNat_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- Polynomial entry magnitude bound for `partitionToSpark ds`. -/
theorem partitionToSpark_maxEntryAbs_le (ds : List ℕ) :
    maxEntryAbs (partitionToSpark ds).Ψ ≤
      2 ^ ((partitionToSpark ds).M + (partitionToSpark ds).N) := by
  dsimp only [partitionToSpark]
  by_cases hv : 2 ≤ ds.length ∧ ∀ d ∈ ds, 1 ≤ d
  · have hcond : (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d)) = true :=
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true hv.1, decide_eq_true hv.2⟩
    rw [ite_eq_left hcond]
    obtain ⟨hn2, hpos⟩ := hv
    let n := ds.length
    let L := khachiyanPadSize ds
    let Lbits := (encodeBinaryNatList ds).length
    have hlen_ge : 2 * n ≤ Lbits := by
      have h : ∀ l : List ℕ, 2 * l.length ≤ (encodeBinaryNatList l).length := by
        intro l
        induction l with
        | nil => simp [encodeBinaryNatList_nil]
        | cons x xs ih =>
          rw [encodeBinaryNatList_cons, List.length_append, List.length_append, List.length_cons]
          have : 2 ≤ ([false, false] : List Bool).length := by decide
          omega
      exact h ds
    have hd_lt_pow : ∀ d ∈ ds, d < 2 ^ Lbits := by
      have hmem_len : ∀ (l : List ℕ) (d : ℕ), d ∈ l →
          2 * (encodeBinaryNat d).length ≤ (encodeBinaryNatList l).length := by
        intro l d hd
        induction l with
        | nil => simp at hd
        | cons x xs ih =>
          rw [encodeBinaryNatList_cons, List.length_append, List.length_append]
          have hfm : ((encodeBinaryNat x).flatMap fun b ↦ [true, b]).length =
              2 * (encodeBinaryNat x).length := by
            induction encodeBinaryNat x with
            | nil => rfl
            | cons _ _ ihb => simp; omega
          rw [hfm]
          rcases List.mem_cons.mp hd with rfl | hxs
          · omega
          · have := ih hxs; omega
      intro d hd
      have h1 : (encodeBinaryNat d).length ≤ Lbits := by
        have := hmem_len ds d hd; dsimp only [Lbits]; omega
      have h2 : d < 2 ^ (encodeBinaryNat d).length := by
        simpa [bitsToNat_encodeBinaryNat] using bitsToNat_lt_two_pow_length (encodeBinaryNat d)
      exact h2.trans_le (Nat.pow_le_pow_right (by decide) h1)
    have hW_le : ds.sum ≤ 2 ^ (2 * Lbits) := by
      have hsum_le : ds.sum ≤ n * 2 ^ Lbits := by
        have hgen : ∀ l : List ℕ, (∀ d ∈ l, d ≤ 2 ^ Lbits) → l.sum ≤ l.length * 2 ^ Lbits := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons x xs ih =>
            intro hall
            rw [List.sum_cons, List.length_cons, Nat.succ_mul]
            have hx := hall x (List.mem_cons_self ..)
            have hxs := ih fun d hd ↦ hall d (List.mem_cons_of_mem _ hd)
            omega
        exact hgen ds fun d hd ↦ le_of_lt (hd_lt_pow d hd)
      have hn_le : n ≤ 2 ^ Lbits :=
        (by dsimp only [n]; omega : n ≤ Lbits).trans (le_of_lt (Nat.lt_two_pow_self))
      calc ds.sum ≤ n * 2 ^ Lbits := hsum_le
        _ ≤ 2 ^ Lbits * 2 ^ Lbits := Nat.mul_le_mul_right _ hn_le
        _ = 2 ^ (2 * Lbits) := by rw [← pow_add, two_mul]
    let B : ℕ := 2 * ds.sum + 2
    have hB_le : B ≤ 2 ^ (2 * Lbits + 2) := by
      have h1 : 2 ^ (2 * Lbits + 2) = 4 * 2 ^ (2 * Lbits) := by ring
      have h2 : 1 ≤ 2 ^ (2 * Lbits) := Nat.one_le_two_pow
      dsimp only [B]; linarith
    have hsum_ge_n : n ≤ ds.sum := by
      have hgen : ∀ l : List ℕ, (∀ d ∈ l, 1 ≤ d) → l.length ≤ l.sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hall
          rw [List.length_cons, List.sum_cons]
          have hx := hall x (List.mem_cons_self ..)
          have hxs := ih fun d hd ↦ hall d (List.mem_cons_of_mem _ hd)
          omega
      exact hgen ds hpos
    have hnode_le : ∀ (i : Fin n) (b : Fin 2), (khachiyanNode ds i b).natAbs ≤ B ^ n := by
      intro i b
      have hi_mem : ds[i.1] ∈ ds := List.getElem_mem i.2
      have hdi_le : ds[i.1] ≤ ds.sum := List.le_sum_of_mem hi_mem
      have hB_pos : 4 ≤ B := by dsimp only [B]; omega
      have hB_ge1 : 1 ≤ B := by omega
      have hB_le_pow : B ≤ B ^ (n - 1) := by
        simpa using Nat.pow_le_pow_right hB_ge1 (by dsimp only [n]; omega : 1 ≤ n - 1)
      have hpow_le : ∀ k, k + 1 ≤ n - 1 → B ^ (k + 1) ≤ B ^ (n - 1) := fun k hk ↦
        Nat.pow_le_pow_right hB_ge1 hk
      dsimp only [khachiyanNode]
      by_cases hil : i.1 + 1 < n
      · rw [ite_eq_left hil]
        have hB_int : (2 * (ds.sum : ℤ) + 2) ^ (i.1 + 1) = ((B ^ (i.1 + 1) : ℕ) : ℤ) := by
          dsimp only [B]; push_cast; rfl
        rw [hB_int]
        have hnat : ((B ^ (i.1 + 1) : ℕ) +
            (if b.1 = 0 then -(ds[i.1] : ℤ) else (ds[i.1] : ℤ))).natAbs ≤
            B ^ (i.1 + 1) + ds[i.1] := by
          split_ifs <;> omega
        have h1 : B ^ (i.1 + 1) ≤ B ^ (n - 1) := hpow_le i.1 (by dsimp only [n] at hil ⊢; omega)
        have h2 : B ^ (n - 1) + B ≤ B ^ n := by
          have hexp : B ^ n = B * B ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by dsimp only [n]; omega, pow_succ']
          have hmul4 : 4 * B ^ (n - 1) ≤ B * B ^ (n - 1) := Nat.mul_le_mul_right _ hB_pos
          rw [hexp]; omega
        have h3 : B ^ (i.1 + 1) + ds[i.1] ≤ B ^ n := by dsimp only [B] at h1 h2 ⊢; omega
        exact hnat.trans h3
      · rw [ite_eq_right hil]
        have hsOff_nat : (∑ k ∈ Finset.range (n - 1), (2 * (ds.sum : ℤ) + 2) ^ (k + 1)).natAbs ≤
            (n - 1) * B ^ (n - 1) := by
          have hcast : (∑ k ∈ Finset.range (n - 1), (2 * (ds.sum : ℤ) + 2) ^ (k + 1)) =
              ((∑ k ∈ Finset.range (n - 1), B ^ (k + 1) : ℕ) : ℤ) := by
            dsimp only [B]; push_cast; rfl
          rw [hcast, Int.natAbs_natCast]
          calc ∑ k ∈ Finset.range (n - 1), B ^ (k + 1) ≤
                ∑ _ ∈ Finset.range (n - 1), B ^ (n - 1) :=
              Finset.sum_le_sum fun k hk ↦ hpow_le k (by have := Finset.mem_range.mp hk; omega)
            _ = (n - 1) * B ^ (n - 1) := by simp
        have hnat : (-(∑ k ∈ Finset.range (n - 1), (2 * (ds.sum : ℤ) + 2) ^ (k + 1)) +
            (if b.1 = 0 then -(ds[i.1] : ℤ) else (ds[i.1] : ℤ))).natAbs ≤
            (n - 1) * B ^ (n - 1) + ds[i.1] := by
          split_ifs <;> omega
        have hn1_le_B : n + 1 ≤ B := by
          dsimp only [B]; omega
        have h2 : (n - 1) * B ^ (n - 1) + B ≤ B ^ n := by
          have hexp : B ^ n = B * B ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by dsimp only [n]; omega, pow_succ']
          have hmul : (n + 1) * B ^ (n - 1) ≤ B * B ^ (n - 1) := Nat.mul_le_mul_right _ hn1_le_B
          have hsub : (n - 1) * B ^ (n - 1) + 2 * B ^ (n - 1) = (n + 1) * B ^ (n - 1) := by
            have hn1 : (n - 1) + 2 = n + 1 := by dsimp only [n]; omega
            calc (n - 1) * B ^ (n - 1) + 2 * B ^ (n - 1)
                = ((n - 1) + 2) * B ^ (n - 1) := by ring
              _ = (n + 1) * B ^ (n - 1) := by rw [hn1]
          rw [hexp]; omega
        have h3 : (n - 1) * B ^ (n - 1) + ds[i.1] ≤ B ^ n := by
          dsimp only [B, n] at hsOff_nat h2 ⊢; omega
        exact hnat.trans h3
    have hcore_le : maxEntryAbs (khachiyanCoreMatrix ds) ≤ 2 ^ ((2 * Lbits + 2) * n ^ 2) := by
      apply Finset.sup_le
      rintro ⟨r, j⟩ _
      dsimp only [khachiyanCoreMatrix, Matrix.of_apply]
      rw [dite_eq_left j.2, Int.natAbs_pow]
      have hbase := hnode_le ⟨j.1 / 2, by dsimp only [n]; omega⟩
        ⟨j.1 % 2, Nat.mod_lt j.1 (by decide)⟩
      have hexp_le : (if r.1 + 1 = ds.length then ds.length else r.1) ≤ n := by
        split_ifs <;> dsimp only [n] <;> omega
      have hB_ge1 : 1 ≤ B := by dsimp only [B]; omega
      calc (khachiyanNode ds _ _).natAbs ^ _ ≤ (B ^ n) ^ n :=
            (Nat.pow_le_pow_left hbase _).trans
              (Nat.pow_le_pow_right (Nat.one_le_pow n B hB_ge1) hexp_le)
        _ = B ^ (n ^ 2) := by rw [← pow_mul, sq]
        _ ≤ (2 ^ (2 * Lbits + 2)) ^ (n ^ 2) := Nat.pow_le_pow_left hB_le _
        _ = 2 ^ ((2 * Lbits + 2) * n ^ 2) := by rw [← pow_mul]
    have h1 : 1 ≤ 2 ^ ((2 * Lbits + 2) * n ^ 2) := Nat.one_le_two_pow
    have hpad_le : maxEntryAbs (padIdentityMatrix (khachiyanCoreMatrix ds) L) ≤
        2 ^ ((2 * Lbits + 2) * n ^ 2) :=
      (maxEntryAbs_padIdentityMatrix_le _ _).trans (max_le hcore_le h1)
    have hdim : (2 * Lbits + 2) * n ^ 2 ≤ (n + L) + (2 * n + L) := by
      dsimp only [L, khachiyanPadSize, Lbits, n]; omega
    exact hpad_le.trans (Nat.pow_le_pow_right (by decide) hdim)
  · have hcond : (decide (2 ≤ ds.length) && decide (∀ d ∈ ds, 1 ≤ d)) = false :=
      Bool.eq_false_iff.mpr fun ht ↦ hv (by simpa using ht)
    rw [ite_eq_right (by rw [hcond]; decide), noSparkInstance_def, maxEntryAbs_def]
    simp

/-- For every polynomial `p : Polynomial ℕ` satisfying `∀ x, x ≤ p.eval x` (such as
`Polynomial.X`), `partitionToSpark` reduces `posPartitionLanguage` to `boundedSparkLanguage p`. -/
theorem partitionToSpark_mem_boundedSparkLanguage_iff {p : Polynomial ℕ}
    (hp : ∀ x, x ≤ p.eval x) (ds : List ℕ) :
    partitionToSpark ds ∈ boundedSparkLanguage p ↔ ds ∈ posPartitionLanguage := by
  rw [mem_boundedSparkLanguage_iff, partitionToSpark_mem_sparkLanguage_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  exact (partitionToSpark_maxEntryAbs_le ds).trans (Nat.pow_le_pow_right (by decide) (hp _))

end Papers.arxiv_1204_1580

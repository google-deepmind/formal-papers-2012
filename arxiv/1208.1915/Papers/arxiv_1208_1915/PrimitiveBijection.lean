module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, "Ascent sequences and
   3-nonnesting set partitions", arXiv:1208.1915, https://arxiv.org/abs/1208.1915. Original
   paper copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1208_1915.Defs

import Mathlib.Tactic.FinCases

/-!
# Primitive Ascent Sequences and Triangular Fillings (`arXiv:1208.1915`, Section 3.1)

This module formalizes Section 3.1 of Sherry H. F. Yan, *"Ascent sequences and 3-nonnesting set
partitions"* (`arXiv:1208.1915`), establishing the explicit bijection `φ` between `210`-avoiding
primitive ascent sequences of length `n + 1` and triangular Ferrers `01`-fillings `NSet n` (via
`NCoord n`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1208_1915.phiCoordFun`, `Papers.arxiv_1208_1915.phiCoordFun_succ_lt_of_le`,
  `Papers.arxiv_1208_1915.isNCoord_phiCoordFun`, `Papers.arxiv_1208_1915.phiCoord`,
  `Papers.arxiv_1208_1915.phi`: forward map `φ : PA_{n+1}(210) → N(Δ_n)` and its coordinate
  form.
* `Papers.arxiv_1208_1915.phiPrimeIntSeq`,
  `Papers.arxiv_1208_1915.phiPrimeIntSeq_eq_ascentCount_add_sub`,
  `Papers.arxiv_1208_1915.phiPrimeIntSeq_getElem_lt_of_lt`,
  `Papers.arxiv_1208_1915.phiPrimeIntSeq_getElem_lt_of_le`,
  `Papers.arxiv_1208_1915.phiPrimeIntSeq_getElem_nonneg`: integer-valued inverse sequence `φ'`
  defined in `ℤ` prior to proving non-negativity.
* `Papers.arxiv_1208_1915.phiPrimeList`, `Papers.arxiv_1208_1915.phiPrimeCoord`,
  `Papers.arxiv_1208_1915.phiPrime`: well-defined inverse map `φ' : N(Δ_n) → PA_{n+1}(210)`.
* `Papers.arxiv_1208_1915.phiPrimeCoord_phiCoord`,
  `Papers.arxiv_1208_1915.phiCoord_phiPrimeCoord`,
  `Papers.arxiv_1208_1915.phiPrime_phi`, `Papers.arxiv_1208_1915.phi_phiPrime`,
  `Papers.arxiv_1208_1915.phiCoordEquiv`, `Papers.arxiv_1208_1915.phiEquiv`: mutual-inverse
  theorems and bundled equivalences for all `n : ℕ`.
* `Papers.arxiv_1208_1915.phiPrime_getElem_gt_not_imp_coord_ge`: explicit witness refuting the
  intermediate claim in the proof of Theorem 3.4 of the source paper.

## Source correspondence

Source file: `main.tex` (`arXiv:1208.1915`), Section 3.1:

* Lines 440–441: `phiCoordFun`, `phiCoord`, `phi`.
* Lemma 3.1 (`\label{lem1}`, lines 443–460): `phiCoordFun_succ_lt_of_le`.
* Theorem 3.2 (`\label{phi}`, lines 465–486): `phiCoordFun_one_le`, `phiCoordFun_le_succ`,
  `isNCoord_phiCoordFun`, `phiCoord`, `phi`.
* Lines 491–498: `phiPrimeIntSeq`.
* Lemma 3.3 (`\label{lem2}`, lines 501–509): `phiPrimeIntSeq_eq_ascentCount_add_sub`,
  `phiPrimeIntSeq_getElem_lt_of_lt`, `phiPrimeIntSeq_getElem_lt_of_le`.
* Theorem 3.4 (`\label{psi}`, lines 512–556): `phiPrimeIntSeq_getElem_nonneg`,
  `isPrimitiveAscentSequence_phiPrimeList`, `avoids210_phiPrimeList`, `phiPrimeCoord`, `phiPrime`.
* Theorem 3.5 (`\label{main}`, lines 559–580): `phiPrimeCoord_phiCoord`,
  `phiCoord_phiPrimeCoord`, `phiPrime_phi`, `phi_phiPrime`, `phiCoordEquiv`, `phiEquiv`.

## Formalization Notes

In `main.tex` (`arXiv:1208.1915`), the proof of Theorem 3.4
(`\label{psi}`, lines 545–552) claims that for `x_1 ... x_{n+1} = φ'(F)` and `i < j`,
`x_{i+1} > x_{j+1}` implies `a_i ≥ a_j`, deriving the sign-reversed inequality
`a_i - a_j ≥ j - i - (asc(x_1 ... x_{j+1}) - asc(x_1 ... x_{i+1})) - 1`. The true identity is
`x_{i+1} - x_{j+1} = a_i - a_j + (j - i) - (asc(x_1 ... x_{j+1}) - asc(x_1 ... x_{i+1}))`.
As witnessed by `phiPrime_getElem_gt_not_imp_coord_ge` (`n = 5`, `x = [0, 1, 2, 0, 2, 1]`),
`x_3 = 2 > 1 = x_6` holds while `a_2 = 2 < 3 = a_5`. Theorem 3.4 itself (`φ'(F) ∈ PA_{n+1}(210)`)
remains true and is proved here via valley-bottom monotonicity (`x_{d_1 + 1} ≤ x_{d_2 + 1}` across
descents `d_1 ≤ d_2`) and minimal-descent reduction. Similarly, in the proof of Theorem 3.5
(line 576), `x_i < x_{i+1}` when `a_{i-1} < a_i` follows from the coordinate formula for adjacent
indices (`i`, `i + 1`) rather than Lemma 3.1.
-/

public section

namespace Papers.arxiv_1208_1915

section Helpers

private lemma ascentCount_take_eq_add_of_forall_lt {α : Type*} [LT α] [DecidableLT α]
    {w : List α} {a b : ℕ} (hab : a ≤ b) (hb : b < w.length)
    (hlt : ∀ t (_ht1 : a ≤ t) (ht2 : t < b), w[t]'(by omega) < w[t + 1]'(by omega)) :
    (w.take (b + 1)).ascentCount = (w.take (a + 1)).ascentCount + (b - a) := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hak
    · simp
    · have hk_le : a ≤ k := Nat.le_of_lt_succ hak
      have hk_lt : k < w.length := Nat.lt_of_succ_lt hb
      have hk_asc : w[k]'hk_lt < w[k + 1]'hb := hlt k hk_le (Nat.lt_succ_self k)
      rw [List.ascentCount_take_add_two hb,
        ite_eq_left_iff.mpr fun h ↦ (h hk_asc).elim,
        ih hk_le hk_lt fun t ht1 ht2 ↦ hlt t ht1 (Nat.lt_succ_of_lt ht2)]
      omega

private lemma getElem_le_of_forall_lt {α : Type*} [Preorder α] {w : List α} {a b : ℕ}
    (hab : a ≤ b) (hb : b < w.length)
    (hlt : ∀ t (_ht1 : a ≤ t) (ht2 : t < b), w[t]'(by omega) < w[t + 1]'(by omega)) :
    w[a]'(by omega) ≤ w[b]'hb := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hak
    · exact le_rfl
    · have hk_le : a ≤ k := Nat.le_of_lt_succ hak
      have hk_lt : k < w.length := Nat.lt_of_succ_lt hb
      exact (ih hk_le hk_lt fun t ht1 ht2 ↦ hlt t ht1 (Nat.lt_succ_of_lt ht2)).trans
        (le_of_lt (hlt k hk_le (Nat.lt_succ_self k)))

private lemma ascentCount_take_add_one_ge_of_single_exception {α : Type*} [LT α] [DecidableLT α]
    {w : List α} {a b d : ℕ} (hab : a ≤ b) (hb : b < w.length)
    (hlt : ∀ t (_ht1 : a ≤ t) (ht2 : t < b), t ≠ d → w[t]'(by omega) < w[t + 1]'(by omega)) :
    (w.take (a + 1)).ascentCount + (b - a) ≤ (w.take (b + 1)).ascentCount + 1 := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hak
    · simp
    · have hk_le : a ≤ k := Nat.le_of_lt_succ hak
      have hk_lt : k < w.length := Nat.lt_of_succ_lt hb
      by_cases hkd : k = d
      · have hprev : (w.take (k + 1)).ascentCount = (w.take (a + 1)).ascentCount + (k - a) :=
          ascentCount_take_eq_add_of_forall_lt hk_le hk_lt fun t ht1 ht2 ↦
            hlt t ht1 (Nat.lt_succ_of_lt ht2) (by omega)
        have hmono : (w.take (k + 1)).ascentCount ≤ (w.take (k + 2)).ascentCount :=
          List.ascentCount_take_mono (Nat.le_succ (k + 1))
        rw [show k + 1 + 1 = k + 2 from rfl]
        omega
      · have hk_asc : w[k]'hk_lt < w[k + 1]'hb := hlt k hk_le (Nat.lt_succ_self k) hkd
        have hih := ih hk_le hk_lt fun t ht1 ht2 htd ↦ hlt t ht1 (Nat.lt_succ_of_lt ht2) htd
        rw [List.ascentCount_take_add_two hb, ite_eq_left_iff.mpr fun h ↦ (h hk_asc).elim]
        omega

private lemma exists_min_nat_le {P : ℕ → Prop} {a b : ℕ}
    (h : ∃ m, a ≤ m ∧ m ≤ b ∧ P m) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ P m ∧ ∀ t, a ≤ t → t < m → ¬ P t := by
  classical
  have hex : ∃ m, a ≤ m ∧ P m := let ⟨m, hm1, _, hm3⟩ := h; ⟨m, hm1, hm3⟩
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  obtain ⟨x, hx1, hx2, hx3⟩ := h
  have hmb : m ≤ b := (Nat.find_min' hex ⟨hx1, hx3⟩).trans hx2
  exact ⟨m, hm.1, hmb, hm.2, fun t ht1 ht2 hpt ↦ Nat.find_min hex ht2 ⟨ht1, hpt⟩⟩

private lemma exists_max_nat_le {P : ℕ → Prop} {a b : ℕ}
    (h : ∃ m, a ≤ m ∧ m ≤ b ∧ P m) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ P m ∧ ∀ t, m < t → t ≤ b → ¬ P t := by
  classical
  induction b with
  | zero =>
    obtain ⟨m, hm1, hm2, hm3⟩ := h
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm2
    exact ⟨0, hm1, le_rfl, hm3, fun t ht1 ht2 ↦ by omega⟩
  | succ k ih =>
    by_cases hk : a ≤ k + 1 ∧ P (k + 1)
    · exact ⟨k + 1, hk.1, le_rfl, hk.2, fun t ht1 ht2 _ ↦ by omega⟩
    · have h' : ∃ m, a ≤ m ∧ m ≤ k ∧ P m := by
        obtain ⟨m, hm1, hm2, hm3⟩ := h
        rcases Nat.lt_or_eq_of_le hm2 with hlt | rfl
        · exact ⟨m, hm1, Nat.le_of_lt_succ hlt, hm3⟩
        · exact (hk ⟨hm1, hm3⟩).elim
      obtain ⟨m, hm1, hm2, hm3, hmax⟩ := ih h'
      refine ⟨m, hm1, Nat.le_succ_of_le hm2, hm3, fun t ht1 ht2 hpt ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le ht2 with hlt | rfl
      · exact hmax t ht1 (Nat.le_of_lt_succ hlt) hpt
      · exact hk ⟨by omega, hpt⟩

private lemma isChain_lt_getElem_le {α : Type*} [Preorder α] {w : List α}
    (hc : w.IsChain (· < ·)) {a b : ℕ} (hab : a ≤ b) (hb : b < w.length) : w[a] ≤ w[b] := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hak
    · exact le_rfl
    · have hk_le : a ≤ k := Nat.le_of_lt_succ hak
      have hk_lt : k < w.length := Nat.lt_of_succ_lt hb
      exact (ih hk_le hk_lt).trans (le_of_lt (List.isChain_iff_getElem.mp hc k hb))

private lemma getElem_congr_idx {α : Type*} {w : List α} {i j : ℕ}
    (hij : i = j) (hi : i < w.length) (hj : j < w.length) : w[i]'hi = w[j]'hj := by
  subst hij; rfl

private lemma getElem_congr_list {α : Type*} {u v : List α}
    (huv : u = v) {i : ℕ} (hu : i < u.length) (hv : i < v.length) : u[i]'hu = v[i]'hv := by
  subst huv; rfl

private lemma getElem?_getD_of_lt {α : Type*} {w : List α} {m : ℕ} (hm : m < w.length) (d : α) :
    w[m]?.getD d = w[m]'hm := by
  rw [List.getElem?_eq_getElem hm]
  rfl

end Helpers

section ForwardMap

/-- Coordinate map `φ(x)_i = (i + 1) + x_{i+1} - asc(x_0 ... x_{i+1})` (in `0`-indexed Lean
coordinates, matching `a_i = i + x_{i+1} - asc(x_1 ... x_{i+1})` for `1 ≤ i ≤ n`). -/
def phiCoordFun (n : ℕ) (x : Combinatorics.PrimitiveAscentSequence (n + 1))
    (i : Fin n) : ℕ :=
  i.1 + 1 + x i.succ - (x.toList.take (i.1 + 2)).ascentCount

/-- Definitional formula for `phiCoordFun`. -/
theorem phiCoordFun_def (n : ℕ) (x : Combinatorics.PrimitiveAscentSequence (n + 1))
    (i : Fin n) :
    phiCoordFun n x i = i.1 + 1 + x i.succ - (x.toList.take (i.1 + 2)).ascentCount := by
  rfl

private lemma ascentCount_take_add_two_le (n : ℕ)
    (x : Combinatorics.PrimitiveAscentSequence (n + 1)) (i : ℕ) :
    (x.toList.take (i + 2)).ascentCount ≤ i + 1 := by
  have h1 := List.ascentCount_le_pred_length (x.toList.take (i + 2))
  have h2 := List.length_take_le (i + 2) x.toList
  omega

/-- Exact integer identity for `phiCoordFun`, showing the natural-number subtraction never
underflows. -/
theorem phiCoordFun_coe_int (n : ℕ) (x : Combinatorics.PrimitiveAscentSequence (n + 1))
    (i : Fin n) :
    (phiCoordFun n x i : ℤ) =
      (i.1 + 1 : ℤ) + (x i.succ : ℤ) - ((x.toList.take (i.1 + 2)).ascentCount : ℤ) := by
  have hle : (x.toList.take (i.1 + 2)).ascentCount ≤ i.1 + 1 :=
    ascentCount_take_add_two_le n x i.1
  rw [phiCoordFun_def]
  omega

/-- **Lemma 3.1**: if `i < j` and `φ(x)_j ≤ φ(x)_i`, then `x_{j+1} < x_{i+1}`. -/
theorem phiCoordFun_succ_lt_of_le {n : ℕ}
    (x : Combinatorics.PrimitiveAscentSequence (n + 1)) {i j : Fin n} (hij : i < j)
    (h : phiCoordFun n x j ≤ phiCoordFun n x i) :
    x j.succ < x i.succ := by
  have hij_nat : i.1 < j.1 := hij
  have hi_int := phiCoordFun_coe_int n x i
  have hj_int := phiCoordFun_coe_int n x j
  have hsub := List.ascentCount_take_sub_le x.toList (i := i.1 + 2) (j := j.1 + 2) (by omega)
  have hge : x j.succ ≤ x i.succ := by omega
  have hlen : x.toList.length = n + 1 := x.length_toList
  have hi2_len : i.1 + 2 < x.toList.length := by omega
  have hj2_len : j.1 + 2 ≤ x.toList.length := by omega
  have hne : x.toList[i.1 + 1] ≠ x.toList[i.1 + 2] :=
    List.isChain_iff_getElem.mp x.isPrimitive (i.1 + 1) hi2_len
  have hxi : x i.succ = x.toList[i.1 + 1] := x.toAscentSequence.apply_eq_getElem i.succ
  have hxj : x j.succ = x.toList[j.1 + 1] := x.toAscentSequence.apply_eq_getElem j.succ
  rcases Nat.lt_trichotomy x.toList[i.1 + 2] x.toList[i.1 + 1] with hlt | heq | hgt
  · have hnot : ¬ x.toList[i.1 + 1] < x.toList[i.1 + 2] := Nat.not_lt.mpr hlt.le
    have hstep :
        (x.toList.take (i.1 + 3)).ascentCount = (x.toList.take (i.1 + 2)).ascentCount := by
      rw [List.ascentCount_take_add_two hi2_len, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim,
        Nat.add_zero]
    have hsub2 := List.ascentCount_take_sub_le x.toList (i := i.1 + 3) (j := j.1 + 2) (by omega)
    omega
  · exact (hne heq.symm).elim
  · have hstep :
        (x.toList.take (i.1 + 3)).ascentCount = (x.toList.take (i.1 + 2)).ascentCount + 1 := by
      rw [List.ascentCount_take_add_two hi2_len, ite_eq_left_iff.mpr fun h ↦ (h hgt).elim]
    have hdrop := List.ascentCount_take_eq_add_drop (w := x.toList)
      (i := i.1 + 2) (j := j.1 + 2) (by omega) hj2_len
    rw [show i.1 + 2 + 1 = i.1 + 3 from rfl] at hdrop
    let u := (x.toList.take (j.1 + 2)).drop (i.1 + 2)
    have hu_len : u.length = j.1 - i.1 := by
      dsimp only [u]
      rw [List.length_drop, List.length_take_of_le hj2_len]
      omega
    have hu_ne : u ≠ [] := by
      intro hempty
      have h0 := congrArg List.length hempty
      rw [hu_len, List.length_nil] at h0
      omega
    have hu_le := List.ascentCount_le_pred_length u
    have hu_lt : u.ascentCount < u.length - 1 := by
      by_contra hnot
      have hu_eq : u.ascentCount = u.length - 1 := by omega
      have hsort : u.SortedLT :=
        (List.ascentCount_eq_pred_length_iff_sortedLT hu_ne).mp hu_eq
      have hchain : u.IsChain (· < ·) := List.sortedLT_iff_isChain.mp hsort
      have hu_le_last : u[0]'(by omega) ≤ u[u.length - 1]'(by omega) :=
        isChain_lt_getElem_le hchain (Nat.zero_le _) (by omega)
      have hu0 : u[0]'(by omega) = x.toList[i.1 + 2] := by
        simp [u, List.getElem_drop, List.getElem_take]
      have hu_last_idx : i.1 + 2 + (u.length - 1) = j.1 + 1 := by omega
      have hu_last : u[u.length - 1]'(by omega) = x.toList[j.1 + 1] := by
        simp only [u, List.getElem_drop, List.getElem_take]
        exact getElem_congr_idx hu_last_idx _ _
      rw [hu0, hu_last] at hu_le_last
      omega
    have hdrop_lt : ((x.toList.take (j.1 + 2)).drop (i.1 + 2)).ascentCount < j.1 - i.1 - 1 := by
      simpa [u, hu_len] using hu_lt
    omega

/-- Lower bound `1 ≤ φ(x)_i` (part of Theorem 3.2 `\label{phi}`). -/
theorem phiCoordFun_one_le {n : ℕ} (x : Combinatorics.PrimitiveAscentSequence (n + 1))
    (i : Fin n) : 1 ≤ phiCoordFun n x i := by
  have hle : (x.toList.take (i.1 + 2)).ascentCount ≤ i.1 + 1 :=
    ascentCount_take_add_two_le n x i.1
  have hint := phiCoordFun_coe_int n x i
  have hlen : x.toList.length = n + 1 := x.length_toList
  have hi2_len : i.1 + 2 ≤ x.toList.length := by omega
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · omega
  · have htake_len : (x.toList.take (i.1 + 2)).length = i.1 + 2 := List.length_take_of_le hi2_len
    have hne : x.toList.take (i.1 + 2) ≠ [] := by
      intro hempty
      have h0 := congrArg List.length hempty
      rw [htake_len, List.length_nil] at h0
      omega
    have hsort : (x.toList.take (i.1 + 2)).SortedLT := by
      refine (List.ascentCount_eq_pred_length_iff_sortedLT hne).mp ?_
      rw [htake_len]
      omega
    have hchain : (x.toList.take (i.1 + 2)).IsChain (· < ·) :=
      List.sortedLT_iff_isChain.mp hsort
    have h01 :
        (x.toList.take (i.1 + 2))[0]'(by omega) <
          (x.toList.take (i.1 + 2))[1]'(by omega) :=
      List.isChain_iff_getElem.mp hchain 0 (by omega)
    have h1_le :
        (x.toList.take (i.1 + 2))[1]'(by omega) ≤
          (x.toList.take (i.1 + 2))[i.1 + 1]'(by omega) :=
      isChain_lt_getElem_le hchain (by omega) (by omega)
    have hx_eq : x i.succ = x.toList[i.1 + 1] := x.toAscentSequence.apply_eq_getElem i.succ
    simp only [List.getElem_take] at h01 h1_le
    omega

/-- Upper bound `φ(x)_i ≤ i + 1` (part of Theorem 3.2 `\label{phi}`). -/
theorem phiCoordFun_le_succ {n : ℕ} (x : Combinatorics.PrimitiveAscentSequence (n + 1))
    (i : Fin n) : phiCoordFun n x i ≤ i.1 + 1 := by
  have hint := phiCoordFun_coe_int n x i
  have hlen : x.toList.length = n + 1 := x.length_toList
  have hi1_len : i.1 + 1 < x.toList.length := by omega
  have hbound : x i.succ ≤ (x.toList.take (i.1 + 1)).ascentCount + 1 := by
    rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
      Combinatorics.AscentSequence.apply_eq_getElem x.toAscentSequence i.succ]
    exact x.isAscentSequence.getElem_le_ascentCount_take_add_one hi1_len (Nat.succ_pos i.1)
  have hmono : (x.toList.take (i.1 + 1)).ascentCount ≤ (x.toList.take (i.1 + 2)).ascentCount :=
    List.ascentCount_take_mono (Nat.le_succ (i.1 + 1))
  rcases Nat.lt_or_eq_of_le hbound with hlt | heq
  · omega
  · have hprev : x.toList[i.1] ≤ (x.toList.take (i.1 + 1)).ascentCount :=
      x.isAscentSequence.getElem_le_ascentCount_take_succ (by omega)
    have hxi : x i.succ = x.toList[i.1 + 1] := x.toAscentSequence.apply_eq_getElem i.succ
    have hasc : x.toList[i.1] < x.toList[i.1 + 1] := by omega
    have hstep :
        (x.toList.take (i.1 + 2)).ascentCount = (x.toList.take (i.1 + 1)).ascentCount + 1 := by
      rw [List.ascentCount_take_add_two hi1_len, ite_eq_left_iff.mpr fun h ↦ (h hasc).elim]
    omega

/-- **Theorem 3.2**: for every `210`-avoiding primitive ascent sequence `x` of
length `n + 1`, `phiCoordFun n x` lies in `NCoord n`. -/
theorem isNCoord_phiCoordFun {n : ℕ} (x : Combinatorics.PrimitiveAscentSequence (n + 1))
    (hx : x.Avoids210) : IsNCoord n (phiCoordFun n x) := by
  refine isNCoord_iff.mpr ⟨fun i ↦ ⟨phiCoordFun_one_le x i, phiCoordFun_le_succ x i⟩, ?_⟩
  rintro ⟨i, j, k, hij, hjk, hkj, hji⟩
  have hij_val : x j.succ < x i.succ := phiCoordFun_succ_lt_of_le x hij hji
  have hjk_val : x k.succ < x j.succ := phiCoordFun_succ_lt_of_le x hjk hkj
  rw [Combinatorics.PrimitiveAscentSequence.avoids210_iff, List.avoids210_iff_forall] at hx
  have hlen : x.toList.length = n + 1 := x.length_toList
  have hi_lt : i.1 + 1 < x.toList.length := by omega
  have hj_lt : j.1 + 1 < x.toList.length := by omega
  have hk_lt : k.1 + 1 < x.toList.length := by omega
  rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
    Combinatorics.AscentSequence.apply_eq_getElem,
    Combinatorics.AscentSequence.apply_eq_getElem] at hij_val hjk_val
  exact hx (i.1 + 1) (j.1 + 1) (k.1 + 1) hi_lt hj_lt hk_lt
    (Nat.add_lt_add_right hij 1) (Nat.add_lt_add_right hjk 1) hjk_val hij_val

/-- Coordinate image `φ(x) ∈ NCoord n` of `x ∈ PA_{n+1}(210)`. -/
def phiCoord (n : ℕ)
    (x : {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210}) : NCoord n :=
  ⟨phiCoordFun n x.1, isNCoord_phiCoordFun x.1 x.2⟩

/-- Definitional formula for `phiCoord`. -/
theorem phiCoord_def (n : ℕ)
    (x : {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210}) :
    phiCoord n x = ⟨phiCoordFun n x.1, isNCoord_phiCoordFun x.1 x.2⟩ := by
  rfl

/-- Evaluation of `(phiCoord n x).1` at coordinate `i`. -/
@[simp]
theorem phiCoord_apply_val (n : ℕ)
    (x : {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210}) (i : Fin n) :
    (phiCoord n x).1 i = phiCoordFun n x.1 i := by
  rfl

/-- Forward bijection `φ : PA_{n+1}(210) → NSet n` into `01`-fillings of `Δ_n`. -/
noncomputable def phi (n : ℕ)
    (x : {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210}) : NSet n :=
  (nSetEquivNCoord n).symm (phiCoord n x)

/-- Definitional formula for `phi`. -/
theorem phi_def (n : ℕ)
    (x : {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210}) :
    phi n x = (nSetEquivNCoord n).symm (phiCoord n x) := by
  rfl

/-- `phi n x` is the matrix filling corresponding to `phiCoord n x`. -/
@[simp]
theorem phi_eq_nSetEquivNCoord_symm (n : ℕ)
    (x : {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210}) :
    phi n x = (nSetEquivNCoord n).symm (phiCoord n x) := by
  rfl

/-- Entry characterization of the `01`-filling `(phi n x).1`. -/
theorem phi_apply_eq_one_iff (n : ℕ)
    (x : {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210}) {r c : ℕ} :
    (phi n x).1 r c = 1 ↔
      ∃ h : r + c < n, r + 1 = phiCoordFun n x.1 ⟨n - (c + 1), by omega⟩ := by
  simp only [phi_eq_nSetEquivNCoord_symm, nSetEquivNCoord_symm_apply_eq_one_iff,
    phiCoord_apply_val]

end ForwardMap

section BackwardMap

/-- Prefix sequence of length `m + 1` constructing `phiPrimeIntSeq n a` inductively in `ℤ`. -/
def phiPrimeIntPrefix (n : ℕ) (a : Fin n → ℕ) : ℕ → List ℤ
  | 0 => [0]
  | 1 => [0, 1]
  | i + 2 =>
    let prev := phiPrimeIntPrefix n a (i + 1)
    let next : ℤ :=
      if h : i + 1 < n then
        let asc : ℤ := (prev.ascentCount : ℤ)
        let cur : ℤ := (a ⟨i + 1, h⟩ : ℤ)
        let prv : ℤ := (a ⟨i, Nat.lt_of_succ_lt h⟩ : ℤ)
        if prv < cur then asc + 1 + cur - (i + 2 : ℤ)
        else asc + cur - (i + 2 : ℤ)
      else 0
    prev ++ [next]

/-- Recursive step formula for `phiPrimeIntPrefix n a (i + 2)`. -/
theorem phiPrimeIntPrefix_add_two (n : ℕ) (a : Fin n → ℕ) (i : ℕ) :
    phiPrimeIntPrefix n a (i + 2) =
      let prev := phiPrimeIntPrefix n a (i + 1)
      let next : ℤ :=
        if h : i + 1 < n then
          let asc : ℤ := (prev.ascentCount : ℤ)
          let cur : ℤ := (a ⟨i + 1, h⟩ : ℤ)
          let prv : ℤ := (a ⟨i, Nat.lt_of_succ_lt h⟩ : ℤ)
          if prv < cur then asc + 1 + cur - (i + 2 : ℤ)
          else asc + cur - (i + 2 : ℤ)
        else 0
      prev ++ [next] := by
  rfl

private lemma length_phiPrimeIntPrefix (n : ℕ) (a : Fin n → ℕ) (m : ℕ) :
    (phiPrimeIntPrefix n a m).length = m + 1 := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | i + 2 =>
    rw [phiPrimeIntPrefix_add_two]
    simp [length_phiPrimeIntPrefix n a (i + 1)]

private lemma take_phiPrimeIntPrefix (n : ℕ) (a : Fin n → ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (phiPrimeIntPrefix n a m₂).take (m₁ + 1) = phiPrimeIntPrefix n a m₁ := by
  induction m₂ with
  | zero =>
    obtain rfl : m₁ = 0 := Nat.eq_zero_of_le_zero h
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · rw [← length_phiPrimeIntPrefix n a (k + 1), List.take_length]
    · have hk : m₁ ≤ k := Nat.le_of_lt_succ hlt
      cases k with
      | zero =>
        obtain rfl : m₁ = 0 := Nat.eq_zero_of_le_zero hk
        rfl
      | succ i =>
        rw [phiPrimeIntPrefix_add_two, List.take_append_of_le_length
          (by rw [length_phiPrimeIntPrefix]; omega)]
        exact ih hk

/-- Integer-valued sequence `φ'(a)` of length `n + 1`, defined in `ℤ` so subtraction never
truncates prior to proving non-negativity. -/
def phiPrimeIntSeq (n : ℕ) (a : Fin n → ℕ) : List ℤ :=
  phiPrimeIntPrefix n a n

/-- Definitional formula for `phiPrimeIntSeq`. -/
theorem phiPrimeIntSeq_def (n : ℕ) (a : Fin n → ℕ) :
    phiPrimeIntSeq n a = phiPrimeIntPrefix n a n := by
  rfl

/-- Length of `phiPrimeIntSeq n a` is `n + 1`. -/
theorem length_phiPrimeIntSeq (n : ℕ) (a : Fin n → ℕ) :
    (phiPrimeIntSeq n a).length = n + 1 :=
  length_phiPrimeIntPrefix n a n

private lemma phiPrimeIntSeq_take_eq_prefix (n : ℕ) (a : Fin n → ℕ) {m : ℕ} (hm : m ≤ n) :
    (phiPrimeIntSeq n a).take (m + 1) = phiPrimeIntPrefix n a m :=
  take_phiPrimeIntPrefix n a hm

/-- Initial entry `(phiPrimeIntSeq n a)[0] = 0`. -/
theorem phiPrimeIntSeq_getElem_zero (n : ℕ) (a : Fin n → ℕ) :
    (phiPrimeIntSeq n a)[0]'(by rw [length_phiPrimeIntSeq]; exact Nat.succ_pos n) = 0 := by
  have htake : (phiPrimeIntSeq n a).take 1 = [0] :=
    phiPrimeIntSeq_take_eq_prefix n a (Nat.zero_le n)
  calc
    (phiPrimeIntSeq n a)[0]'(by rw [length_phiPrimeIntSeq]; exact Nat.succ_pos n)
      = ((phiPrimeIntSeq n a).take 1)[0]'(by rw [htake]; simp) := (List.getElem_take).symm
    _ = ([0] : List ℤ)[0]'(by simp) := getElem_congr_list htake _ _
    _ = 0 := rfl

/-- Second entry `(phiPrimeIntSeq n a)[1] = 1` when `1 ≤ n`. -/
theorem phiPrimeIntSeq_getElem_one {n : ℕ} (hn : 1 ≤ n) (a : Fin n → ℕ) :
    (phiPrimeIntSeq n a)[1]'(by rw [length_phiPrimeIntSeq]; omega) = 1 := by
  have htake : (phiPrimeIntSeq n a).take 2 = [0, 1] := phiPrimeIntSeq_take_eq_prefix n a hn
  calc
    (phiPrimeIntSeq n a)[1]'(by rw [length_phiPrimeIntSeq]; omega)
      = ((phiPrimeIntSeq n a).take 2)[1]'(by rw [htake]; simp) := (List.getElem_take).symm
    _ = ([0, 1] : List ℤ)[1]'(by simp) := getElem_congr_list htake _ _
    _ = 1 := rfl

/-- Inductive recurrence for `(phiPrimeIntSeq n a)[i + 2]` matching Section 3.1 of the paper. -/
theorem phiPrimeIntSeq_getElem_add_two {n : ℕ} (a : Fin n → ℕ) {i : ℕ} (hi : i + 1 < n) :
    (phiPrimeIntSeq n a)[i + 2]'(by rw [length_phiPrimeIntSeq]; omega) =
      if a ⟨i, Nat.lt_of_succ_lt hi⟩ < a ⟨i + 1, hi⟩ then
        (((phiPrimeIntSeq n a).take (i + 2)).ascentCount : ℤ) + 1 +
          (a ⟨i + 1, hi⟩ : ℤ) - (i + 2 : ℤ)
      else
        (((phiPrimeIntSeq n a).take (i + 2)).ascentCount : ℤ) +
          (a ⟨i + 1, hi⟩ : ℤ) - (i + 2 : ℤ) := by
  have htake : (phiPrimeIntSeq n a).take (i + 3) = phiPrimeIntPrefix n a (i + 2) :=
    phiPrimeIntSeq_take_eq_prefix n a hi
  have hprev : (phiPrimeIntSeq n a).take (i + 2) = phiPrimeIntPrefix n a (i + 1) :=
    phiPrimeIntSeq_take_eq_prefix n a (Nat.le_of_lt hi)
  have hget :
      (phiPrimeIntSeq n a)[i + 2]'(by rw [length_phiPrimeIntSeq]; omega) =
        (phiPrimeIntPrefix n a (i + 2))[i + 2]'(by rw [length_phiPrimeIntPrefix]; omega) :=
    calc
      (phiPrimeIntSeq n a)[i + 2]'(by rw [length_phiPrimeIntSeq]; omega)
        = ((phiPrimeIntSeq n a).take (i + 3))[i + 2]'(by
            rw [htake, length_phiPrimeIntPrefix]; omega) :=
          (List.getElem_take).symm
      _ = (phiPrimeIntPrefix n a (i + 2))[i + 2]'(by rw [length_phiPrimeIntPrefix]; omega) :=
          getElem_congr_list htake _ _
  rw [hget]
  simp only [phiPrimeIntPrefix_add_two]
  rw [List.getElem_append_right (by rw [length_phiPrimeIntPrefix])]
  have hlen : (phiPrimeIntPrefix n a (i + 1)).length = i + 2 := length_phiPrimeIntPrefix n a (i + 1)
  have hsub : i + 2 - (phiPrimeIntPrefix n a (i + 1)).length = 0 := by omega
  simp only [hsub, List.getElem_cons_zero, hprev, Int.ofNat_lt]
  simp [hi]

private lemma phiPrimeIntSeq_lem2_aux {n : ℕ} (a : NCoord n) :
    (∀ (i : ℕ) (hi : i < n),
      (phiPrimeIntSeq n a.1)[i + 1]'(by rw [length_phiPrimeIntSeq]; omega) =
        (((phiPrimeIntSeq n a.1).take (i + 2)).ascentCount : ℤ) +
          (a.1 ⟨i, hi⟩ : ℤ) - (i + 1 : ℤ)) ∧
    (∀ (i : ℕ) (hi : i + 1 < n),
      (a.1 ⟨i, Nat.lt_of_succ_lt hi⟩ < a.1 ⟨i + 1, hi⟩ →
        (phiPrimeIntSeq n a.1)[i + 1]'(by rw [length_phiPrimeIntSeq]; omega) <
          (phiPrimeIntSeq n a.1)[i + 2]'(by rw [length_phiPrimeIntSeq]; omega)) ∧
      (a.1 ⟨i + 1, hi⟩ ≤ a.1 ⟨i, Nat.lt_of_succ_lt hi⟩ →
        (phiPrimeIntSeq n a.1)[i + 2]'(by rw [length_phiPrimeIntSeq]; omega) <
          (phiPrimeIntSeq n a.1)[i + 1]'(by rw [length_phiPrimeIntSeq]; omega))) := by
  have heq : ∀ (i : ℕ) (hi : i < n),
      (phiPrimeIntSeq n a.1)[i + 1]'(by rw [length_phiPrimeIntSeq]; omega) =
        (((phiPrimeIntSeq n a.1).take (i + 2)).ascentCount : ℤ) +
          (a.1 ⟨i, hi⟩ : ℤ) - (i + 1 : ℤ) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have ha0_1 : 1 ≤ a.1 ⟨0, hi⟩ := a.2.one_le ⟨0, hi⟩
      have ha0_le : a.1 ⟨0, hi⟩ ≤ 1 := a.2.le_succ ⟨0, hi⟩
      have ha0 : a.1 ⟨0, hi⟩ = 1 := by omega
      have h1 : (phiPrimeIntSeq n a.1)[1]'(by rw [length_phiPrimeIntSeq]; omega) = 1 :=
        phiPrimeIntSeq_getElem_one hi a.1
      have htake : (phiPrimeIntSeq n a.1).take 2 = [0, 1] :=
        phiPrimeIntSeq_take_eq_prefix n a.1 hi
      have hasc : ((phiPrimeIntSeq n a.1).take 2).ascentCount = 1 := by
        rw [htake, List.ascentCount_cons_cons, List.ascentCount_singleton]
        norm_num
      rw [h1, hasc, ha0]
      norm_num
    | succ j ih =>
      intro hi
      have hj : j < n := Nat.lt_of_succ_lt hi
      have hprev := ih hj
      have hlen : (phiPrimeIntSeq n a.1).length = n + 1 := length_phiPrimeIntSeq n a.1
      have hstep := phiPrimeIntSeq_getElem_add_two a.1 hi
      have hasc_step := List.ascentCount_take_add_two (w := phiPrimeIntSeq n a.1) (i := j + 1)
        (by rw [hlen]; omega)
      simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl,
        show (1 : ℕ) + 2 = 3 from rfl] at hasc_step ⊢
      by_cases hlt : a.1 ⟨j, hj⟩ < a.1 ⟨j + 1, hi⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim] at hstep
        have hcmp :
            (phiPrimeIntSeq n a.1)[j + 1]'(by rw [hlen]; omega) <
              (phiPrimeIntSeq n a.1)[j + 2]'(by rw [hlen]; omega) := by
          omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hcmp).elim] at hasc_step
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim] at hstep
        have hcmp :
            (phiPrimeIntSeq n a.1)[j + 2]'(by rw [hlen]; omega) <
              (phiPrimeIntSeq n a.1)[j + 1]'(by rw [hlen]; omega) := by
          omega
        have hnot :
            ¬ (phiPrimeIntSeq n a.1)[j + 1]'(by rw [hlen]; omega) <
              (phiPrimeIntSeq n a.1)[j + 2]'(by rw [hlen]; omega) :=
          Int.not_lt.mpr hcmp.le
        rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at hasc_step
        omega
  refine ⟨heq, fun i hi ↦ ⟨fun hlt ↦ ?_, fun hle ↦ ?_⟩⟩
  · have hstep := phiPrimeIntSeq_getElem_add_two a.1 hi
    have hprev := heq i (Nat.lt_of_succ_lt hi)
    rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim] at hstep
    omega
  · have hstep := phiPrimeIntSeq_getElem_add_two a.1 hi
    have hprev := heq i (Nat.lt_of_succ_lt hi)
    have hnot : ¬ a.1 ⟨i, Nat.lt_of_succ_lt hi⟩ < a.1 ⟨i + 1, hi⟩ := Nat.not_lt.mpr hle
    rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at hstep
    omega

/-- **Lemma 3.3 (`\label{lem2}`, identity)**: `(phiPrimeIntSeq n a.1)[i + 1]` equals
`asc(x_1 ... x_{i+1}) + a_i - i` (in `1`-indexed notation) for all `i < n`. -/
theorem phiPrimeIntSeq_eq_ascentCount_add_sub {n : ℕ} (a : NCoord n) {i : ℕ} (hi : i < n) :
    (phiPrimeIntSeq n a.1)[i + 1]'(by rw [length_phiPrimeIntSeq]; omega) =
      (((phiPrimeIntSeq n a.1).take (i + 2)).ascentCount : ℤ) +
        (a.1 ⟨i, hi⟩ : ℤ) - (i + 1 : ℤ) :=
  (phiPrimeIntSeq_lem2_aux a).1 i hi

/-- **Lemma 3.3 (`\label{lem2}`, ascent step)**: if `a_i < a_{i+1}`, then `x_{i+1} < x_{i+2}`. -/
theorem phiPrimeIntSeq_getElem_lt_of_lt {n : ℕ} (a : NCoord n) {i : ℕ} (hi : i + 1 < n)
    (hlt : a.1 ⟨i, Nat.lt_of_succ_lt hi⟩ < a.1 ⟨i + 1, hi⟩) :
    (phiPrimeIntSeq n a.1)[i + 1]'(by rw [length_phiPrimeIntSeq]; omega) <
      (phiPrimeIntSeq n a.1)[i + 2]'(by rw [length_phiPrimeIntSeq]; omega) :=
  ((phiPrimeIntSeq_lem2_aux a).2 i hi).1 hlt

/-- **Lemma 3.3 (`\label{lem2}`, descent step)**: if `a_{i+1} ≤ a_i`, then
`x_{i+2} < x_{i+1}`. -/
theorem phiPrimeIntSeq_getElem_lt_of_le {n : ℕ} (a : NCoord n) {i : ℕ} (hi : i + 1 < n)
    (hle : a.1 ⟨i + 1, hi⟩ ≤ a.1 ⟨i, Nat.lt_of_succ_lt hi⟩) :
    (phiPrimeIntSeq n a.1)[i + 2]'(by rw [length_phiPrimeIntSeq]; omega) <
      (phiPrimeIntSeq n a.1)[i + 1]'(by rw [length_phiPrimeIntSeq]; omega) :=
  ((phiPrimeIntSeq_lem2_aux a).2 i hi).2 hle

private lemma phiPrimeIntSeq_valley_step {n : ℕ} (a : NCoord n) {k d : ℕ}
    (hk1 : 1 ≤ k) (hkd : k < d) (hd : d < n)
    (hk_desc : ¬ (phiPrimeIntSeq n a.1)[k]'(by rw [length_phiPrimeIntSeq]; omega) <
      (phiPrimeIntSeq n a.1)[k + 1]'(by rw [length_phiPrimeIntSeq]; omega))
    (hd_desc : ¬ (phiPrimeIntSeq n a.1)[d]'(by rw [length_phiPrimeIntSeq]; omega) <
      (phiPrimeIntSeq n a.1)[d + 1]'(by rw [length_phiPrimeIntSeq]; omega))
    (hmid : ∀ (t : ℕ) (_ht1 : k + 1 ≤ t) (ht2 : t < d),
      (phiPrimeIntSeq n a.1)[t]'(by rw [length_phiPrimeIntSeq]; omega) <
        (phiPrimeIntSeq n a.1)[t + 1]'(by rw [length_phiPrimeIntSeq]; omega)) :
    (phiPrimeIntSeq n a.1)[k + 1]'(by rw [length_phiPrimeIntSeq]; omega) ≤
      (phiPrimeIntSeq n a.1)[d + 1]'(by rw [length_phiPrimeIntSeq]; omega) := by
  have hlen : (phiPrimeIntSeq n a.1).length = n + 1 := length_phiPrimeIntSeq n a.1
  have ha_k : a.1 ⟨k, by omega⟩ ≤ a.1 ⟨k - 1, by omega⟩ := by
    by_contra hnot
    have hlt_a : a.1 ⟨k - 1, by omega⟩ < a.1 ⟨k - 1 + 1, by omega⟩ := by
      have hfin : (⟨k - 1 + 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact Nat.lt_of_not_ge hnot
    have hlt := phiPrimeIntSeq_getElem_lt_of_lt a (i := k - 1) (by omega) hlt_a
    rw [getElem_congr_idx (show k - 1 + 1 = k by omega)
        (by rw [hlen]; omega) (by rw [hlen]; omega),
      getElem_congr_idx (show k - 1 + 2 = k + 1 by omega)
        (by rw [hlen]; omega) (by rw [hlen]; omega)] at hlt
    exact hk_desc hlt
  have ha_d : a.1 ⟨d, hd⟩ ≤ a.1 ⟨d - 1, by omega⟩ := by
    by_contra hnot
    have hlt_a : a.1 ⟨d - 1, by omega⟩ < a.1 ⟨d - 1 + 1, by omega⟩ := by
      have hfin : (⟨d - 1 + 1, by omega⟩ : Fin n) = ⟨d, hd⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hfin]
      exact Nat.lt_of_not_ge hnot
    have hlt := phiPrimeIntSeq_getElem_lt_of_lt a (i := d - 1) (by omega) hlt_a
    rw [getElem_congr_idx (show d - 1 + 1 = d by omega)
        (by rw [hlen]; omega) (by rw [hlen]; omega),
      getElem_congr_idx (show d - 1 + 2 = d + 1 by omega)
        (by rw [hlen]; omega) (by rw [hlen]; omega)] at hlt
    exact hd_desc hlt
  have ha_kd : a.1 ⟨k, by omega⟩ < a.1 ⟨d, hd⟩ := by
    by_contra hnot
    exact a.2.not_triple (i := ⟨k - 1, by omega⟩) (j := ⟨k, by omega⟩) (k := ⟨d, hd⟩)
      (by change k - 1 < k; omega) (by change k < d; exact hkd) (Nat.le_of_not_gt hnot) ha_k
  have hasc_mid :
      ((phiPrimeIntSeq n a.1).take (d + 1)).ascentCount =
        ((phiPrimeIntSeq n a.1).take (k + 2)).ascentCount + (d - (k + 1)) := by
    have h := ascentCount_take_eq_add_of_forall_lt (w := phiPrimeIntSeq n a.1)
      (a := k + 1) (b := d) (by omega) (by rw [hlen]; omega)
      fun t ht1 ht2 ↦ hmid t ht1 ht2
    simpa [Nat.add_assoc] using h
  have hasc_d :
      ((phiPrimeIntSeq n a.1).take (d + 2)).ascentCount =
        ((phiPrimeIntSeq n a.1).take (d + 1)).ascentCount := by
    rw [List.ascentCount_take_add_two (by rw [hlen]; omega),
      ite_eq_right_iff.mpr fun h ↦ (hd_desc h).elim, Nat.add_zero]
  have hk_eq := phiPrimeIntSeq_eq_ascentCount_add_sub a (i := k) (by omega)
  have hd_eq := phiPrimeIntSeq_eq_ascentCount_add_sub a (i := d) hd
  omega

/-- Non-negativity `0 ≤ (phiPrimeIntSeq n a.1)[m]` for all `m < n + 1` (part of Theorem 3.4
`\label{psi}`). -/
theorem phiPrimeIntSeq_getElem_nonneg {n : ℕ} (a : NCoord n) {m : ℕ} (hm : m < n + 1) :
    0 ≤ (phiPrimeIntSeq n a.1)[m]'(by rw [length_phiPrimeIntSeq]; omega) := by
  have hlen : (phiPrimeIntSeq n a.1).length = n + 1 := length_phiPrimeIntSeq n a.1
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | i
    · rw [phiPrimeIntSeq_getElem_zero]
    · rw [phiPrimeIntSeq_getElem_one (by omega) a.1]
      omega
    · have hi : i + 1 < n := by omega
      simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl]
      by_cases hlt : a.1 ⟨i, Nat.lt_of_succ_lt hi⟩ < a.1 ⟨i + 1, hi⟩
      · have hlt_val := phiPrimeIntSeq_getElem_lt_of_lt a hi hlt
        have hprev := ih (i + 1) (by omega) (by omega)
        omega
      · have hd_desc : ¬ (phiPrimeIntSeq n a.1)[i + 1]'(by rw [hlen]; omega) <
            (phiPrimeIntSeq n a.1)[i + 2]'(by rw [hlen]; omega) := by
          have hlt_val := phiPrimeIntSeq_getElem_lt_of_le a hi (Nat.le_of_not_gt hlt)
          omega
        have heq := phiPrimeIntSeq_eq_ascentCount_add_sub a (i := i + 1) hi
        simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl,
          show (1 : ℕ) + 2 = 3 from rfl] at heq
        have hasc_le : ((phiPrimeIntSeq n a.1).take (i + 3)).ascentCount ≤ i + 2 := by
          have h1 := List.ascentCount_le_pred_length ((phiPrimeIntSeq n a.1).take (i + 3))
          have h2 := List.length_take_le (i + 3) (phiPrimeIntSeq n a.1)
          omega
        have hasc_prev : ((phiPrimeIntSeq n a.1).take (i + 2)).ascentCount ≤ i + 1 := by
          have h1 := List.ascentCount_le_pred_length ((phiPrimeIntSeq n a.1).take (i + 2))
          have h2 := List.length_take_le (i + 2) (phiPrimeIntSeq n a.1)
          omega
        rcases Nat.lt_or_eq_of_le hasc_prev with hasc_lt | hasc_eq
        · have hex_desc : ∃ t, 1 ≤ t ∧ t ≤ i ∧
              ¬ (phiPrimeIntSeq n a.1)[t]?.getD 0 <
                (phiPrimeIntSeq n a.1)[t + 1]?.getD 0 := by
            by_contra hnone
            push Not at hnone
            have h01 : (phiPrimeIntSeq n a.1)[0]'(by rw [hlen]; omega) <
                (phiPrimeIntSeq n a.1)[1]'(by rw [hlen]; omega) := by
              rw [phiPrimeIntSeq_getElem_zero, phiPrimeIntSeq_getElem_one (by omega) a.1]
              omega
            have hfull : ∀ (t : ℕ) (_ht0 : 0 ≤ t) (ht : t < i + 1),
                (phiPrimeIntSeq n a.1)[t]'(by rw [hlen]; omega) <
                  (phiPrimeIntSeq n a.1)[t + 1]'(by rw [hlen]; omega) := by
              intro t _ ht
              rcases Nat.eq_zero_or_pos t with rfl | ht_pos
              · exact h01
              · have hgt := hnone t ht_pos (Nat.le_of_lt_succ ht)
                rwa [getElem?_getD_of_lt (by rw [hlen]; omega),
                  getElem?_getD_of_lt (by rw [hlen]; omega)] at hgt
            have hasc_full := ascentCount_take_eq_add_of_forall_lt (w := phiPrimeIntSeq n a.1)
              (a := 0) (b := i + 1) (Nat.zero_le _) (by rw [hlen]; omega) hfull
            rw [List.ascentCount_take_one, Nat.zero_add, Nat.sub_zero] at hasc_full
            simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl] at hasc_full
            omega
          obtain ⟨k, hk1, hki, hk_desc_d, hmax⟩ := exists_max_nat_le hex_desc
          have hk_desc : ¬ (phiPrimeIntSeq n a.1)[k]'(by rw [hlen]; omega) <
              (phiPrimeIntSeq n a.1)[k + 1]'(by rw [hlen]; omega) := by
            rwa [← getElem?_getD_of_lt (by rw [hlen]; omega) 0,
              ← getElem?_getD_of_lt (by rw [hlen]; omega) 0]
          have hstep := phiPrimeIntSeq_valley_step a hk1 (by omega) hi hk_desc hd_desc
            fun t ht1 ht2 ↦ by
              by_contra hnot
              apply hmax t (by omega) (by omega)
              rwa [getElem?_getD_of_lt (by rw [hlen]; omega),
                getElem?_getD_of_lt (by rw [hlen]; omega)]
          simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl] at hstep
          have hk_nonneg := ih (k + 1) (by omega) (by omega)
          omega
        · have ha_one := a.2.one_le ⟨i + 1, hi⟩
          have hasc_step :
              ((phiPrimeIntSeq n a.1).take (i + 3)).ascentCount =
                ((phiPrimeIntSeq n a.1).take (i + 2)).ascentCount := by
            rw [List.ascentCount_take_add_two (by rw [hlen]; omega)]
            simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl]
            rw [ite_eq_right_iff.mpr fun h ↦ (hd_desc h).elim, Nat.add_zero]
          omega

private lemma phiPrimeIntSeq_valley_mono {n : ℕ} (a : NCoord n) {d₁ d₂ : ℕ}
    (hd1 : 1 ≤ d₁) (hd12 : d₁ ≤ d₂) (hd2 : d₂ < n)
    (h1 : ¬ (phiPrimeIntSeq n a.1)[d₁]'(by rw [length_phiPrimeIntSeq]; omega) <
      (phiPrimeIntSeq n a.1)[d₁ + 1]'(by rw [length_phiPrimeIntSeq]; omega))
    (h2 : ¬ (phiPrimeIntSeq n a.1)[d₂]'(by rw [length_phiPrimeIntSeq]; omega) <
      (phiPrimeIntSeq n a.1)[d₂ + 1]'(by rw [length_phiPrimeIntSeq]; omega)) :
    (phiPrimeIntSeq n a.1)[d₁ + 1]'(by rw [length_phiPrimeIntSeq]; omega) ≤
      (phiPrimeIntSeq n a.1)[d₂ + 1]'(by rw [length_phiPrimeIntSeq]; omega) := by
  have hlen : (phiPrimeIntSeq n a.1).length = n + 1 := length_phiPrimeIntSeq n a.1
  induction d₂ using Nat.strong_induction_on with
  | ind d₂ ih =>
    rcases Nat.eq_or_lt_of_le hd12 with rfl | hlt12
    · exact le_rfl
    · have hex : ∃ t, d₁ ≤ t ∧ t ≤ d₂ - 1 ∧
          ¬ (phiPrimeIntSeq n a.1)[t]?.getD 0 <
            (phiPrimeIntSeq n a.1)[t + 1]?.getD 0 := by
        refine ⟨d₁, le_rfl, by omega, ?_⟩
        rwa [getElem?_getD_of_lt (by rw [hlen]; omega),
          getElem?_getD_of_lt (by rw [hlen]; omega)]
      obtain ⟨k, hk1, hk2, hk_desc_d, hmax⟩ := exists_max_nat_le hex
      have hk_desc : ¬ (phiPrimeIntSeq n a.1)[k]'(by rw [hlen]; omega) <
          (phiPrimeIntSeq n a.1)[k + 1]'(by rw [hlen]; omega) := by
        rwa [← getElem?_getD_of_lt (by rw [hlen]; omega) 0,
          ← getElem?_getD_of_lt (by rw [hlen]; omega) 0]
      have hmid : ∀ (t : ℕ) (_ht1 : k + 1 ≤ t) (ht2 : t < d₂),
          (phiPrimeIntSeq n a.1)[t]'(by rw [hlen]; omega) <
            (phiPrimeIntSeq n a.1)[t + 1]'(by rw [hlen]; omega) := by
        intro t ht1 ht2
        by_contra hnot
        apply hmax t (by omega) (by omega)
        rwa [getElem?_getD_of_lt (by rw [hlen]; omega),
          getElem?_getD_of_lt (by rw [hlen]; omega)]
      have hih : (phiPrimeIntSeq n a.1)[d₁ + 1]'(by rw [hlen]; omega) ≤
          (phiPrimeIntSeq n a.1)[k + 1]'(by rw [hlen]; omega) :=
        ih k (by omega) (by omega) (by omega) h1 hk_desc
      exact hih.trans (phiPrimeIntSeq_valley_step a (by omega) (by omega) hd2 hk_desc h2 hmid)

/-- Natural-number list obtained by mapping `phiPrimeIntSeq n a.1` via `Int.toNat`. -/
def phiPrimeList (n : ℕ) (a : NCoord n) : List ℕ :=
  (phiPrimeIntSeq n a.1).map Int.toNat

/-- Definitional formula for `phiPrimeList`. -/
theorem phiPrimeList_def (n : ℕ) (a : NCoord n) :
    phiPrimeList n a = (phiPrimeIntSeq n a.1).map Int.toNat := by
  rfl

/-- Length of `phiPrimeList n a` is `n + 1`. -/
theorem length_phiPrimeList (n : ℕ) (a : NCoord n) : (phiPrimeList n a).length = n + 1 := by
  rw [phiPrimeList_def, List.length_map, length_phiPrimeIntSeq]

/-- Casting `(phiPrimeList n a)[k]` to `ℤ` recovers `(phiPrimeIntSeq n a.1)[k]` identically. -/
theorem phiPrimeList_getElem_coe_int {n : ℕ} (a : NCoord n) {k : ℕ} (hk : k < n + 1) :
    ((phiPrimeList n a)[k]'(by rw [length_phiPrimeList]; exact hk) : ℤ) =
      (phiPrimeIntSeq n a.1)[k]'(by rw [length_phiPrimeIntSeq]; exact hk) := by
  have hnonneg := phiPrimeIntSeq_getElem_nonneg a hk
  simp only [phiPrimeList_def, List.getElem_map]
  exact Int.toNat_of_nonneg hnonneg

private lemma ascentCount_map_toNat {l : List ℤ} (hl : ∀ x ∈ l, 0 ≤ x) :
    (l.map Int.toNat).ascentCount = l.ascentCount := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b ys =>
      have ha : 0 ≤ a := hl a List.mem_cons_self
      have hb : 0 ≤ b := hl b (List.mem_cons_of_mem a List.mem_cons_self)
      have hys : ∀ x ∈ b :: ys, 0 ≤ x := fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
      have hcmp : a.toNat < b.toNat ↔ a < b := by omega
      have ih' := ih hys
      simp only [List.map_cons] at ih'
      simp only [List.map_cons, List.ascentCount_cons_cons, ih']
      congr 1
      by_cases hab : a < b
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (hcmp.mpr hab)).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hab).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hab (hcmp.mp h)).elim,
          ite_eq_right_iff.mpr fun h ↦ (hab h).elim]

/-- Prefix ascent counts of `phiPrimeList n a` match those of `phiPrimeIntSeq n a.1`. -/
theorem ascentCount_take_phiPrimeList (n : ℕ) (a : NCoord n) (m : ℕ) :
    ((phiPrimeList n a).take m).ascentCount = ((phiPrimeIntSeq n a.1).take m).ascentCount := by
  rw [phiPrimeList_def, ← List.map_take]
  refine ascentCount_map_toNat fun x hx ↦ ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hx)
  exact phiPrimeIntSeq_getElem_nonneg a (hk.trans_eq (length_phiPrimeIntSeq n a.1))

/-- `phiPrimeList n a` is a primitive ascent sequence (part of Theorem 3.4 `\label{psi}`). -/
theorem isPrimitiveAscentSequence_phiPrimeList {n : ℕ} (a : NCoord n) :
    (phiPrimeList n a).IsPrimitiveAscentSequence := by
  have hlen_int : (phiPrimeIntSeq n a.1).length = n + 1 := length_phiPrimeIntSeq n a.1
  have hlen_nat : (phiPrimeList n a).length = n + 1 := length_phiPrimeList n a
  rw [List.isPrimitiveAscentSequence_iff, List.isAscentSequence_iff]
  refine ⟨⟨fun _ ↦ ?_, fun k hk hk0 ↦ ?_⟩, List.isChain_iff_getElem.mpr fun k hk ↦ ?_⟩
  · have hz := phiPrimeList_getElem_coe_int a (k := 0) (Nat.succ_pos n)
    rw [phiPrimeIntSeq_getElem_zero] at hz
    omega
  · have hkn : k < n + 1 := hk.trans_eq hlen_nat
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hi : i < n := by omega
    have hz := phiPrimeList_getElem_coe_int a (k := i + 1) hkn
    rw [ascentCount_take_phiPrimeList]
    rcases i with _ | j
    · rw [phiPrimeIntSeq_getElem_one (by omega) a.1] at hz
      omega
    · have hstep := phiPrimeIntSeq_getElem_add_two a.1 hi
      have hle := a.2.le_succ ⟨j + 1, hi⟩
      dsimp only at hle
      simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl] at hz ⊢
      split_ifs at hstep
      · omega
      · omega
  · have hk1 : k + 1 < n + 1 := hk.trans_eq hlen_nat
    have hz1 := phiPrimeList_getElem_coe_int a (k := k) (by omega)
    have hz2 := phiPrimeList_getElem_coe_int a (k := k + 1) hk1
    rcases k with _ | j
    · rw [phiPrimeIntSeq_getElem_zero] at hz1
      rw [phiPrimeIntSeq_getElem_one (by omega) a.1] at hz2
      omega
    · have hj : j + 1 < n := by omega
      simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl] at hz2 ⊢
      by_cases hlt : a.1 ⟨j, Nat.lt_of_succ_lt hj⟩ < a.1 ⟨j + 1, hj⟩
      · have hcmp := phiPrimeIntSeq_getElem_lt_of_lt a hj hlt
        omega
      · have hcmp := phiPrimeIntSeq_getElem_lt_of_le a hj (Nat.le_of_not_gt hlt)
        omega

private lemma phiPrimeIntSeq_coord_ge_of_single_descent {n : ℕ} (a : NCoord n) {u v d : ℕ}
    (huv : u ≤ v) (hv : v < n)
    (hdesc : ∀ (t : ℕ) (_ht1 : u + 1 ≤ t) (ht2 : t < v + 1) (_htd : t ≠ d),
      (phiPrimeIntSeq n a.1)[t]'(by rw [length_phiPrimeIntSeq]; omega) <
        (phiPrimeIntSeq n a.1)[t + 1]'(by rw [length_phiPrimeIntSeq]; omega))
    (hgt : (phiPrimeIntSeq n a.1)[v + 1]'(by rw [length_phiPrimeIntSeq]; omega) <
      (phiPrimeIntSeq n a.1)[u + 1]'(by rw [length_phiPrimeIntSeq]; omega)) :
    a.1 ⟨v, hv⟩ ≤ a.1 ⟨u, by omega⟩ := by
  have hlen : (phiPrimeIntSeq n a.1).length = n + 1 := length_phiPrimeIntSeq n a.1
  have hu_eq := phiPrimeIntSeq_eq_ascentCount_add_sub a (i := u) (by omega)
  have hv_eq := phiPrimeIntSeq_eq_ascentCount_add_sub a (i := v) hv
  have hasc := ascentCount_take_add_one_ge_of_single_exception (w := phiPrimeIntSeq n a.1)
    (a := u + 1) (b := v + 1) (d := d) (by omega) (by rw [hlen]; omega) hdesc
  have hdiff : (v + 1 : ℕ) - (u + 1) = v - u := by omega
  rw [hdiff] at hasc
  simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl] at hasc
  omega

/-- `phiPrimeList n a` avoids the pattern `210` (part of Theorem 3.4 `\label{psi}`). -/
theorem avoids210_phiPrimeList {n : ℕ} (a : NCoord n) : (phiPrimeList n a).Avoids210 := by
  rw [List.avoids210_iff_forall]
  intro p q r hp hq hr hpq hqr hrq hqp
  have hlen_nat : (phiPrimeList n a).length = n + 1 := length_phiPrimeList n a
  have hlen_int : (phiPrimeIntSeq n a.1).length = n + 1 := length_phiPrimeIntSeq n a.1
  have hpn : p < n + 1 := hp.trans_eq hlen_nat
  have hqn : q < n + 1 := hq.trans_eq hlen_nat
  have hrn : r < n + 1 := hr.trans_eq hlen_nat
  have hqp_int : (phiPrimeIntSeq n a.1)[q]'(by rw [hlen_int]; exact hqn) <
      (phiPrimeIntSeq n a.1)[p]'(by rw [hlen_int]; exact hpn) := by
    have := phiPrimeList_getElem_coe_int a hpn
    have := phiPrimeList_getElem_coe_int a hqn
    omega
  have hrq_int : (phiPrimeIntSeq n a.1)[r]'(by rw [hlen_int]; exact hrn) <
      (phiPrimeIntSeq n a.1)[q]'(by rw [hlen_int]; exact hqn) := by
    have := phiPrimeList_getElem_coe_int a hqn
    have := phiPrimeList_getElem_coe_int a hrn
    omega
  have hex_p : ∃ m, 0 ≤ m ∧ m ≤ q - 1 ∧
      (phiPrimeIntSeq n a.1)[q]'(by rw [hlen_int]; exact hqn) <
        (phiPrimeIntSeq n a.1)[m]?.getD 0 := by
    refine ⟨p, Nat.zero_le p, by omega, ?_⟩
    rwa [getElem?_getD_of_lt (by rw [hlen_int]; exact hpn)]
  obtain ⟨p', _, hp'q, hp'lt_d, hp'max⟩ := exists_max_nat_le hex_p
  have hp'lt : (phiPrimeIntSeq n a.1)[q]'(by rw [hlen_int]; exact hqn) <
      (phiPrimeIntSeq n a.1)[p']'(by rw [hlen_int]; omega) := by
    rw [← getElem?_getD_of_lt (m := p') (by rw [hlen_int]; omega) 0]
    exact hp'lt_d
  have hp'_pos : 1 ≤ p' := by
    by_contra hnot
    obtain rfl : p' = 0 := by omega
    rw [phiPrimeIntSeq_getElem_zero] at hp'lt
    have hq_nonneg := phiPrimeIntSeq_getElem_nonneg a hqn
    omega
  have hqp'_int : (phiPrimeIntSeq n a.1)[q]'(by rw [hlen_int]; exact hqn) <
      (phiPrimeIntSeq n a.1)[p']'(by rw [hlen_int]; omega) := hp'lt
  have hp'_mid : ∀ (m : ℕ) (_hm1 : p' < m) (hm2 : m < q),
      (phiPrimeIntSeq n a.1)[m]'(by rw [hlen_int]; omega) ≤
        (phiPrimeIntSeq n a.1)[q]'(by rw [hlen_int]; exact hqn) := by
    intro m hm1 hm2
    by_contra hnot
    apply hp'max m hm1 (by omega)
    rw [getElem?_getD_of_lt (by rw [hlen_int]; omega)]
    exact Int.lt_of_not_ge hnot
  let p0 : ℕ := p' - 1
  let q0 : ℕ := q - 1
  let r0 : ℕ := r - 1
  have hp0_eq : p0 + 1 = p' := by omega
  have hq0_eq : q0 + 1 = q := by omega
  have hr0_eq : r0 + 1 = r := by omega
  have hp0q0 : p0 < q0 := by omega
  have hq0r0 : q0 < r0 := by omega
  have hr0n : r0 < n := by omega
  by_cases hex2 : ∃ t, p' + 1 ≤ t ∧ t ≤ q0 ∧
      ¬ (phiPrimeIntSeq n a.1)[t]?.getD 0 <
        (phiPrimeIntSeq n a.1)[t + 1]?.getD 0
  · obtain ⟨d, hd1, hd2, hd_desc_d, hd_min⟩ := exists_min_nat_le hex2
    have hd_desc : ¬ (phiPrimeIntSeq n a.1)[d]'(by rw [hlen_int]; omega) <
        (phiPrimeIntSeq n a.1)[d + 1]'(by rw [hlen_int]; omega) := by
      rwa [← getElem?_getD_of_lt (by rw [hlen_int]; omega) 0,
        ← getElem?_getD_of_lt (by rw [hlen_int]; omega) 0]
    let v : ℕ := d - 1
    have hv_eq : v + 1 = d := by omega
    have hp0v : p0 < v := by omega
    have hvd : v < d := by omega
    have hdn : d < n := by omega
    have hvp_lt : (phiPrimeIntSeq n a.1)[v + 1]'(by rw [hlen_int]; omega) <
        (phiPrimeIntSeq n a.1)[p0 + 1]'(by rw [hlen_int]; omega) := by
      rw [getElem_congr_idx hv_eq (by rw [hlen_int]; omega) (by rw [hlen_int]; omega),
        getElem_congr_idx hp0_eq (by rw [hlen_int]; omega) (by rw [hlen_int]; omega)]
      exact (hp'_mid d (by omega) (by omega)).trans_lt hqp'_int
    have ha_pv : a.1 ⟨v, by omega⟩ ≤ a.1 ⟨p0, by omega⟩ :=
      phiPrimeIntSeq_coord_ge_of_single_descent a (by omega) (by omega) (d := p')
        (fun t ht1 ht2 htp ↦ by
          by_contra hnot
          apply hd_min t (by omega) (by omega)
          rwa [getElem?_getD_of_lt (by rw [hlen_int]; omega),
            getElem?_getD_of_lt (by rw [hlen_int]; omega)])
        hvp_lt
    have ha_vd : a.1 ⟨d, hdn⟩ ≤ a.1 ⟨v, by omega⟩ := by
      by_contra hnot
      have hlt_a : a.1 ⟨v, by omega⟩ < a.1 ⟨v + 1, by omega⟩ := by
        have hfin : (⟨v + 1, by omega⟩ : Fin n) = ⟨d, hdn⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin]
        exact Nat.lt_of_not_ge hnot
      have hlt := phiPrimeIntSeq_getElem_lt_of_lt a (i := v) (by omega) hlt_a
      rw [getElem_congr_idx hv_eq (by rw [hlen_int]; omega) (by rw [hlen_int]; omega),
        getElem_congr_idx (show v + 2 = d + 1 by omega)
          (by rw [hlen_int]; omega) (by rw [hlen_int]; omega)] at hlt
      exact hd_desc hlt
    exact a.2.not_triple (i := ⟨p0, by omega⟩) (j := ⟨v, by omega⟩) (k := ⟨d, hdn⟩)
      (by change p0 < v; exact hp0v) (by change v < d; exact hvd) ha_vd ha_pv
  · push Not at hex2
    have hqp0_lt : (phiPrimeIntSeq n a.1)[q0 + 1]'(by rw [hlen_int]; omega) <
        (phiPrimeIntSeq n a.1)[p0 + 1]'(by rw [hlen_int]; omega) := by
      rw [getElem_congr_idx hq0_eq (by rw [hlen_int]; omega) (by rw [hlen_int]; omega),
        getElem_congr_idx hp0_eq (by rw [hlen_int]; omega) (by rw [hlen_int]; omega)]
      exact hqp'_int
    have ha_pq : a.1 ⟨q0, by omega⟩ ≤ a.1 ⟨p0, by omega⟩ :=
      phiPrimeIntSeq_coord_ge_of_single_descent a (by omega) (by omega) (d := p')
        (fun t ht1 ht2 htp ↦ by
          have h := hex2 t (by omega) (by omega)
          rwa [getElem?_getD_of_lt (by rw [hlen_int]; omega),
            getElem?_getD_of_lt (by rw [hlen_int]; omega)] at h)
        hqp0_lt
    have hex_qr : ∃ t, q ≤ t ∧ t ≤ r0 ∧
        ¬ (phiPrimeIntSeq n a.1)[t]?.getD 0 <
          (phiPrimeIntSeq n a.1)[t + 1]?.getD 0 := by
      by_contra hnone
      push Not at hnone
      have hle_qr := getElem_le_of_forall_lt (w := phiPrimeIntSeq n a.1)
        (a := q) (b := r) (by omega) (by rw [hlen_int]; exact hrn)
        fun t ht1 ht2 ↦ by
          have h := hnone t ht1 (by omega)
          rwa [getElem?_getD_of_lt (by rw [hlen_int]; omega),
            getElem?_getD_of_lt (by rw [hlen_int]; omega)] at h
      omega
    obtain ⟨d, hd1, hd2, hd_desc_d, hd_min⟩ := exists_min_nat_le hex_qr
    obtain ⟨d_last, hdl1, hdl2, hdl_desc_d, hdl_max⟩ := exists_max_nat_le hex_qr
    have hd_desc : ¬ (phiPrimeIntSeq n a.1)[d]'(by rw [hlen_int]; omega) <
        (phiPrimeIntSeq n a.1)[d + 1]'(by rw [hlen_int]; omega) := by
      rwa [← getElem?_getD_of_lt (by rw [hlen_int]; omega) 0,
        ← getElem?_getD_of_lt (by rw [hlen_int]; omega) 0]
    have hdl_desc : ¬ (phiPrimeIntSeq n a.1)[d_last]'(by rw [hlen_int]; omega) <
        (phiPrimeIntSeq n a.1)[d_last + 1]'(by rw [hlen_int]; omega) := by
      rwa [← getElem?_getD_of_lt (by rw [hlen_int]; omega) 0,
        ← getElem?_getD_of_lt (by rw [hlen_int]; omega) 0]
    have hdl_le : d ≤ d_last := by
      by_contra hnot
      exact hd_min d_last hdl1 (Nat.lt_of_not_ge hnot) hdl_desc_d
    have hmono := phiPrimeIntSeq_valley_mono a (by omega) hdl_le (by omega) hd_desc hdl_desc
    have htail : (phiPrimeIntSeq n a.1)[d_last + 1]'(by rw [hlen_int]; omega) ≤
        (phiPrimeIntSeq n a.1)[r]'(by rw [hlen_int]; exact hrn) :=
      getElem_le_of_forall_lt (w := phiPrimeIntSeq n a.1) (a := d_last + 1) (b := r)
        (by omega) (by rw [hlen_int]; exact hrn) fun t ht1 ht2 ↦ by
          by_contra hnot
          apply hdl_max t (by omega) (by omega)
          rwa [getElem?_getD_of_lt (by rw [hlen_int]; omega),
            getElem?_getD_of_lt (by rw [hlen_int]; omega)]
    have hqd_lt : (phiPrimeIntSeq n a.1)[d + 1]'(by rw [hlen_int]; omega) <
        (phiPrimeIntSeq n a.1)[q0 + 1]'(by rw [hlen_int]; omega) := by
      rw [getElem_congr_idx hq0_eq (by rw [hlen_int]; omega) (by rw [hlen_int]; omega)]
      exact (hmono.trans htail).trans_lt hrq_int
    have ha_qd : a.1 ⟨d, by omega⟩ ≤ a.1 ⟨q0, by omega⟩ :=
      phiPrimeIntSeq_coord_ge_of_single_descent a (by omega) (by omega) (d := d)
        (fun t ht1 ht2 htd ↦ by
          have h := not_not.mp (hd_min t (by omega) (by omega))
          rwa [getElem?_getD_of_lt (by rw [hlen_int]; omega),
            getElem?_getD_of_lt (by rw [hlen_int]; omega)] at h)
        hqd_lt
    exact a.2.not_triple (i := ⟨p0, by omega⟩) (j := ⟨q0, by omega⟩) (k := ⟨d, by omega⟩)
      (by change p0 < q0; exact hp0q0) (by change q0 < d; omega) ha_qd ha_pq

/-- **Theorem 3.4**: inverse map `φ'` from `NCoord n` into `PA_{n+1}(210)`. -/
def phiPrimeCoord (n : ℕ) (a : NCoord n) :
    {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210} :=
  let prim : Combinatorics.PrimitiveAscentSequence (n + 1) :=
    ⟨⟨phiPrimeList n a, length_phiPrimeList n a,
        ((List.isPrimitiveAscentSequence_iff _).mp (isPrimitiveAscentSequence_phiPrimeList a)).1⟩,
      ((List.isPrimitiveAscentSequence_iff _).mp (isPrimitiveAscentSequence_phiPrimeList a)).2⟩
  ⟨prim, (Combinatorics.PrimitiveAscentSequence.avoids210_iff prim).mpr
    (avoids210_phiPrimeList a)⟩

/-- Definitional formula for `phiPrimeCoord`. -/
theorem phiPrimeCoord_def (n : ℕ) (a : NCoord n) :
    phiPrimeCoord n a =
      let prim : Combinatorics.PrimitiveAscentSequence (n + 1) :=
        ⟨⟨phiPrimeList n a, length_phiPrimeList n a,
            ((List.isPrimitiveAscentSequence_iff _).mp
              (isPrimitiveAscentSequence_phiPrimeList a)).1⟩,
          ((List.isPrimitiveAscentSequence_iff _).mp
            (isPrimitiveAscentSequence_phiPrimeList a)).2⟩
      ⟨prim, (Combinatorics.PrimitiveAscentSequence.avoids210_iff prim).mpr
        (avoids210_phiPrimeList a)⟩ := by
  rfl

/-- Underlying list of `phiPrimeCoord n a` is `phiPrimeList n a`. -/
@[simp]
theorem phiPrimeCoord_apply_toList (n : ℕ) (a : NCoord n) :
    (phiPrimeCoord n a).1.toList = phiPrimeList n a := by
  rfl

/-- Initial value `(phiPrimeCoord n a).1 0 = 0`. -/
@[simp]
theorem phiPrimeCoord_apply_zero (n : ℕ) (a : NCoord n) :
    (phiPrimeCoord n a).1 0 = 0 := by
  rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
    Combinatorics.AscentSequence.apply_eq_getElem]
  rw [getElem_congr_list (phiPrimeCoord_apply_toList n a) _
    (by rw [length_phiPrimeList]; exact Nat.succ_pos n)]
  simp only [Fin.val_zero]
  have hz := phiPrimeList_getElem_coe_int a (k := 0) (Nat.succ_pos n)
  rw [phiPrimeIntSeq_getElem_zero] at hz
  omega

/-- Second value `(phiPrimeCoord n a).1 ⟨1, _⟩ = 1` when `1 ≤ n`. -/
theorem phiPrimeCoord_apply_one {n : ℕ} (hn : 1 ≤ n) (a : NCoord n) :
    (phiPrimeCoord n a).1 ⟨1, by omega⟩ = 1 := by
  rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
    Combinatorics.AscentSequence.apply_eq_getElem]
  rw [getElem_congr_list (phiPrimeCoord_apply_toList n a) _ (by rw [length_phiPrimeList]; omega)]
  dsimp only
  have hz := phiPrimeList_getElem_coe_int a (k := 1) (by omega)
  rw [phiPrimeIntSeq_getElem_one hn a.1] at hz
  omega

/-- Integer cast of `(phiPrimeCoord n a).1 k` agrees with `(phiPrimeIntSeq n a.1)[k]`. -/
theorem phiPrimeCoord_apply_coe_int (n : ℕ) (a : NCoord n) (k : Fin (n + 1)) :
    ((phiPrimeCoord n a).1 k : ℤ) =
      (phiPrimeIntSeq n a.1)[k.1]'(by rw [length_phiPrimeIntSeq]; exact k.2) := by
  rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
    Combinatorics.AscentSequence.apply_eq_getElem]
  rw [getElem_congr_list (phiPrimeCoord_apply_toList n a) _
    (by rw [length_phiPrimeList]; exact k.2)]
  exact phiPrimeList_getElem_coe_int a k.2

/-- Inverse map `φ' : NSet n → PA_{n+1}(210)` composed with `nSetEquivNCoord n`. -/
noncomputable def phiPrime (n : ℕ) (F : NSet n) :
    {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210} :=
  phiPrimeCoord n (nSetEquivNCoord n F)

/-- Definitional formula for `phiPrime`. -/
theorem phiPrime_def (n : ℕ) (F : NSet n) :
    phiPrime n F = phiPrimeCoord n (nSetEquivNCoord n F) := by
  rfl

/-- `phiPrime n F` factors through `nSetEquivNCoord n`. -/
@[simp]
theorem phiPrime_eq_phiPrimeCoord (n : ℕ) (F : NSet n) :
    phiPrime n F = phiPrimeCoord n (nSetEquivNCoord n F) := by
  rfl

end BackwardMap

section InverseAndEquiv

private lemma ascentCount_take_eq_of_prefix_eq {α : Type*} [LT α] [DecidableLT α]
    {u v : List α} {m : ℕ} (hu : m ≤ u.length) (hv : m ≤ v.length)
    (heq : ∀ k, (hk : k < m) → u[k] = v[k]) :
    (u.take m).ascentCount = (v.take m).ascentCount := by
  have htake : u.take m = v.take m := by
    refine List.ext_getElem (by rw [List.length_take_of_le hu, List.length_take_of_le hv]) ?_
    intro k hk1 _
    rw [List.length_take_of_le hu] at hk1
    simp only [List.getElem_take]
    exact heq k hk1
  rw [htake]

/-- **Theorem 3.5 (`\label{main}`, left inverse)**: `φ'(φ(x)) = x` for all
`x ∈ PA_{n+1}(210)`. -/
theorem phiPrimeCoord_phiCoord (n : ℕ)
    (x : {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210}) :
    phiPrimeCoord n (phiCoord n x) = x := by
  apply Subtype.ext
  apply Combinatorics.PrimitiveAscentSequence.ext
  intro k
  have hlen_x : x.1.toList.length = n + 1 := x.1.length_toList
  have hcoord : ∀ (m : ℕ) (hm : m < n + 1),
      (phiPrimeCoord n (phiCoord n x)).1 ⟨m, hm⟩ = x.1 ⟨m, hm⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      rcases m with _ | _ | i
      · rw [show (⟨0, hm⟩ : Fin (n + 1)) = 0 by rfl, phiPrimeCoord_apply_zero]
        rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
          Combinatorics.AscentSequence.apply_eq_getElem]
        exact (x.1.isAscentSequence.getElem_zero (by rw [hlen_x]; omega)).symm
      · rw [phiPrimeCoord_apply_one (by omega) (phiCoord n x)]
        rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
          Combinatorics.AscentSequence.apply_eq_getElem]
        exact (x.1.isPrimitiveAscentSequence.getElem_one (by rw [hlen_x]; omega)).symm
      · have hi : i + 1 < n := by omega
        have hfin_goal : (⟨i + 1 + 1, hm⟩ : Fin (n + 1)) = ⟨i + 2, hm⟩ := Fin.ext rfl
        rw [hfin_goal]
        have hasc_eq :
            ((phiPrimeCoord n (phiCoord n x)).1.toList.take (i + 2)).ascentCount =
              (x.1.toList.take (i + 2)).ascentCount := by
          refine ascentCount_take_eq_of_prefix_eq
            (by rw [(phiPrimeCoord n (phiCoord n x)).1.length_toList]; omega)
            (by rw [hlen_x]; omega) fun t ht ↦ ?_
          have ht_lt : t < n + 1 := by omega
          simpa [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
            Combinatorics.AscentSequence.apply_eq_getElem] using ih t ht ht_lt
        have hstep_int := phiPrimeCoord_apply_coe_int n (phiCoord n x) ⟨i + 2, hm⟩
        dsimp only at hstep_int
        have hrec := phiPrimeIntSeq_getElem_add_two (phiCoord n x).1 hi
        rw [← ascentCount_take_phiPrimeList n (phiCoord n x) (i + 2),
          ← phiPrimeCoord_apply_toList n (phiCoord n x)] at hrec
        simp only [phiCoord_apply_val] at hrec
        have ha_next := phiCoordFun_coe_int n x.1 ⟨i + 1, hi⟩
        dsimp only at ha_next
        have hx_val1 : x.1 (Fin.succ ⟨i, Nat.lt_of_succ_lt hi⟩) =
            x.1.toList[i + 1]'(by rw [hlen_x]; omega) := by
          rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
            Combinatorics.AscentSequence.apply_eq_getElem]
          rfl
        have hx_val2 : x.1 (Fin.succ ⟨i + 1, hi⟩) =
            x.1.toList[i + 2]'(by rw [hlen_x]; omega) := by
          rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
            Combinatorics.AscentSequence.apply_eq_getElem]
          rfl
        have hx_goal : x.1 ⟨i + 2, hm⟩ = x.1.toList[i + 2]'(by rw [hlen_x]; omega) := by
          rw [← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
            Combinatorics.AscentSequence.apply_eq_getElem]
        have hx_ne : x.1.toList[i + 1] ≠ x.1.toList[i + 2] :=
          List.isChain_iff_getElem.mp x.1.isPrimitive (i + 1) (by rw [hlen_x]; omega)
        have hstep_x := List.ascentCount_take_add_two (w := x.1.toList) (i := i + 1)
          (by rw [hlen_x]; omega)
        simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 from rfl,
          show (1 : ℕ) + 2 = 3 from rfl] at ha_next hstep_x
        rw [hx_val2] at ha_next
        by_cases hlt :
            phiCoordFun n x.1 ⟨i, Nat.lt_of_succ_lt hi⟩ < phiCoordFun n x.1 ⟨i + 1, hi⟩
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hlt).elim] at hrec
          have ha_prev := phiCoordFun_coe_int n x.1 ⟨i, Nat.lt_of_succ_lt hi⟩
          dsimp only at ha_prev
          rw [hx_val1] at ha_prev
          have hx_asc : x.1.toList[i + 1] < x.1.toList[i + 2] := by
            by_contra hnot
            have hgt : x.1.toList[i + 2] < x.1.toList[i + 1] :=
              Nat.lt_of_le_of_ne (Nat.not_lt.mp hnot) hx_ne.symm
            rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, Nat.add_zero] at hstep_x
            omega
          rw [ite_eq_left_iff.mpr fun h ↦ (h hx_asc).elim] at hstep_x
          omega
        · rw [ite_eq_right_iff.mpr fun h ↦ (hlt h).elim] at hrec
          have hx_desc : x.1 (Fin.succ ⟨i + 1, hi⟩) <
              x.1 (Fin.succ ⟨i, Nat.lt_of_succ_lt hi⟩) :=
            phiCoordFun_succ_lt_of_le x.1 (i := ⟨i, Nat.lt_of_succ_lt hi⟩) (j := ⟨i + 1, hi⟩)
              (by change i < i + 1; omega) (Nat.le_of_not_gt hlt)
          rw [hx_val1, hx_val2] at hx_desc
          have hnot_asc : ¬ x.1.toList[i + 1] < x.1.toList[i + 2] := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ (hnot_asc h).elim, Nat.add_zero] at hstep_x
          omega
  exact hcoord k.1 k.2

/-- **Theorem 3.5 (`\label{main}`, right inverse)**: `φ(φ'(a)) = a` for all `a ∈ NCoord n`. -/
theorem phiCoord_phiPrimeCoord (n : ℕ) (a : NCoord n) :
    phiCoord n (phiPrimeCoord n a) = a := by
  apply Subtype.ext
  funext i
  have hint := phiCoordFun_coe_int n (phiPrimeCoord n a).1 i
  have hlem2 := phiPrimeIntSeq_eq_ascentCount_add_sub a i.2
  simp only [Fin.eta] at hlem2
  have hval := phiPrimeCoord_apply_coe_int n a i.succ
  simp only [Fin.val_succ] at hval
  have hasc :
      ((phiPrimeCoord n a).1.toList.take (i.1 + 2)).ascentCount =
        ((phiPrimeIntSeq n a.1).take (i.1 + 2)).ascentCount := by
    rw [phiPrimeCoord_apply_toList, ascentCount_take_phiPrimeList]
  change (phiCoordFun n (phiPrimeCoord n a).1 i : ℕ) = a.1 i
  omega

/-- **Theorem 3.5 (`\label{main}`, left inverse on `NSet`)**: `φ'(φ(x)) = x`. -/
theorem phiPrime_phi (n : ℕ)
    (x : {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210}) :
    phiPrime n (phi n x) = x := by
  rw [phiPrime_eq_phiPrimeCoord, phi_eq_nSetEquivNCoord_symm, Equiv.apply_symm_apply]
  exact phiPrimeCoord_phiCoord n x

/-- **Theorem 3.5 (`\label{main}`, right inverse on `NSet`)**: `φ(φ'(F)) = F`. -/
theorem phi_phiPrime (n : ℕ) (F : NSet n) :
    phi n (phiPrime n F) = F := by
  rw [phi_eq_nSetEquivNCoord_symm, phiPrime_eq_phiPrimeCoord, phiCoord_phiPrimeCoord,
    Equiv.symm_apply_apply]

/-- Explicit coordinate-level bijection `{x : PrimitiveAscentSequence (n + 1) // x.Avoids210}
≃ NCoord n`, valid for all `n : ℕ` (including `n = 0`, where both sides are singletons). -/
def phiCoordEquiv (n : ℕ) :
    {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210} ≃ NCoord n where
  toFun := phiCoord n
  invFun := phiPrimeCoord n
  left_inv := phiPrimeCoord_phiCoord n
  right_inv := phiCoord_phiPrimeCoord n

/-- Forward evaluation of `phiCoordEquiv n`. -/
@[simp]
theorem phiCoordEquiv_apply (n : ℕ)
    (x : {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210}) :
    phiCoordEquiv n x = phiCoord n x := by
  rfl

/-- Inverse evaluation of `phiCoordEquiv n`. -/
@[simp]
theorem phiCoordEquiv_symm_apply (n : ℕ) (a : NCoord n) :
    (phiCoordEquiv n).symm a = phiPrimeCoord n a := by
  rfl

/-- **Theorem 3.5**: explicit bijection between `210`-avoiding primitive ascent
sequences of length `n + 1` and triangular Ferrers fillings `NSet n` for all `n : ℕ` (including
`n = 0`, where both sides are singletons). -/
noncomputable def phiEquiv (n : ℕ) :
    {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210} ≃ NSet n :=
  (phiCoordEquiv n).trans (nSetEquivNCoord n).symm

/-- Forward evaluation of `phiEquiv n`. -/
@[simp]
theorem phiEquiv_apply (n : ℕ)
    (x : {x : Combinatorics.PrimitiveAscentSequence (n + 1) // x.Avoids210}) :
    phiEquiv n x = phi n x := by
  rfl

/-- Inverse evaluation of `phiEquiv n`. -/
@[simp]
theorem phiEquiv_symm_apply (n : ℕ) (F : NSet n) :
    (phiEquiv n).symm F = phiPrime n F := by
  rfl

/-- At `n = 0`, `(phiPrimeCoord 0 a).1` is the unique length-`1` primitive ascent sequence
`[0]`. -/
theorem phiPrimeCoord_zero_toList (a : NCoord 0) :
    (phiPrimeCoord 0 a).1.toList = [0] := by
  rfl

/-- At `n = 0`, `phiCoord 0 x` is the unique empty-domain tuple. -/
theorem phiCoord_zero_ext (x y : {x : Combinatorics.PrimitiveAscentSequence 1 // x.Avoids210}) :
    phiCoord 0 x = phiCoord 0 y := by
  apply Subtype.ext
  funext i
  exact i.elim0

/-- Witness refuting the intermediate claim in the proof of Theorem 3.4 of `arXiv:1208.1915`
(`main.tex`, lines 545–552): for `x = [0, 1, 2, 0, 2, 1] ∈ PA_6(210)` and `F = φ(x) ∈ NCoord 5`,
`x_3 = 2 > 1 = x_6` holds (`i = 1 < 4 = j` in `0`-indexed `NCoord 5`), while
`a_2 = 2 < 3 = a_5`. -/
theorem phiPrime_getElem_gt_not_imp_coord_ge :
    ∃ (F : NCoord 5),
      (phiPrimeCoord 5 F).1 ⟨5, by decide⟩ < (phiPrimeCoord 5 F).1 ⟨2, by decide⟩ ∧
        F.1 ⟨1, by decide⟩ < F.1 ⟨4, by decide⟩ := by
  let l : List ℕ := [0, 1, 2, 0, 2, 1]
  have hl_asc : l.IsAscentSequence := by
    refine (List.isAscentSequence_iff l).mpr ⟨fun _ ↦ rfl, fun i hi h0 ↦ ?_⟩
    simp only [l, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl
    · simp [l, List.ascentCount_singleton]
    · simp [l, List.ascentCount_cons_cons, List.ascentCount_singleton]
    · simp [l, List.ascentCount_cons_cons, List.ascentCount_singleton]
    · simp [l, List.ascentCount_cons_cons, List.ascentCount_singleton]
    · simp [l, List.ascentCount_cons_cons, List.ascentCount_singleton]
  have hl_prim : l.IsChain (· ≠ ·) := by decide
  have hdec : ∀ (i j k : Fin 6), i < j → j < k →
      ([0, 1, 2, 0, 2, 1] : List ℕ)[k.1] < ([0, 1, 2, 0, 2, 1] : List ℕ)[j.1] →
        ¬ ([0, 1, 2, 0, 2, 1] : List ℕ)[j.1] < ([0, 1, 2, 0, 2, 1] : List ℕ)[i.1] := by
    decide
  have hl_av : l.Avoids210 :=
    (List.avoids210_iff_forall l).mpr fun i j k hi hj hk hij hjk hkj ↦
      hdec ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩ hij hjk hkj
  let xp : Combinatorics.PrimitiveAscentSequence 6 := ⟨⟨l, rfl, hl_asc⟩, hl_prim⟩
  let x : {x : Combinatorics.PrimitiveAscentSequence 6 // x.Avoids210} :=
    ⟨xp, (Combinatorics.PrimitiveAscentSequence.avoids210_iff xp).mpr hl_av⟩
  refine ⟨phiCoord 5 x, ?_, ?_⟩
  · rw [phiPrimeCoord_phiCoord 5 x,
      ← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
      Combinatorics.AscentSequence.apply_eq_getElem,
      Combinatorics.AscentSequence.apply_eq_getElem]
    change ([0, 1, 2, 0, 2, 1] : List ℕ)[5] < ([0, 1, 2, 0, 2, 1] : List ℕ)[2]
    decide
  · simp only [phiCoord_apply_val, phiCoordFun_def,
      ← Combinatorics.PrimitiveAscentSequence.coe_toAscentSequence,
      Combinatorics.AscentSequence.apply_eq_getElem]
    change 1 + 1 + ([0, 1, 2, 0, 2, 1] : List ℕ)[2] -
        (([0, 1, 2, 0, 2, 1] : List ℕ).take 3).ascentCount <
      4 + 1 + ([0, 1, 2, 0, 2, 1] : List ℕ)[5] -
        (([0, 1, 2, 0, 2, 1] : List ℕ).take 6).ascentCount
    simp [List.ascentCount_cons_cons, List.ascentCount_singleton]

end InverseAndEquiv

end Papers.arxiv_1208_1915

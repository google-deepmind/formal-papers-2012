module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert M. Yamaleev, "Difference between
   three quantities", arXiv:1209.5012 (v1), https://arxiv.org/abs/1209.5012. Original paper
   copyright (c) 2012 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1209_5012.Ternary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# General `n`-ary Differences via Vandermonde Determinants

This module formalizes the general `n`-ary difference construction (`n ≥ 2`), determinant
decomposition, specializations, and straight-line distance invariance from Section 2 and the
Concluding Remarks of Robert M. Yamaleev, *Difference between three quantities*,
`arXiv:1209.5012v1`.

## Main declarations

- `Papers.arxiv_1209_5012.paperVandermonde`: The `n × n` Vandermonde matrix `V_{ik} = x_k ^ i`
  oriented with power index `i` on rows and variable index `k` on columns.
- `Papers.arxiv_1209_5012.nAryDiff`: The `n`-ary difference `[x₁, ..., x_n]` defined as the
  determinant of `paperVandermonde v`, together with its product formula
  `∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i)`.
- `Papers.arxiv_1209_5012.paperAuxVandermonde`, `det_paperAuxVandermonde_row_split`,
  `det_paperAuxVandermonde_reduced`, `det_paperAuxVandermonde_row_expansion`, and
  `det_paperAuxVandermonde_col_expansion`: The `n × n` auxiliary matrix `AV(x)` with entries
  `x_k ^ i + x ^ i`, its row-wise reduction to `2 * nAryDiff v` (`2 ≤ n`), and its column-wise
  expansion `(∑ k : Fin n, nAryDiff (Function.update v k x)) + nAryDiff v`.
- `Papers.arxiv_1209_5012.nAryDiff_decomposition`: The general `n`-ary difference decomposition
  `nAryDiff v = ∑ k : Fin n, nAryDiff (Function.update v k x)` for `2 ≤ n`.
- `Papers.arxiv_1209_5012.nAryDiff_two_eq`, `nAryDiff_three_eq_ternaryDiff`, and
  `nAryDiff_decomposition_three`: Consistency bridges with `binaryDiff` and `ternaryDiff`.
- `Papers.arxiv_1209_5012.nAryDiff_add_const` and `nAryDiff_dist_invariant`: Translation
  invariance of `nAryDiff` and independence of straight-line distances
  `[dist o a₁, ..., dist o a_n]` from an origin `o` satisfying `∀ k, o ≤ a k`.

## Source correspondence

- Section 2 (`main.tex`, lines 281–398): equations `(2.1)`–`(2.11)`.
- Concluding remarks (`main.tex`, lines 435–436): `nAryDiff_add_const` and
  `nAryDiff_dist_invariant`.
-/

public section

namespace Papers.arxiv_1209_5012

open Matrix

section NAryVandermonde

variable {R : Type*} [CommRing R]

/-- The `n × n` Vandermonde matrix `V_{ik} := x_k ^ i` with row index `i` (power) and column
index `k` (variable). -/
def paperVandermonde {n : ℕ} (v : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ v j ^ (i : ℕ)

@[simp]
theorem paperVandermonde_apply {n : ℕ} (v : Fin n → R) (i j : Fin n) :
    paperVandermonde v i j = v j ^ (i : ℕ) := by
  delta paperVandermonde
  rfl

/-- Transposing `paperVandermonde v` yields Mathlib's canonical `Matrix.vandermonde v`. -/
theorem paperVandermonde_transpose_eq_vandermonde {n : ℕ} (v : Fin n → R) :
    (paperVandermonde v)ᵀ = Matrix.vandermonde v := by
  ext i j
  simp

/-- The `n`-ary difference `[x₁, ..., x_n]` defined as the determinant of `paperVandermonde v`. -/
def nAryDiff {n : ℕ} (v : Fin n → R) : R :=
  (paperVandermonde v).det

theorem nAryDiff_def {n : ℕ} (v : Fin n → R) :
    nAryDiff v = (paperVandermonde v).det := by
  delta nAryDiff
  rfl

/-- Bridge expressing `nAryDiff v` as the determinant of Mathlib's canonical
`Matrix.vandermonde v`. -/
theorem nAryDiff_eq_det_vandermonde {n : ℕ} (v : Fin n → R) :
    nAryDiff v = (Matrix.vandermonde v).det := by
  rw [nAryDiff_def, ← det_transpose, paperVandermonde_transpose_eq_vandermonde]

/-- Product formula for the `n`-ary difference:
`[x₁, ..., x_n] = ∏ i < j, (x_j - x_i)`. -/
@[simp]
theorem nAryDiff_eq_prod {n : ℕ} (v : Fin n → R) :
    nAryDiff v = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  rw [nAryDiff_eq_det_vandermonde, Matrix.det_vandermonde]

/-- The `n × n` auxiliary matrix `AV(x)` with `(i, j)` entry `v j ^ i + x ^ i`. -/
def paperAuxVandermonde {n : ℕ} (v : Fin n → R) (x : R) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ v j ^ (i : ℕ) + x ^ (i : ℕ)

@[simp]
theorem paperAuxVandermonde_apply {n : ℕ} (v : Fin n → R) (x : R) (i j : Fin n) :
    paperAuxVandermonde v x i j = v j ^ (i : ℕ) + x ^ (i : ℕ) := by
  delta paperAuxVandermonde
  rfl

private lemma det_zero_of_row_two_and_row_const {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    {i₀ l : Fin n} (h0 : M i₀ = fun _ ↦ (2 : R)) (hl : l ≠ i₀) (c : R) (hrow : M l = fun _ ↦ c) :
    M.det = 0 := by
  let B := (M.updateRow i₀ (fun _ ↦ (1 : R))).updateRow l (fun _ ↦ (1 : R))
  have hM : M = (B.updateRow l (c • fun _ ↦ (1 : R))).updateRow i₀ ((2 : R) • fun _ ↦ (1 : R)) := by
    ext r col
    by_cases hr0 : r = i₀
    · subst hr0
      simp [h0]
    · by_cases hrl : r = l
      · subst hrl
        rw [Matrix.updateRow_ne hr0, Matrix.updateRow_self]
        simp [hrow]
      · rw [Matrix.updateRow_ne hr0, Matrix.updateRow_ne hrl]
        simp [B, hr0, hrl]
  have hB_row0 : B i₀ = fun _ ↦ (1 : R) := by
    ext col
    dsimp [B]
    rw [Matrix.updateRow_ne (Ne.symm hl), Matrix.updateRow_self]
  calc
    M.det =
        ((B.updateRow l (c • fun _ ↦ (1 : R))).updateRow i₀ ((2 : R) • fun _ ↦ (1 : R))).det := by
      rw [← hM]
    _ = 2 * (B.updateRow l (c • fun _ ↦ (1 : R))).det := by
      rw [Matrix.det_updateRow_smul]
      congr 1
      have hB0 : B.updateRow l (c • fun _ ↦ (1 : R)) =
          (B.updateRow l (c • fun _ ↦ (1 : R))).updateRow i₀ (fun _ ↦ (1 : R)) := by
        ext r col
        by_cases hr0 : r = i₀
        · subst hr0
          rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm hl), hB_row0]
        · rw [Matrix.updateRow_ne hr0]
      rw [← hB0]
    _ = 2 * (c * B.det) := by
      congr 1
      have hBl : B = B.updateRow l (fun _ ↦ (1 : R)) := by
        ext r col
        by_cases hrl : r = l
        · subst hrl
          simp [B]
        · rw [Matrix.updateRow_ne hrl]
      calc
        (B.updateRow l (c • fun _ ↦ (1 : R))).det
          = c * (B.updateRow l (fun _ ↦ (1 : R))).det := Matrix.det_updateRow_smul _ _ _ _
        _ = c * B.det := by rw [← hBl]
    _ = 2 * (c * 0) := by
      rw [Matrix.det_zero_of_row_eq hl]
      rw [hB_row0]
      ext col
      simp [B]
    _ = 0 := by ring

/-- Single-row decomposition of any matrix `M` whose row `i₀` is `(2, ..., 2)` and whose `l`-th
row (`l ≠ i₀`) is `(v j ^ l + x ^ l)`: splitting row `l` gives `det(M₁) + det(M₂)` where the
constant-row determinant `det(M₂)` vanishes. -/
theorem det_paperAuxVandermonde_row_split {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    {i₀ l : Fin n} (h0 : M i₀ = fun _ ↦ (2 : R)) (hl : l ≠ i₀) (v : Fin n → R) (x : R)
    (hrow : M l = fun j ↦ v j ^ (l : ℕ) + x ^ (l : ℕ)) :
    M.det =
      (M.updateRow l (fun j ↦ v j ^ (l : ℕ))).det +
        (M.updateRow l (fun _ ↦ x ^ (l : ℕ))).det ∧
    (M.updateRow l (fun _ ↦ x ^ (l : ℕ))).det = 0 := by
  have hsum : M = M.updateRow l ((fun j ↦ v j ^ (l : ℕ)) + (fun _ ↦ x ^ (l : ℕ))) := by
    ext r j
    by_cases hr : r = l
    · subst hr
      simp [hrow]
    · rw [Matrix.updateRow_ne hr]
  have hsplit : M.det =
      (M.updateRow l (fun j ↦ v j ^ (l : ℕ))).det +
        (M.updateRow l (fun _ ↦ x ^ (l : ℕ))).det := by
    calc
      M.det = (M.updateRow l ((fun j ↦ v j ^ (l : ℕ)) + (fun _ ↦ x ^ (l : ℕ)))).det := by
        rw [← hsum]
      _ = (M.updateRow l (fun j ↦ v j ^ (l : ℕ))).det +
            (M.updateRow l (fun _ ↦ x ^ (l : ℕ))).det := by
        rw [Matrix.det_updateRow_add]
  refine ⟨hsplit, ?_⟩
  refine det_zero_of_row_two_and_row_const _ ?_ hl (x ^ (l : ℕ)) ?_
  · ext j
    rw [Matrix.updateRow_ne (Ne.symm hl)]
    simp [h0]
  · simp

private def stageAuxMatrix {n : ℕ} (v : Fin n → R) (x : R) (m : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ if (i : ℕ) ≤ m then v j ^ (i : ℕ) else v j ^ (i : ℕ) + x ^ (i : ℕ)

private lemma stageAuxMatrix_zero_eq {n : ℕ} (v : Fin n → R) (x : R)
    {i₀ : Fin n} (hi₀ : (i₀ : ℕ) = 0) :
    (stageAuxMatrix v x 0).updateRow i₀ (fun _ ↦ (2 : R)) = paperAuxVandermonde v x := by
  ext i j
  by_cases hi : i = i₀
  · subst hi
    simp [paperAuxVandermonde, hi₀, one_add_one_eq_two]
  · have hi0 : ¬((i : ℕ) ≤ 0) := by
      intro hle
      exact hi (Fin.ext ((Nat.eq_zero_of_le_zero hle).trans hi₀.symm))
    rw [Matrix.updateRow_ne hi]
    simp [stageAuxMatrix, paperAuxVandermonde, hi0]

private lemma det_stageAuxMatrix_succ {n : ℕ} (v : Fin n → R) (x : R)
    {i₀ : Fin n} (hi₀ : (i₀ : ℕ) = 0) {m : ℕ} (hm : m + 1 < n) :
    ((stageAuxMatrix v x (m + 1)).updateRow i₀ (fun _ ↦ (2 : R))).det =
      ((stageAuxMatrix v x m).updateRow i₀ (fun _ ↦ (2 : R))).det := by
  let l : Fin n := ⟨m + 1, hm⟩
  have hl0 : l ≠ i₀ := by
    intro h
    have : (l : ℕ) = (i₀ : ℕ) := congrArg Fin.val h
    simp [l, hi₀] at this
  let M := (stageAuxMatrix v x m).updateRow i₀ (fun _ ↦ (2 : R))
  have h0 : M i₀ = fun _ ↦ (2 : R) := by
    ext j
    simp [M]
  have hrow : M l = fun j ↦ v j ^ (l : ℕ) + x ^ (l : ℕ) := by
    ext j
    dsimp [M]
    rw [Matrix.updateRow_ne hl0]
    have hnotle : ¬((l : ℕ) ≤ m) := by
      simp [l]
    simp [stageAuxMatrix, hnotle]
  have hupd : M.updateRow l (fun j ↦ v j ^ (l : ℕ)) =
      (stageAuxMatrix v x (m + 1)).updateRow i₀ (fun _ ↦ (2 : R)) := by
    ext i j
    dsimp [M]
    by_cases hi : i = i₀
    · subst hi
      rw [Matrix.updateRow_ne (Ne.symm hl0), Matrix.updateRow_self, Matrix.updateRow_self]
    · by_cases hil : i = l
      · subst hil
        rw [Matrix.updateRow_self, Matrix.updateRow_ne hl0]
        simp [stageAuxMatrix, l]
      · rw [Matrix.updateRow_ne hil, Matrix.updateRow_ne hi, Matrix.updateRow_ne hi]
        have hne : (i : ℕ) ≠ m + 1 := fun h ↦ hil (Fin.ext h)
        have hiff : (i : ℕ) ≤ m + 1 ↔ (i : ℕ) ≤ m := ⟨fun h ↦ Nat.lt_succ_iff.mp
          (Nat.lt_of_le_of_ne h hne), fun h ↦ Nat.le_succ_of_le h⟩
        simp [stageAuxMatrix, hiff]
  obtain ⟨hsplit, hzero⟩ := det_paperAuxVandermonde_row_split M h0 hl0 v x hrow
  rw [← hupd, hsplit, hzero, add_zero]

/-- Reduced row-expanded determinant formula for `paperAuxVandermonde`: for `2 ≤ n` and
`i₀ = ⟨0, _⟩`, `(paperAuxVandermonde v x).det` equals the determinant of `paperVandermonde v`
with row `i₀` replaced by `(2, ..., 2)`. -/
theorem det_paperAuxVandermonde_reduced {n : ℕ} (hn : 2 ≤ n) (v : Fin n → R) (x : R) :
    (paperAuxVandermonde v x).det =
      ((paperVandermonde v).updateRow ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hn⟩
        ((2 : R) • fun _ ↦ (1 : R))).det := by
  have hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  let i0 : Fin n := ⟨0, hnpos⟩
  have hi0 : (i0 : ℕ) = 0 := rfl
  have hind : ∀ m : ℕ, m < n →
      ((stageAuxMatrix v x m).updateRow i0 (fun _ ↦ (2 : R))).det =
        (paperAuxVandermonde v x).det := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [stageAuxMatrix_zero_eq v x hi0]
    | succ m ih =>
      intro hm
      rw [det_stageAuxMatrix_succ v x hi0 hm, ih (Nat.lt_of_succ_lt hm)]
  have hfinal : (stageAuxMatrix v x (n - 1)).updateRow i0 (fun _ ↦ (2 : R)) =
      (paperVandermonde v).updateRow i0 ((2 : R) • fun _ ↦ (1 : R)) := by
    ext i j
    by_cases hi : i = i0
    · subst hi
      simp
    · rw [Matrix.updateRow_ne hi, Matrix.updateRow_ne hi]
      have hle : (i : ℕ) ≤ n - 1 := Nat.le_pred_of_lt i.isLt
      simp [stageAuxMatrix, paperVandermonde, hle]
  have hsub : n - 1 < n := Nat.sub_lt hnpos (by decide : 0 < 1)
  rw [← hfinal, hind (n - 1) hsub]

/-- Row-expansion identity for `paperAuxVandermonde`: for `2 ≤ n`,
`(paperAuxVandermonde v x).det = 2 * nAryDiff v`. -/
theorem det_paperAuxVandermonde_row_expansion {n : ℕ} (hn : 2 ≤ n) (v : Fin n → R) (x : R) :
    (paperAuxVandermonde v x).det = 2 * nAryDiff v := by
  have hnpos : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  let i0 : Fin n := ⟨0, hnpos⟩
  have hV0 : (paperVandermonde v).updateRow i0 (fun _ ↦ (1 : R)) = paperVandermonde v := by
    ext i j
    by_cases hi : i = i0
    · subst hi
      simp [i0]
    · rw [Matrix.updateRow_ne hi]
  rw [det_paperAuxVandermonde_reduced hn v x, Matrix.det_updateRow_smul, hV0, nAryDiff_def]

private def colVecN {n : ℕ} (y : R) : Fin n → R := fun i ↦ y ^ (i : ℕ)

private def mixTransposeMatrix {n : ℕ} (v : Fin n → R) (x : R) (s : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  fun j i ↦ if j ∈ s then colVecN (v j) i + colVecN x i else colVecN (v j) i

private def singleXTransposeMatrix {n : ℕ} (v : Fin n → R) (x : R) (s : Finset (Fin n))
    (a : Fin n) : Matrix (Fin n) (Fin n) R :=
  (mixTransposeMatrix v x s).updateRow a (colVecN x)

private lemma det_singleXTransposeMatrix_eq_empty {n : ℕ} (v : Fin n → R) (x : R)
    (s : Finset (Fin n)) {a : Fin n} (ha : a ∉ s) :
    (singleXTransposeMatrix v x s a).det = (singleXTransposeMatrix v x ∅ a).det := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert b s hb ih =>
    have hab : b ≠ a := fun h ↦ ha (h ▸ Finset.mem_insert_self b s)
    have has : a ∉ s := fun h ↦ ha (Finset.mem_insert_of_mem h)
    have hrowb : singleXTransposeMatrix v x (insert b s) a b = colVecN (v b) + colVecN x := by
      ext i
      dsimp [singleXTransposeMatrix]
      rw [Matrix.updateRow_ne hab]
      simp [mixTransposeMatrix]
    have hsplit : singleXTransposeMatrix v x (insert b s) a =
        (singleXTransposeMatrix v x (insert b s) a).updateRow b (colVecN (v b) + colVecN x) := by
      rw [← hrowb, updateRow_eq_self]
    have hleft : (singleXTransposeMatrix v x (insert b s) a).updateRow b (colVecN (v b)) =
        singleXTransposeMatrix v x s a := by
      ext j i
      by_cases hjb : j = b
      · subst hjb
        rw [Matrix.updateRow_self]
        dsimp [singleXTransposeMatrix]
        rw [Matrix.updateRow_ne hab]
        simp [mixTransposeMatrix, hb]
      · rw [Matrix.updateRow_ne hjb]
        by_cases hja : j = a
        · subst hja
          simp [singleXTransposeMatrix]
        · dsimp [singleXTransposeMatrix]
          rw [Matrix.updateRow_ne hja, Matrix.updateRow_ne hja]
          simp [mixTransposeMatrix, hjb]
    have hzero : ((singleXTransposeMatrix v x (insert b s) a).updateRow b (colVecN x)).det = 0 := by
      refine Matrix.det_zero_of_row_eq hab ?_
      rw [Matrix.updateRow_self, Matrix.updateRow_ne (Ne.symm hab)]
      simp [singleXTransposeMatrix]
    calc
      (singleXTransposeMatrix v x (insert b s) a).det
        = ((singleXTransposeMatrix v x (insert b s) a).updateRow b
            (colVecN (v b) + colVecN x)).det := by rw [← hsplit]
      _ = ((singleXTransposeMatrix v x (insert b s) a).updateRow b (colVecN (v b))).det +
            ((singleXTransposeMatrix v x (insert b s) a).updateRow b (colVecN x)).det := by
          rw [Matrix.det_updateRow_add]
      _ = (singleXTransposeMatrix v x s a).det + 0 := by rw [hleft, hzero]
      _ = (singleXTransposeMatrix v x ∅ a).det := by rw [add_zero, ih has]

private lemma det_singleXTransposeMatrix_empty_eq_nAryDiff {n : ℕ} (v : Fin n → R) (x : R)
    (a : Fin n) :
    (singleXTransposeMatrix v x ∅ a).det = nAryDiff (Function.update v a x) := by
  rw [nAryDiff_eq_det_vandermonde]
  congr 1
  ext j i
  by_cases hja : j = a
  · subst hja
    simp [singleXTransposeMatrix, colVecN]
  · simp [singleXTransposeMatrix, mixTransposeMatrix, colVecN, hja]

private lemma det_mixTransposeMatrix {n : ℕ} (v : Fin n → R) (x : R) (s : Finset (Fin n)) :
    (mixTransposeMatrix v x s).det =
      (∑ k ∈ s, nAryDiff (Function.update v k x)) + nAryDiff v := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, zero_add, nAryDiff_eq_det_vandermonde]
    apply congrArg Matrix.det
    ext j i
    simp [mixTransposeMatrix, colVecN]
  | @insert a s ha ih =>
    have hrowa : mixTransposeMatrix v x (insert a s) a = colVecN (v a) + colVecN x := by
      ext i
      simp [mixTransposeMatrix]
    have hsplit : mixTransposeMatrix v x (insert a s) =
        (mixTransposeMatrix v x (insert a s)).updateRow a (colVecN (v a) + colVecN x) := by
      rw [← hrowa, updateRow_eq_self]
    have hleft : (mixTransposeMatrix v x (insert a s)).updateRow a (colVecN (v a)) =
        mixTransposeMatrix v x s := by
      ext j i
      by_cases hja : j = a
      · subst hja
        rw [Matrix.updateRow_self]
        simp [mixTransposeMatrix, ha]
      · rw [Matrix.updateRow_ne hja]
        simp [mixTransposeMatrix, hja]
    have hright : (mixTransposeMatrix v x (insert a s)).updateRow a (colVecN x) =
        singleXTransposeMatrix v x s a := by
      ext j i
      by_cases hja : j = a
      · subst hja
        simp [singleXTransposeMatrix]
      · dsimp [singleXTransposeMatrix]
        rw [Matrix.updateRow_ne hja, Matrix.updateRow_ne hja]
        simp [mixTransposeMatrix, hja]
    calc
      (mixTransposeMatrix v x (insert a s)).det
        = ((mixTransposeMatrix v x (insert a s)).updateRow a (colVecN (v a) + colVecN x)).det := by
          rw [← hsplit]
      _ = ((mixTransposeMatrix v x (insert a s)).updateRow a (colVecN (v a))).det +
            ((mixTransposeMatrix v x (insert a s)).updateRow a (colVecN x)).det := by
          rw [Matrix.det_updateRow_add]
      _ = (mixTransposeMatrix v x s).det + (singleXTransposeMatrix v x s a).det := by
          rw [hleft, hright]
      _ = ((∑ k ∈ s, nAryDiff (Function.update v k x)) + nAryDiff v) +
            nAryDiff (Function.update v a x) := by
          rw [ih, det_singleXTransposeMatrix_eq_empty v x s ha,
            det_singleXTransposeMatrix_empty_eq_nAryDiff]
      _ = (∑ k ∈ insert a s, nAryDiff (Function.update v k x)) + nAryDiff v := by
          rw [Finset.sum_insert ha]
          ring

/-- Column-expansion identity for `paperAuxVandermonde`: expanding each column `k` into
`col(v k) + col(x)` and eliminating determinants with repeated columns yields
`(paperAuxVandermonde v x).det = (∑ k : Fin n, nAryDiff (Function.update v k x)) + nAryDiff v`. -/
theorem det_paperAuxVandermonde_col_expansion {n : ℕ} (v : Fin n → R) (x : R) :
    (paperAuxVandermonde v x).det =
      (∑ k : Fin n, nAryDiff (Function.update v k x)) + nAryDiff v := by
  have hT : (paperAuxVandermonde v x)ᵀ = mixTransposeMatrix v x Finset.univ := by
    ext j i
    simp [mixTransposeMatrix, colVecN]
  rw [← det_transpose, hT, det_mixTransposeMatrix]

/-- Fundamental `n`-ary difference decomposition (`2 ≤ n`) with respect to an arbitrary
additional quantity `x`:
`[x₁, ..., x_n] = ∑ k : Fin n, [x₁, ..., x_{k-1}, x, x_{k+1}, ..., x_n]`.
Proved by equating the row and column determinant expansions of `paperAuxVandermonde v x`. -/
theorem nAryDiff_decomposition {n : ℕ} (hn : 2 ≤ n) (v : Fin n → R) (x : R) :
    nAryDiff v = ∑ k : Fin n, nAryDiff (Function.update v k x) := by
  have hrow := det_paperAuxVandermonde_row_expansion hn v x
  have hcol := det_paperAuxVandermonde_col_expansion v x
  calc
    nAryDiff v = 2 * nAryDiff v - nAryDiff v := by ring
    _ = (paperAuxVandermonde v x).det - nAryDiff v := by rw [hrow]
    _ = ∑ k : Fin n, nAryDiff (Function.update v k x) := by
      rw [hcol]
      ring

/-- For `n = 2`, `nAryDiff ![x₁, x₂]` equals `x₂ - x₁ = binaryDiff x₂ x₁ = -binaryDiff x₁ x₂`. -/
theorem nAryDiff_two_eq (x₁ x₂ : R) :
    nAryDiff ![x₁, x₂] = binaryDiff x₂ x₁ ∧ nAryDiff ![x₁, x₂] = -binaryDiff x₁ x₂ := by
  rw [nAryDiff_eq_prod]
  simp only [Fin.prod_univ_two, Fin.isValue]
  have h0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [h0, h1]
  simp only [Finset.prod_singleton, Finset.prod_empty, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, binaryDiff_def]
  exact ⟨trivial, by ring⟩

/-- For `n = 3`, `nAryDiff ![x₁, x₂, x₃]` coincides identically with `ternaryDiff x₁ x₂ x₃`. -/
theorem nAryDiff_three_eq_ternaryDiff (x₁ x₂ x₃ : R) :
    nAryDiff ![x₁, x₂, x₃] = ternaryDiff x₁ x₂ x₃ := by
  rw [nAryDiff_eq_det_vandermonde, ternaryDiff_eq_det_vandermonde]

/-- Specializing `nAryDiff_decomposition` to `n = 3` recovers the ternary decomposition
`ternaryDiff x₁ x₂ x₃ = ternaryDiff x x₂ x₃ + ternaryDiff x₁ x x₃ + ternaryDiff x₁ x₂ x`. -/
theorem nAryDiff_decomposition_three (x₁ x₂ x₃ x : R) :
    nAryDiff ![x₁, x₂, x₃] =
      ternaryDiff x x₂ x₃ + ternaryDiff x₁ x x₃ + ternaryDiff x₁ x₂ x := by
  rw [nAryDiff_decomposition (by decide : 2 ≤ 3) ![x₁, x₂, x₃] x, Fin.sum_univ_three]
  have hu0 : Function.update ![x₁, x₂, x₃] 0 x = ![x, x₂, x₃] := by
    ext i; fin_cases i <;> rfl
  have hu1 : Function.update ![x₁, x₂, x₃] 1 x = ![x₁, x, x₃] := by
    ext i; fin_cases i <;> rfl
  have hu2 : Function.update ![x₁, x₂, x₃] 2 x = ![x₁, x₂, x] := by
    ext i; fin_cases i <;> rfl
  rw [hu0, hu1, hu2, nAryDiff_three_eq_ternaryDiff, nAryDiff_three_eq_ternaryDiff,
    nAryDiff_three_eq_ternaryDiff]

/-- Translation invariance of the `n`-ary difference:
`nAryDiff (fun k ↦ v k + t) = nAryDiff v`. -/
theorem nAryDiff_add_const {n : ℕ} (v : Fin n → R) (t : R) :
    nAryDiff (fun k ↦ v k + t) = nAryDiff v := by
  rw [nAryDiff_eq_det_vandermonde, nAryDiff_eq_det_vandermonde, Matrix.det_vandermonde_add]

/-- Vanishing of `nAryDiff v` whenever two distinct entries coincide (`v i = v j` with `i ≠ j`). -/
theorem nAryDiff_eq_zero_of_eq {n : ℕ} {v : Fin n → R} {i j : Fin n}
    (hij : i ≠ j) (hv : v i = v j) :
    nAryDiff v = 0 := by
  rw [nAryDiff_eq_det_vandermonde]
  refine Matrix.det_zero_of_row_eq hij ?_
  ext k
  simp [hv]

/-- Alternating antisymmetry of `nAryDiff`: swapping two distinct indices `i ≠ j` negates
`nAryDiff v`. -/
theorem nAryDiff_swap {n : ℕ} (v : Fin n → R) {i j : Fin n} (hij : i ≠ j) :
    nAryDiff (v ∘ Equiv.swap i j) = -nAryDiff v := by
  rw [nAryDiff_eq_det_vandermonde, nAryDiff_eq_det_vandermonde]
  have hsub : Matrix.vandermonde (v ∘ Equiv.swap i j) =
      (Matrix.vandermonde v).submatrix (Equiv.swap i j) id := by
    ext r c
    simp
  rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp

end NAryVandermonde

section NAryStraightLineGeometry

/-- Straight-line geometric invariance of the `n`-ary difference: for points `o` and `a k` on `ℝ`
with `o ≤ a k` for every `k : Fin n`, the `n`-ary difference of Euclidean distances
`nAryDiff (fun k ↦ dist o (a k))` equals `nAryDiff a` and is independent of `o`. -/
theorem nAryDiff_dist_invariant {n : ℕ} {o : ℝ} {a : Fin n → ℝ} (ho : ∀ k, o ≤ a k) :
    nAryDiff (fun k ↦ dist o (a k)) = nAryDiff a := by
  have hdist : (fun k ↦ dist o (a k)) = (fun k ↦ a k + (-o)) := by
    ext k
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (ho k))]
    ring
  rw [hdist, nAryDiff_add_const]

end NAryStraightLineGeometry

end Papers.arxiv_1209_5012

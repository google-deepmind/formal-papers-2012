module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hua Zhou, Kenneth Lange, "Path Following in
   the Exact Penalty Method of Convex Programming", arXiv:1201.3593 (v1),
   https://arxiv.org/abs/1201.3593. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinEigenvalueViscosity
public import PaperLib.Analysis.Matrix.SymmVec
public import Papers.arxiv_1201_3593.ExactPenalty

/-!
# Lower-Triangular Vectorization, Duplication Matrix, and Minimum-Eigenvalue Convexity

Semidefinite programming coordinate infrastructure for Section 4, Example 4.6 (lines 562–667) of
Hua Zhou and Kenneth Lange, *Path Following in the Exact Penalty Method of Convex Programming*
(`arXiv:1201.3593`).

## Main declarations

- `LowerTriIndex`, `lowerTriUpperEquiv`, `two_mul_card_lowerTriIndex`, `card_lowerTriIndex`:
  lower-triangular matrix index type `{ij : Fin n × Fin n // ij.2 ≤ ij.1}` of cardinality
  `n * (n + 1) / 2`.
- `lowerTriVec`, `symmOfLowerTriVec`, `isSymm_symmOfLowerTriVec`, `symmOfLowerTriVecLM`,
  `lowerTriBasisMatrix`, `lowerTriBasisMatrix_eq_single_add`, `vecMul_single_one`,
  `single_one_mulVec`, `dotProduct_lowerTriBasisMatrix_mulVec`: unscaled lower-triangular
  vectorization and elementary symmetric basis perturbations.
- `matrixVec`, `duplicationMatrix`, `duplicationMatrix_mulVec_eq_matrixVec`,
  `duplicationMatrix_transpose_mul_self`, `posDef_duplicationMatrix_transpose_mul_self`,
  `frobeniusNormSq`, `frobeniusNormSq_symmOfLowerTriVec_eq_quadForm`,
  `trace_mul_symmOfLowerTriVec_eq_dotProduct`, `trace_mul_symmOfLowerTriVec_sub_eq_sum`,
  `partial_trace_mul_symmOfLowerTriVec_sub`: unscaled duplication matrix `D`, positive
  definiteness of `Dᵀ * D`, Frobenius norm identity, and trace constraint derivatives.
- `neg_minEigenvalue_nonpos_iff_posSemidef`, `convexOn_neg_minEigenvalue_univ`,
  `convexOn_neg_minEigenvalue_symm`, `convexOn_neg_minEigenvalue_euc`, `sdpConvProgram`,
  `sdpConvProgram_isConvexProgram`: global convexity of `-ν₁(X)` and reduction of linear SDPs to
  standard functional convex programs.

## Source correspondence

Anchored to `path-convprog.tex`, Section 4, Example 4.6
(lines 562–619).

-/

@[expose] public section

noncomputable section

open Matrix Set
open scoped BigOperators Matrix

namespace Papers.arxiv_1201_3593

/-! ### 1. Lower-Triangular Vectorization and Unscaled Duplication Matrix (Example 4.6) -/

section DuplicationMatrix

/-- Lower-triangular matrix index `(i, j)` with `j ≤ i` (`0 ≤ j ≤ i < n`). -/
abbrev LowerTriIndex (n : ℕ) : Type := {ij : Fin n × Fin n // ij.2 ≤ ij.1}

/-- Bijection between `LowerTriIndex n` and `TauCeti.upperTriangle n` via coordinate swap. -/
def lowerTriUpperEquiv (n : ℕ) : LowerTriIndex n ≃ TauCeti.upperTriangle n where
  toFun ij := ⟨ij.1.swap, ij.2⟩
  invFun ij := ⟨ij.1.swap, ij.2⟩
  left_inv _ := Subtype.ext (Prod.swap_swap _)
  right_inv _ := Subtype.ext (Prod.swap_swap _)

/-- Identity `2 * |LowerTriIndex n| = n * (n + 1)`. -/
theorem two_mul_card_lowerTriIndex (n : ℕ) :
    2 * Fintype.card (LowerTriIndex n) = n * (n + 1) := by
  let e1 : Fin n ⊕ {ij : Fin n × Fin n // ij.2 < ij.1} ≃ LowerTriIndex n :=
    { toFun := Sum.elim (fun i ↦ ⟨(i, i), le_rfl⟩) (fun ij ↦ ⟨ij.1, ij.2.le⟩)
      invFun := fun ij ↦
        if h : ij.1.1 = ij.1.2 then Sum.inl ij.1.1
        else Sum.inr ⟨ij.1, lt_of_le_of_ne ij.2 (Ne.symm h)⟩
      left_inv := fun x ↦ by
        rcases x with i | ⟨⟨i, j⟩, h⟩
        · simp
        · simp [h.ne']
      right_inv := fun ⟨⟨k, l⟩, h⟩ ↦ by by_cases hkl : k = l <;> simp [hkl] }
  let e2 : (Fin n ⊕ {ij : Fin n × Fin n // ij.2 < ij.1}) ⊕
      {ij : Fin n × Fin n // ij.2 < ij.1} ≃ Fin n × Fin n :=
    { toFun := Sum.elim (Sum.elim (fun i ↦ (i, i)) Subtype.val) (fun ij ↦ ij.1.swap)
      invFun := fun p ↦ if h : p.1 = p.2 then Sum.inl (Sum.inl p.1)
        else if hlt : p.2 < p.1 then Sum.inl (Sum.inr ⟨p, hlt⟩)
        else Sum.inr ⟨p.swap, lt_of_le_of_ne (le_of_not_gt hlt) h⟩
      left_inv := fun x ↦ by
        rcases x with (i | ⟨⟨i, j⟩, h⟩) | ⟨⟨i, j⟩, h⟩
        · simp
        · simp [h.ne', h]
        · simp [h.ne, not_lt.mpr h.le]
      right_inv := fun ⟨i, j⟩ ↦ by
        rcases lt_trichotomy j i with h | rfl | h
        · simp [h.ne', h]
        · simp
        · simp [h.ne, not_lt.mpr h.le] }
  have h1 := Fintype.card_congr e1
  have h2 := Fintype.card_congr e2
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h1 h2
  have hmul : n * (n + 1) = n * n + n := by ring
  omega

/-- Exact lower-triangular cardinality `|LowerTriIndex n| = n * (n + 1) / 2`. -/
theorem card_lowerTriIndex (n : ℕ) :
    Fintype.card (LowerTriIndex n) = n * (n + 1) / 2 := by
  have h := two_mul_card_lowerTriIndex n; omega

/-- Unscaled lower-triangular vectorization `v(X)` extracting entries `(i, j)` with `j ≤ i`. -/
def lowerTriVec {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : LowerTriIndex n → ℝ :=
  fun ij ↦ X ij.1.1 ij.1.2

@[simp, grind =] theorem lowerTriVec_apply {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ)
    (ij : LowerTriIndex n) : lowerTriVec X ij = X ij.1.1 ij.1.2 := rfl

/-- Definitional unfolding of `lowerTriVec`. -/
theorem lowerTriVec_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    lowerTriVec X = fun ij ↦ X ij.1.1 ij.1.2 := rfl

/-- Symmetric matrix reconstructed from unscaled lower-triangular coordinates `x`. -/
def symmOfLowerTriVec {n : ℕ} (x : LowerTriIndex n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if hij : j ≤ i then x ⟨(i, j), hij⟩ else x ⟨(j, i), le_of_not_ge hij⟩

/-- Definitional unfolding of `symmOfLowerTriVec`. -/
theorem symmOfLowerTriVec_def {n : ℕ} (x : LowerTriIndex n → ℝ) :
    symmOfLowerTriVec x =
      Matrix.of fun i j ↦ if hij : j ≤ i then x ⟨(i, j), hij⟩ else x ⟨(j, i), le_of_not_ge hij⟩ :=
  rfl

/-- Symmetry of `symmOfLowerTriVec x`. -/
theorem isSymm_symmOfLowerTriVec {n : ℕ} (x : LowerTriIndex n → ℝ) :
    (symmOfLowerTriVec x).IsSymm := by
  ext i j; simp only [transpose_apply, symmOfLowerTriVec, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dite_eq_right (not_le.mpr h), dite_eq_left h.le]
  · rfl
  · rw [dite_eq_left h.le, dite_eq_right (not_le.mpr h)]

@[simp] theorem symmOfLowerTriVec_apply_of_le {n : ℕ} (x : LowerTriIndex n → ℝ)
    {i j : Fin n} (hij : j ≤ i) : symmOfLowerTriVec x i j = x ⟨(i, j), hij⟩ := by
  simp [symmOfLowerTriVec, hij]

@[simp] theorem symmOfLowerTriVec_apply_of_lt {n : ℕ} (x : LowerTriIndex n → ℝ)
    {i j : Fin n} (hij : i < j) : symmOfLowerTriVec x i j = x ⟨(j, i), hij.le⟩ := by
  simp [symmOfLowerTriVec, not_le.mpr hij]

@[simp] theorem lowerTriVec_symmOfLowerTriVec {n : ℕ} (x : LowerTriIndex n → ℝ) :
    lowerTriVec (symmOfLowerTriVec x) = x := by ext ⟨⟨i, j⟩, h⟩; simp [h]

theorem symmOfLowerTriVec_lowerTriVec {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    symmOfLowerTriVec (lowerTriVec X) = X := by
  ext i j; by_cases hij : j ≤ i <;> simp [hij, not_le.mp, hX.apply j i]

@[simp] theorem symmOfLowerTriVec_zero (n : ℕ) :
    symmOfLowerTriVec (0 : LowerTriIndex n → ℝ) = 0 := by
  ext i j; simp [symmOfLowerTriVec]

/-- Linear map lifting `LowerTriIndex n → ℝ` to symmetric matrices `Matrix (Fin n) (Fin n) ℝ`. -/
def symmOfLowerTriVecLM (n : ℕ) : (LowerTriIndex n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun := symmOfLowerTriVec
  map_add' x y := by ext i j; dsimp [symmOfLowerTriVec]; split_ifs <;> rfl
  map_smul' c x := by
    ext i j; simp only [RingHom.id_apply]; dsimp [symmOfLowerTriVec]
    split_ifs <;> rfl

/-- Linearity combination identity for `symmOfLowerTriVec`. -/
theorem symmOfLowerTriVec_add_smul {n : ℕ} (a b : ℝ) (x y : LowerTriIndex n → ℝ) :
    symmOfLowerTriVec (a • x + b • y) = a • symmOfLowerTriVec x + b • symmOfLowerTriVec y :=
  (symmOfLowerTriVecLM n).map_add (a • x) (b • y) |>.trans (by
    rw [(symmOfLowerTriVecLM n).map_smul, (symmOfLowerTriVecLM n).map_smul]; rfl)

/-- Elementary symmetric basis perturbation `∂X/∂x_{ij} = E_{ij} + 1_{i ≠ j} E_{ji}`. -/
def lowerTriBasisMatrix {n : ℕ} (ij : LowerTriIndex n) : Matrix (Fin n) (Fin n) ℝ :=
  symmOfLowerTriVec (Pi.single ij 1)

/-- Definitional unfolding of `lowerTriBasisMatrix`. -/
theorem lowerTriBasisMatrix_def {n : ℕ} (ij : LowerTriIndex n) :
    lowerTriBasisMatrix ij = symmOfLowerTriVec (Pi.single ij 1) := rfl

/-- Expansion `lowerTriBasisMatrix ⟨(i, j), h⟩ = E_{ij} + 1_{i ≠ j} E_{ji}`. -/
theorem lowerTriBasisMatrix_eq_single_add {n : ℕ} (ij : LowerTriIndex n) :
    lowerTriBasisMatrix ij =
      Matrix.single ij.1.1 ij.1.2 1 +
        (if ij.1.1 ≠ ij.1.2 then Matrix.single ij.1.2 ij.1.1 1 else 0) := by
  rcases ij with ⟨⟨i, j⟩, hji⟩; ext a b
  rw [lowerTriBasisMatrix, Matrix.add_apply]
  by_cases hba : b ≤ a
  · rw [symmOfLowerTriVec_apply_of_le _ hba, Pi.single_apply, Matrix.single_apply]
    by_cases hij : i = j
    · subst hij; simp [Subtype.ext_iff, Prod.ext_iff, eq_comm]
    · have hlt : j < i := lt_of_le_of_ne hji (Ne.symm hij)
      simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, Matrix.single_apply]
      by_cases h1 : a = i ∧ b = j
      · rcases h1 with ⟨rfl, rfl⟩; simp [Ne.symm hij]
      · have hne1 : (⟨(a, b), hba⟩ : LowerTriIndex n) ≠ ⟨(i, j), hji⟩ :=
          fun h ↦ h1 (Prod.ext_iff.mp (congrArg Subtype.val h))
        have hne2 : ¬(i = a ∧ j = b) := fun ⟨ha, hb⟩ ↦ h1 ⟨ha.symm, hb.symm⟩
        have hne3 : ¬(j = a ∧ i = b) := fun ⟨ha, hb⟩ ↦ by subst ha hb; exact hlt.not_ge hba
        simp [hne1, hne2, hne3]
  · have hab : a < b := lt_of_not_ge hba
    rw [symmOfLowerTriVec_apply_of_lt _ hab, Pi.single_apply, Matrix.single_apply]
    by_cases hij : i = j
    · subst hij
      have hne1 : (⟨(b, a), hab.le⟩ : LowerTriIndex n) ≠ ⟨(i, i), hji⟩ :=
        fun h ↦ hab.ne (by
          have hp := Prod.ext_iff.mp (congrArg Subtype.val h)
          exact hp.2.trans hp.1.symm)
      have hne2 : ¬(i = a ∧ i = b) := fun ⟨ha, hb⟩ ↦ hab.ne (ha.symm.trans hb)
      simp [hne1, hne2]
    · have hlt : j < i := lt_of_le_of_ne hji (Ne.symm hij)
      simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, Matrix.single_apply]
      by_cases h1 : b = i ∧ a = j
      · rcases h1 with ⟨rfl, rfl⟩; simp [hij]
      · have hne1 : (⟨(b, a), hab.le⟩ : LowerTriIndex n) ≠ ⟨(i, j), hji⟩ :=
          fun h ↦ h1 (Prod.ext_iff.mp (congrArg Subtype.val h))
        have hne2 : ¬(i = a ∧ j = b) := fun ⟨ha, hb⟩ ↦ by
          subst ha hb; exact hab.not_ge hlt.le
        have hne3 : ¬(j = a ∧ i = b) := fun ⟨ha, hb⟩ ↦ h1 ⟨hb.symm, ha.symm⟩
        simp [hne1, hne2, hne3]

/-- Row action `uᵀ E_{ij} = u_i e_jᵀ` (vector-matrix product). -/
theorem vecMul_single_one {n : ℕ} (u : Fin n → ℝ) (i j : Fin n) :
    u ᵥ* Matrix.single i j (1 : ℝ) = u i • Pi.single j 1 := by
  ext k; simp only [vecMul, dotProduct, Matrix.single_apply, mul_ite, mul_one, mul_zero,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

/-- Column action `E_{kl} u = u_l e_k` (matrix-vector product). -/
theorem single_one_mulVec {n : ℕ} (k l : Fin n) (u : Fin n → ℝ) :
    Matrix.single k l (1 : ℝ) *ᵥ u = u l • Pi.single k 1 := by
  ext i; simp only [mulVec, dotProduct, Matrix.single_apply, ite_mul, one_mul, zero_mul,
    Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hki : k = i
  · subst hki; simp
  · simp [hki, Ne.symm hki]

/-- Quadratic evaluation `uᵀ (∂X/∂x_{ij}) u = (2 - δ_{ij}) u_i u_j`. -/
theorem dotProduct_lowerTriBasisMatrix_mulVec {n : ℕ} (ij : LowerTriIndex n) (u : Fin n → ℝ) :
    u ⬝ᵥ (lowerTriBasisMatrix ij *ᵥ u) =
      (if ij.1.1 = ij.1.2 then 1 else 2) * u ij.1.1 * u ij.1.2 := by
  rw [lowerTriBasisMatrix_eq_single_add, add_mulVec, dotProduct_add]
  have h1 : u ⬝ᵥ (Matrix.single ij.1.1 ij.1.2 (1 : ℝ) *ᵥ u) = u ij.1.1 * u ij.1.2 := by
    rw [single_one_mulVec, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, mul_comm]
  by_cases hij : ij.1.1 = ij.1.2
  · have h2 := h1; rw [hij] at h2; simp [hij, h2]
  · have h2 : u ⬝ᵥ (Matrix.single ij.1.2 ij.1.1 (1 : ℝ) *ᵥ u) = u ij.1.1 * u ij.1.2 := by
      rw [single_one_mulVec, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    simp [hij, h1, h2]; ring

/-- Entrywise vectorization `vec(M)` of a square matrix `M : Matrix (Fin n) (Fin n) ℝ`. -/
def matrixVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Fin n × Fin n → ℝ := fun p ↦ M p.1 p.2

@[simp, grind =] theorem matrixVec_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n × Fin n) : matrixVec M p = M p.1 p.2 := rfl

/-- The unscaled `n² × ½n(n+1)` duplication matrix `D` with `D_{(a,b),(i,j)} = 1` iff
`(a, b) = (i, j) ∨ (a, b) = (j, i)`. -/
def duplicationMatrix (n : ℕ) : Matrix (Fin n × Fin n) (LowerTriIndex n) ℝ :=
  Matrix.of fun ab ij ↦ if ab = ij.1 ∨ ab = ij.1.swap then 1 else 0

private lemma eq_or_swap_eq_iff {n : ℕ} {a b : Fin n} {ij : LowerTriIndex n} :
    ((a, b) = ij.1 ∨ (a, b) = ij.1.swap) ↔
      if h : b ≤ a then ij = ⟨(a, b), h⟩ else ij = ⟨(b, a), le_of_not_ge h⟩ := by
  rcases ij with ⟨⟨i, j⟩, hji⟩
  by_cases hba : b ≤ a
  · rw [dite_eq_left hba]
    refine ⟨?_, fun h ↦ by cases h; exact Or.inl rfl⟩
    rintro (h | h) <;> rw [Prod.ext_iff] at h
    · exact Subtype.ext (Prod.ext h.1.symm h.2.symm)
    · have ha : a = j := h.1; have hb : b = i := h.2
      subst ha hb; have hij : a = b := le_antisymm hji hba
      subst hij; rfl
  · rw [dite_eq_right hba]
    have hab : a < b := lt_of_not_ge hba
    refine ⟨?_, fun h ↦ by cases h; exact Or.inr rfl⟩
    rintro (h | h) <;> rw [Prod.ext_iff] at h
    · have ha : a = i := h.1; have hb : b = j := h.2
      subst ha hb; exact absurd hji hab.not_ge
    · exact Subtype.ext (Prod.ext h.2.symm h.1.symm)

/-- Fundamental duplication identity `D *ᵥ x = vec(symmOfLowerTriVec x)`. -/
theorem duplicationMatrix_mulVec_eq_matrixVec {n : ℕ} (x : LowerTriIndex n → ℝ) :
    duplicationMatrix n *ᵥ x = matrixVec (symmOfLowerTriVec x) := by
  ext ⟨a, b⟩; simp only [mulVec, dotProduct, duplicationMatrix, Matrix.of_apply, matrixVec_apply,
    symmOfLowerTriVec, eq_or_swap_eq_iff]
  by_cases hba : b ≤ a <;> simp [hba]

/-- Explicit diagonal form of `Dᵀ * D`: entries are `1` on `i = j` and `2` on `j < i`. -/
theorem duplicationMatrix_transpose_mul_self (n : ℕ) :
    (duplicationMatrix n)ᵀ * duplicationMatrix n =
      Matrix.diagonal (fun ij : LowerTriIndex n ↦ if ij.1.1 = ij.1.2 then 1 else 2) := by
  ext ⟨⟨i, j⟩, hji⟩ ⟨⟨k, l⟩, hlk⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, duplicationMatrix, Matrix.of_apply,
    Matrix.diagonal_apply]
  by_cases heq : (⟨(i, j), hji⟩ : LowerTriIndex n) = ⟨(k, l), hlk⟩
  · cases heq; simp only [ite_true]
    by_cases hij : i = j
    · subst hij
      have hterm : ∀ ab : Fin n × Fin n,
          (if ab = (i, i) ∨ ab = (i, i).swap then (1 : ℝ) else 0) *
            (if ab = (i, i) ∨ ab = (i, i).swap then 1 else 0) =
          if ab = (i, i) then 1 else 0 := fun ⟨a, b⟩ ↦ by by_cases h : (a, b) = (i, i) <;> simp [h]
      simp_rw [hterm]; simp
    · have hne : (i, j) ≠ (j, i) := fun h ↦ hij (congrArg Prod.fst h)
      have hterm : ∀ ab : Fin n × Fin n,
          (if ab = (i, j) ∨ ab = (i, j).swap then (1 : ℝ) else 0) *
            (if ab = (i, j) ∨ ab = (i, j).swap then 1 else 0) =
          (if ab = (i, j) then 1 else 0) + (if ab = (j, i) then 1 else 0) := fun ab ↦ by
        by_cases h1 : ab = (i, j)
        · subst h1; simp [hne]
        · by_cases h2 : ab = (j, i)
          · subst h2; simp [hne.symm]
          · simp [h1, h2]
      simp_rw [hij, ite_false, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]; norm_num
  · simp only [heq, ite_false]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ _ ↦ ?_
    by_cases h1 : (a, b) = (i, j) ∨ (a, b) = (j, i)
    · have h2 : ¬ ((a, b) = (k, l) ∨ (a, b) = (l, k)) := fun h2' ↦ by
        have hL := (@eq_or_swap_eq_iff n a b ⟨(i, j), hji⟩).mp h1
        have hR := (@eq_or_swap_eq_iff n a b ⟨(k, l), hlk⟩).mp h2'
        by_cases hba : b ≤ a
        · rw [dite_eq_left hba] at hL hR; exact heq (hL.trans hR.symm)
        · rw [dite_eq_right hba] at hL hR; exact heq (hL.trans hR.symm)
      split_ifs with ha hb
      · exact absurd hb h2
      · ring
      · exact absurd h1 ha
      · ring
    · split_ifs with ha hb
      · exact absurd ha h1
      · ring
      · ring
      · ring

/-- `Dᵀ * D` is positive definite for every dimension `n`. -/
theorem posDef_duplicationMatrix_transpose_mul_self (n : ℕ) :
    ((duplicationMatrix n)ᵀ * duplicationMatrix n).PosDef := by
  rw [duplicationMatrix_transpose_mul_self]
  exact Matrix.PosDef.diagonal fun ij ↦ by split_ifs <;> norm_num

/-- Squared Frobenius norm `‖X‖_F² = ∑_{i,j} X_{ij}²` of a real square matrix. -/
def frobeniusNormSq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2

/-- Definitional unfolding of `frobeniusNormSq`. -/
theorem frobeniusNormSq_def {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNormSq X = ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 := rfl

@[simp] theorem frobeniusNormSq_zero (n : ℕ) :
    frobeniusNormSq (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [frobeniusNormSq]

/-- Identity `‖X‖_F² = xᵀ (Dᵀ D) x` for `X = symmOfLowerTriVec x`. -/
theorem frobeniusNormSq_symmOfLowerTriVec_eq_quadForm {n : ℕ} (x : LowerTriIndex n → ℝ) :
    frobeniusNormSq (symmOfLowerTriVec x) =
      x ⬝ᵥ (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ x) := by
  have h1 : x ⬝ᵥ (((duplicationMatrix n)ᵀ * duplicationMatrix n) *ᵥ x) =
      (duplicationMatrix n *ᵥ x) ⬝ᵥ (duplicationMatrix n *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, duplicationMatrix_mulVec_eq_matrixVec, frobeniusNormSq, ← Fintype.sum_prod_type']
  exact Finset.sum_congr rfl fun p _ ↦ by simp [sq]

/-- Trace inner-product identity `tr(C X) = vec(C)ᵀ (D x)` for `X = symmOfLowerTriVec x`. -/
theorem trace_mul_symmOfLowerTriVec_eq_dotProduct {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (x : LowerTriIndex n → ℝ) :
    (C * symmOfLowerTriVec x).trace = matrixVec C ⬝ᵥ (duplicationMatrix n *ᵥ x) := by
  rw [duplicationMatrix_mulVec_eq_matrixVec, Matrix.trace, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag, Matrix.mul_apply, matrixVec_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [(isSymm_symmOfLowerTriVec x).apply j i]

/-- Trace constraint expansion in lower-triangular coordinates:
`tr(A X) - b = ∑_{l ≤ k} (A_{kl} + 1_{k ≠ l} A_{lk}) x_{kl} - b`. -/
theorem trace_mul_symmOfLowerTriVec_sub_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : ℝ) (x : LowerTriIndex n → ℝ) :
    (A * symmOfLowerTriVec x).trace - b =
      (∑ kl : LowerTriIndex n,
        (A kl.1.1 kl.1.2 + if kl.1.1 ≠ kl.1.2 then A kl.1.2 kl.1.1 else 0) * x kl) - b := by
  rw [trace_mul_symmOfLowerTriVec_eq_dotProduct, duplicationMatrix_mulVec_eq_matrixVec, dotProduct]
  congr 1
  let e : (Fin n ⊕ {kl : Fin n × Fin n // kl.2 < kl.1}) ⊕
      {kl : Fin n × Fin n // kl.2 < kl.1} ≃ Fin n × Fin n :=
    { toFun := Sum.elim (Sum.elim (fun k ↦ (k, k)) Subtype.val) (fun kl ↦ kl.1.swap)
      invFun := fun p ↦ if h : p.1 = p.2 then Sum.inl (Sum.inl p.1)
        else if hlt : p.2 < p.1 then Sum.inl (Sum.inr ⟨p, hlt⟩)
        else Sum.inr ⟨p.swap, lt_of_le_of_ne (le_of_not_gt hlt) h⟩
      left_inv := fun z ↦ by
        rcases z with (i | ⟨⟨i, j⟩, h⟩) | ⟨⟨i, j⟩, h⟩
        · simp
        · simp [h.ne', h]
        · simp [h.ne, not_lt.mpr h.le]
      right_inv := fun ⟨i, j⟩ ↦ by
        rcases lt_trichotomy j i with h | rfl | h
        · simp [h.ne', h]
        · simp
        · simp [h.ne, not_lt.mpr h.le] }
  let e' : Fin n ⊕ {kl : Fin n × Fin n // kl.2 < kl.1} ≃ LowerTriIndex n :=
    { toFun := Sum.elim (fun k ↦ ⟨(k, k), le_rfl⟩) (fun kl ↦ ⟨kl.1, kl.2.le⟩)
      invFun := fun kl ↦ if h : kl.1.1 = kl.1.2 then Sum.inl kl.1.1
        else Sum.inr ⟨kl.1, lt_of_le_of_ne kl.2 (Ne.symm h)⟩
      left_inv := fun z ↦ by
        rcases z with k | ⟨⟨k, l⟩, h⟩
        · simp
        · simp [h.ne']
      right_inv := fun ⟨⟨k, l⟩, h⟩ ↦ by by_cases hkl : k = l <;> simp [hkl] }
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp e']
  simp only [e, e', Fintype.sum_sum_type, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
    matrixVec_apply, Prod.fst_swap, Prod.snd_swap, ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
  simp only [symmOfLowerTriVec_apply_of_le x le_rfl, add_assoc]
  congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨⟨k, l⟩, hlt⟩ _ ↦ ?_
  rw [symmOfLowerTriVec_apply_of_le x hlt.le, symmOfLowerTriVec_apply_of_lt x hlt]
  dsimp only
  by_cases hkl : k = l
  · exact absurd hkl hlt.ne'
  · simp [hkl]; ring

/-- Partial derivative `∂/∂x_{kl} (tr(A X(x)) - b) = A_{kl} + 1_{k ≠ l} A_{lk}`. -/
theorem partial_trace_mul_symmOfLowerTriVec_sub {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b : ℝ)
    (x₀ : EuclideanSpace ℝ (LowerTriIndex n)) (kl : LowerTriIndex n) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
        (A * symmOfLowerTriVec x.ofLp).trace - b) x₀ (EuclideanSpace.single kl 1) =
      A kl.1.1 kl.1.2 + (if kl.1.1 ≠ kl.1.2 then A kl.1.2 kl.1.1 else 0) := by
  let w : LowerTriIndex n → ℝ := fun p ↦
    A p.1.1 p.1.2 + if p.1.1 ≠ p.1.2 then A p.1.2 p.1.1 else 0
  let g : EuclideanSpace ℝ (LowerTriIndex n) →L[ℝ] ℝ :=
    ∑ p : LowerTriIndex n, w p • EuclideanSpace.proj p
  have hfn : (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
      (A * symmOfLowerTriVec x.ofLp).trace - b) = fun x ↦ g x - b := by
    ext x; rw [trace_mul_symmOfLowerTriVec_sub_eq_sum]; simp [g, w, EuclideanSpace.proj]
  rw [hfn, (g.hasFDerivAt.sub_const b).fderiv]
  simp only [g, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply, mul_ite, mul_one, mul_zero]
  exact (Finset.sum_ite_eq' Finset.univ kl w).trans (by simp [w])

end DuplicationMatrix

/-! ### 2. Convexity of `-ν₁` and Linear SDP Convex Program -/

section MinEigConvexity

/-- For a symmetric matrix `X` (`n > 0`), `-minEigenvalue X ≤ 0` iff `X.PosSemidef`. -/
theorem neg_minEigenvalue_nonpos_iff_posSemidef {n : ℕ} [NeZero n]
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    -Matrix.minEigenvalue X ≤ 0 ↔ X.PosSemidef := by
  rw [neg_nonpos]; exact Matrix.minEigenvalue_nonneg_iff_posSemidef hX

/-- Global convexity of `X ↦ -Matrix.minEigenvalue X` on `Matrix (Fin n) (Fin n) ℝ`. -/
theorem convexOn_neg_minEigenvalue_univ (n : ℕ) :
    ConvexOn ℝ Set.univ (fun X : Matrix (Fin n) (Fin n) ℝ ↦ -Matrix.minEigenvalue X) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · rw [show a • X + b • Y = X from Subsingleton.elim _ _, show Y = X from Subsingleton.elim _ _]
    simp only [smul_eq_mul]; rw [← add_mul, hab, one_mul]
  · have : NeZero n := ⟨hn⟩
    have hle : a * Matrix.minEigenvalue X + b * Matrix.minEigenvalue Y ≤
        Matrix.minEigenvalue (a • X + b • Y) := by
      nth_rw 3 [Matrix.minEigenvalue_def]
      have : Nonempty {v : Fin n → ℝ // v ⬝ᵥ v = 1} :=
        ⟨⟨Pi.single 0 1, by rw [dotProduct_single, mul_one, Pi.single_eq_same]⟩⟩
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      have hX := Matrix.minEigenvalue_le_dotProduct X hv
      have hY := Matrix.minEigenvalue_le_dotProduct Y hv
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
      nlinarith
    simp only [smul_eq_mul]; linarith

/-- Convexity of `X ↦ -Matrix.minEigenvalue X` on symmetric matrices. -/
theorem convexOn_neg_minEigenvalue_symm (n : ℕ) :
    ConvexOn ℝ {X : Matrix (Fin n) (Fin n) ℝ | X.IsSymm} (fun X ↦ -Matrix.minEigenvalue X) :=
  ⟨fun _ hX _ hY _ _ _ _ _ ↦ (hX.smul _).add (hY.smul _),
    fun X _ Y _ _ _ ha hb hab ↦ (convexOn_neg_minEigenvalue_univ n).2 (mem_univ X) (mem_univ Y)
      ha hb hab⟩

/-- Convexity of `-minEigenvalue` on `EuclideanSpace ℝ (LowerTriIndex n)`. -/
theorem convexOn_neg_minEigenvalue_euc (n : ℕ) :
    ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (LowerTriIndex n) ↦
      -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  change -Matrix.minEigenvalue (symmOfLowerTriVec (a • x + b • y).ofLp) ≤ _
  rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, symmOfLowerTriVec_add_smul]
  exact (convexOn_neg_minEigenvalue_univ n).2 (mem_univ _) (mem_univ _) ha hb hab

/-- Linear SDP formulated as a `ConvProgram` in lower-triangular coordinates. -/
def sdpConvProgram {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) :
    ConvProgram (EuclideanSpace ℝ (LowerTriIndex n)) (Fin p) (Fin 1) where
  obj x := (C * symmOfLowerTriVec x.ofLp).trace
  eqCon i x := (A i * symmOfLowerTriVec x.ofLp).trace - b i
  ineqCon _ x := -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp)

@[simp, grind =] theorem sdpConvProgram_obj {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    (sdpConvProgram C A b).obj x = (C * symmOfLowerTriVec x.ofLp).trace := rfl

@[simp, grind =] theorem sdpConvProgram_eqCon {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) (i : Fin p)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    (sdpConvProgram C A b).eqCon i x = (A i * symmOfLowerTriVec x.ofLp).trace - b i := rfl

@[simp, grind =] theorem sdpConvProgram_ineqCon {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) (j : Fin 1)
    (x : EuclideanSpace ℝ (LowerTriIndex n)) :
    (sdpConvProgram C A b).ineqCon j x = -Matrix.minEigenvalue (symmOfLowerTriVec x.ofLp) := rfl

/-- Every linear SDP `sdpConvProgram` is a convex program in the standard functional form. -/
theorem sdpConvProgram_isConvexProgram {n p : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin p → Matrix (Fin n) (Fin n) ℝ) (b : Fin p → ℝ) :
    (sdpConvProgram C A b).IsConvexProgram := by
  have htr : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) (x y : EuclideanSpace ℝ (LowerTriIndex n)),
      (M * symmOfLowerTriVec (t • x + s • y).ofLp).trace =
        t * (M * symmOfLowerTriVec x.ofLp).trace + s * (M * symmOfLowerTriVec y.ofLp).trace := by
    intro M t s x y
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, symmOfLowerTriVec_add_smul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨⟨convex_univ, fun x _ y _ t s _ _ _ ↦ by
      simp only [sdpConvProgram_obj, smul_eq_mul]; rw [htr]⟩,
    fun i ↦ ⟨⟨convex_univ, fun x _ y _ t s _ _ hts ↦ by
        simp only [sdpConvProgram_eqCon, smul_eq_mul]; rw [htr]; linear_combination b i * hts⟩,
      ⟨convex_univ, fun x _ y _ t s _ _ hts ↦ by
        simp only [sdpConvProgram_eqCon, smul_eq_mul]; rw [htr]; linear_combination -b i * hts⟩⟩,
    fun _ ↦ convexOn_neg_minEigenvalue_euc n⟩

end MinEigConvexity

end Papers.arxiv_1201_3593

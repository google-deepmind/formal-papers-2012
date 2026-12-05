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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces
public import PaperLib.NumericalAnalysis.SaddlePoint.Stabilized
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Positivity

/-!
# Path Following Examples Part 2B: Total-Variation Image Denoising and Deblurring

Formalization under standard Lean axioms of Section 4, Example 4.7 (lines 669–711) of Hua Zhou
and Kenneth Lange, *Path Following in the Exact Penalty Method of Convex Programming*
(`arXiv:1201.3593`).

## Main declarations

- `TVEdge`, `card_tvEdge`, `isotropicTV`, `anisotropicTV`, `rofIsotropicObj`, `denoiseAnisoObj`:
  2D `m × n` pixel grid total-variation objectives.
- `tvDiffMatrix`, `tvDiffMatrix_mulVec_inl`, `tvDiffMatrix_mulVec_inr`, `tvDiffMatrix_nnz`,
  `ker_tvDiffMatrix_eq_span_one`, `finrank_range_tvDiffMatrix`,
  `tvDiffMatrix_cycle_linearDependent`: finite-difference matrix `D` of `(2mn - m - n)` rows,
  `2(2mn - m - n)` nonzeros, and rank `mn - 1`.
- `tvAugMatrix`, `tvAugMatrix_mulVec_injective`, `tvAugMatrix_rank`, `posDef_tvAugMatrix_normal`:
  augmented matrix `V` with full column rank `mn` and positive definite normal matrix `Vᵀ V`.
- `tvAugMatrix_normal_apply_of_ne`, `nnz_tvAugMatrix_normal_le`, `optimalGridEquiv`,
  `reindexedNormalMatrix`, `hasBandwidth_reindexedNormalMatrix`: graph-Laplacian sparsity
  `≤ 5mn - 2m - 2n` and bandwidth `min m n` under row- or column-major ordering.
- `tvPseudoinv`, `tvPseudoinv_mul_tvAugMatrix`, `tvPseudoinv_mulVec_single_inr`,
  `denoiseAnisoObj_isMinOn_iff_tvLassoObj_range`: pseudoinverse `B = (Vᵀ V)⁻¹ Vᵀ` and
  subspace-constrained Lasso reparameterization equivalence on `range V`.
- `tvRhoMax`, `isMinOn_denoiseAnisoObj_of_ge_tvRhoMax`,
  `rof_constant_image_of_ge_sqrt_two_mul_rhoMax`: escape-time threshold `ρ_max` and constant-image
  optimality for `ρ ≥ ρ_max` (and `ρ ≥ √2 ρ_max` in isotropic ROF).

## Source correspondence

Anchored to `path-convprog.tex`, Section 4, Example 4.7
(lines 669–711).

## Formalization notes

- For `m, n ≥ 2`, `im(V) ⊊ ℝ^{2mn - m - n + 1}`, so minimizing `f(Bx) + ρ‖x_-‖₁` agrees with
  minimizing `f(u) + ρ‖Du‖₁` when `x` is restricted to `range V`
  (`denoiseAnisoObj_isMinOn_iff_tvLassoObj_range`).
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped BigOperators Gradient InnerProductSpace Matrix

namespace Papers.arxiv_1201_3593

/-! ### 1. Grid Differences, Total Variation, and Rank of `D` -/

section TVDifferenceMatrix

/-- Directed adjacent-pixel edge set on an `m × n` grid: vertical edges `(i, j) → (i+1, j)`
followed by horizontal edges `(i, j) → (i, j+1)`. -/
abbrev TVEdge (m n : ℕ) : Type :=
  ({i : Fin m // i.1 + 1 < m} × Fin n) ⊕ (Fin m × {j : Fin n // j.1 + 1 < n})

private lemma card_fin_succ_lt (k : ℕ) : Fintype.card {i : Fin k // i.1 + 1 < k} = k - 1 := by
  rcases k with _ | k
  · rw [Fintype.card_eq_zero_iff]; exact ⟨fun ⟨i, _⟩ ↦ i.elim0⟩
  · let e : Fin k ≃ {i : Fin (k + 1) // i.1 + 1 < k + 1} :=
      { toFun := fun i ↦ ⟨⟨i.1, by omega⟩, by simp⟩
        invFun := fun i ↦ ⟨i.1.1, by have := i.2; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_congr e, Fintype.card_fin]; omega

/-- For `1 ≤ m` and `1 ≤ n`, `|TVEdge m n| = 2 * m * n - m - n`. -/
theorem card_tvEdge {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Fintype.card (TVEdge m n) = 2 * m * n - m - n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, card_fin_succ_lt,
    card_fin_succ_lt, Fintype.card_fin, Fintype.card_fin]
  have h1 : m ≤ m * n := Nat.le_mul_of_pos_right m hn
  have h2 : n ≤ m * n := Nat.le_mul_of_pos_left n hm
  have hmn : m + n ≤ 2 * m * n := by nlinarith
  rw [Nat.sub_sub]; zify [hm, hn, h1, h2, hmn]; ring

/-- Total-variation finite-difference matrix `D` of size `|TVEdge m n| × (m * n)`. -/
def tvDiffMatrix (m n : ℕ) : Matrix (TVEdge m n) (Fin m × Fin n) ℝ :=
  Matrix.of fun e p ↦ match e with
    | Sum.inl ⟨⟨i, hi⟩, j⟩ =>
        if p = (⟨i.1 + 1, hi⟩, j) then 1 else if p = (i, j) then -1 else 0
    | Sum.inr ⟨i, ⟨j, hj⟩⟩ =>
        if p = (i, ⟨j.1 + 1, hj⟩) then 1 else if p = (i, j) then -1 else 0

theorem tvDiffMatrix_def (m n : ℕ) :
    tvDiffMatrix m n = Matrix.of fun e p ↦ match e with
      | Sum.inl ⟨⟨i, hi⟩, j⟩ =>
          if p = (⟨i.1 + 1, hi⟩, j) then 1 else if p = (i, j) then -1 else 0
      | Sum.inr ⟨i, ⟨j, hj⟩⟩ =>
          if p = (i, ⟨j.1 + 1, hj⟩) then 1 else if p = (i, j) then -1 else 0 := rfl

@[simp, grind =] theorem tvDiffMatrix_mulVec_inl {m n : ℕ} (u : Fin m × Fin n → ℝ)
    (i : Fin m) (hi : i.1 + 1 < m) (j : Fin n) :
    (tvDiffMatrix m n *ᵥ u) (Sum.inl ⟨⟨i, hi⟩, j⟩) = u (⟨i.1 + 1, hi⟩, j) - u (i, j) := by
  have hne : (⟨i.1 + 1, hi⟩, j) ≠ (i, j) := fun h ↦ by
    have := congrArg (fun p : Fin m × Fin n ↦ p.1.1) h; simp at this
  simp only [mulVec, dotProduct, tvDiffMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_add ((⟨i.1 + 1, hi⟩, j) : Fin m × Fin n) ((i, j) : Fin m × Fin n) hne]
  · simp [hne.symm, sub_eq_add_neg]
  · rintro p _ ⟨hp1, hp2⟩; simp [hp1, hp2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

@[simp, grind =] theorem tvDiffMatrix_mulVec_inr {m n : ℕ} (u : Fin m × Fin n → ℝ)
    (i : Fin m) (j : Fin n) (hj : j.1 + 1 < n) :
    (tvDiffMatrix m n *ᵥ u) (Sum.inr ⟨i, ⟨j, hj⟩⟩) = u (i, ⟨j.1 + 1, hj⟩) - u (i, j) := by
  have hne : (i, ⟨j.1 + 1, hj⟩) ≠ (i, j) := fun h ↦ by
    have := congrArg (fun p : Fin m × Fin n ↦ p.2.1) h; simp at this
  simp only [mulVec, dotProduct, tvDiffMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_add ((i, ⟨j.1 + 1, hj⟩) : Fin m × Fin n) ((i, j) : Fin m × Fin n) hne]
  · simp [hne.symm, sub_eq_add_neg]
  · rintro p _ ⟨hp1, hp2⟩; simp [hp1, hp2]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact nonzero count `nnz(D) = 2 * |TVEdge m n|` (`= 2 * (2mn - m - n)` when `m, n ≥ 1`). -/
theorem tvDiffMatrix_nnz (m n : ℕ) :
    (tvDiffMatrix m n).nnz = 2 * Fintype.card (TVEdge m n) := by
  let f : TVEdge m n × Bool → TVEdge m n × (Fin m × Fin n) := fun x ↦
    match x.1 with
    | Sum.inl ⟨⟨i, hi⟩, j⟩ => (x.1, if x.2 then (⟨i.1 + 1, hi⟩, j) else (i, j))
    | Sum.inr ⟨i, ⟨j, hj⟩⟩ => (x.1, if x.2 then (i, ⟨j.1 + 1, hj⟩) else (i, j))
  let S : Finset (TVEdge m n × (Fin m × Fin n)) := Finset.univ.image f
  have hinj : Function.Injective f := by
    rintro ⟨e₁, b₁⟩ ⟨e₂, b₂⟩ h
    have he : e₁ = e₂ := by
      rcases e₁ with ⟨⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩⟩ <;> rcases e₂ with ⟨⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩⟩ <;>
        simpa [f] using congrArg Prod.fst h
    subst he
    rcases e₁ with ⟨⟨i, hi⟩, j⟩ | ⟨i, ⟨j, hj⟩⟩
    · have hp : f (Sum.inl ⟨⟨i, hi⟩, j⟩, b₁) = f (Sum.inl ⟨⟨i, hi⟩, j⟩, b₂) := h
      have hp2 := congrArg Prod.snd hp
      dsimp only [f] at hp2
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have hval : i.1 + 1 = i.1 := by
          simpa using congrArg (fun p : Fin m × Fin n ↦ p.1.1) hp2
        omega
      · exfalso
        have hval : i.1 + 1 = i.1 := by
          simpa using (congrArg (fun p : Fin m × Fin n ↦ p.1.1) hp2).symm
        omega
      · rfl
    · have hp : f (Sum.inr ⟨i, ⟨j, hj⟩⟩, b₁) = f (Sum.inr ⟨i, ⟨j, hj⟩⟩, b₂) := h
      have hp2 := congrArg Prod.snd hp
      dsimp only [f] at hp2
      cases b₁ <;> cases b₂
      · rfl
      · exfalso
        have hval : j.1 + 1 = j.1 := by
          simpa using congrArg (fun p : Fin m × Fin n ↦ p.2.1) hp2
        omega
      · exfalso
        have hval : j.1 + 1 = j.1 := by
          simpa using (congrArg (fun p : Fin m × Fin n ↦ p.2.1) hp2).symm
        omega
      · rfl
  have hsup : (tvDiffMatrix m n).supportPattern = (S : Set (TVEdge m n × (Fin m × Fin n))) := by
    ext ⟨e, p⟩
    simp only [Matrix.mem_supportPattern_iff, Finset.mem_coe, S, Finset.mem_image,
      Finset.mem_univ, true_and, Prod.exists]
    rcases e with ⟨⟨i, hi⟩, j⟩ | ⟨i, ⟨j, hj⟩⟩
    · simp only [tvDiffMatrix, Matrix.of_apply]
      have hne_i : i ≠ ⟨i.1 + 1, hi⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      constructor
      · intro h0
        by_cases h1 : p = (⟨i.1 + 1, hi⟩, j)
        · exact ⟨Sum.inl ⟨⟨i, hi⟩, j⟩, true, by simp [f, h1]⟩
        · by_cases h2 : p = (i, j)
          · exact ⟨Sum.inl ⟨⟨i, hi⟩, j⟩, false, by simp [f, h2]⟩
          · exact absurd (by simp [h1, h2]) h0
      · rintro ⟨e', b, hb⟩
        have he : e' = Sum.inl ⟨⟨i, hi⟩, j⟩ := by
          rcases e' with ⟨⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩⟩ <;> simpa [f] using congrArg Prod.fst hb
        subst he
        have hp : p = (f (Sum.inl ⟨⟨i, hi⟩, j⟩, b)).2 := (congrArg Prod.snd hb).symm
        cases b <;> simp [f, hp, hne_i]
    · simp only [tvDiffMatrix, Matrix.of_apply]
      have hne_j : j ≠ ⟨j.1 + 1, hj⟩ := fun h ↦ by
        have := congrArg Fin.val h; simp at this
      constructor
      · intro h0
        by_cases h1 : p = (i, ⟨j.1 + 1, hj⟩)
        · exact ⟨Sum.inr ⟨i, ⟨j, hj⟩⟩, true, by simp [f, h1]⟩
        · by_cases h2 : p = (i, j)
          · exact ⟨Sum.inr ⟨i, ⟨j, hj⟩⟩, false, by simp [f, h2]⟩
          · exact absurd (by simp [h1, h2]) h0
      · rintro ⟨e', b, hb⟩
        have he : e' = Sum.inr ⟨i, ⟨j, hj⟩⟩ := by
          rcases e' with ⟨⟨_, _⟩, _⟩ | ⟨_, ⟨_, _⟩⟩ <;> simpa [f] using congrArg Prod.fst hb
        subst he
        have hp : p = (f (Sum.inr ⟨i, ⟨j, hj⟩⟩, b)).2 := (congrArg Prod.snd hb).symm
        cases b <;> simp [f, hp, hne_j]
  rw [Matrix.nnz_def, hsup, Set.ncard_coe_finset, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

/-- Isotropic Rudin–Osher–Fatemi total variation `\sum_{i,j} \sqrt{(Δ_v u)^2 + (Δ_h u)^2}`. -/
def isotropicTV {m n : ℕ} (u : Fin m × Fin n → ℝ) : ℝ :=
  ∑ p : Fin m × Fin n,
    Real.sqrt ((if h : p.1.1 + 1 < m then u (⟨p.1.1 + 1, h⟩, p.2) - u p else 0) ^ 2 +
      (if h : p.2.1 + 1 < n then u (p.1, ⟨p.2.1 + 1, h⟩) - u p else 0) ^ 2)

/-- Anisotropic $\ell_1$ total variation `‖D u‖₁`. -/
def anisotropicTV {m n : ℕ} (u : Fin m × Fin n → ℝ) : ℝ :=
  ∑ e : TVEdge m n, |(tvDiffMatrix m n *ᵥ u) e|

@[simp, grind =] theorem anisotropicTV_def {m n : ℕ} (u : Fin m × Fin n → ℝ) :
    anisotropicTV u = ∑ e : TVEdge m n, |(tvDiffMatrix m n *ᵥ u) e| := rfl

/-- ROF isotropic denoising objective `½‖w - u‖₂² + ρ TV_iso(u)`. -/
def rofIsotropicObj {m n : ℕ} (w : Fin m × Fin n → ℝ) (ρ : ℝ)
    (u : Fin m × Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ p : Fin m × Fin n, (w p - u p) ^ 2 + ρ * isotropicTV u

/-- Anisotropic TV regularized objective `f(u) + ρ ‖D u‖₁`. -/
def denoiseAnisoObj {m n : ℕ} (f : (Fin m × Fin n → ℝ) → ℝ) (ρ : ℝ)
    (u : Fin m × Fin n → ℝ) : ℝ :=
  f u + ρ * anisotropicTV u

theorem denoiseAnisoObj_def {m n : ℕ} (f : (Fin m × Fin n → ℝ) → ℝ) (ρ : ℝ)
    (u : Fin m × Fin n → ℝ) :
    denoiseAnisoObj f ρ u = f u + ρ * anisotropicTV u := rfl

theorem anisotropicTV_nonneg {m n : ℕ} (u : Fin m × Fin n → ℝ) : 0 ≤ anisotropicTV u :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

private lemma sum_subtype_dite {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (g : ∀ a, P a → ℝ) :
    (∑ x : {a : α // P a}, g x.1 x.2) = ∑ a : α, if h : P a then g a h else 0 := by
  have hite : (∑ a : α, if h : P a then g a h else 0) =
      ∑ a ∈ Finset.univ.filter P, if h : P a then g a h else 0 := by
    calc (∑ a : α, if h : P a then g a h else 0)
        = ∑ a : α, if P a then (if h : P a then g a h else 0) else 0 :=
          Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> rfl
      _ = ∑ a ∈ Finset.univ.filter P, if h : P a then g a h else 0 :=
          (Finset.sum_filter _ _).symm
  rw [hite]
  refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
  · intro x₁ _ x₂ _ h; exact Subtype.ext h
  · intro a ha; exact ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩
  · intro x _; simp [x.2]

theorem anisotropicTV_le_sqrt_two_mul_isotropicTV {m n : ℕ} (u : Fin m × Fin n → ℝ) :
    anisotropicTV u ≤ Real.sqrt 2 * isotropicTV u := by
  let e : {p : Fin m × Fin n // p.1.1 + 1 < m} ⊕ {p : Fin m × Fin n // p.2.1 + 1 < n} ≃
      TVEdge m n :=
    { toFun := Sum.elim (fun ⟨⟨i, j⟩, hi⟩ ↦ Sum.inl ⟨⟨i, hi⟩, j⟩)
        (fun ⟨⟨i, j⟩, hj⟩ ↦ Sum.inr ⟨i, ⟨j, hj⟩⟩)
      invFun := Sum.elim (fun ⟨⟨i, hi⟩, j⟩ ↦ Sum.inl ⟨(i, j), hi⟩)
        (fun ⟨i, ⟨j, hj⟩⟩ ↦ Sum.inr ⟨(i, j), hj⟩)
      left_inv := fun z ↦ by rcases z with ⟨⟨i, j⟩, hi⟩ | ⟨⟨i, j⟩, hj⟩ <;> rfl
      right_inv := fun z ↦ by rcases z with ⟨⟨i, hi⟩, j⟩ | ⟨i, ⟨j, hj⟩⟩ <;> rfl }
  have h1 : anisotropicTV u =
      (∑ p : Fin m × Fin n, if h : p.1.1 + 1 < m then
          |u (⟨p.1.1 + 1, h⟩, p.2) - u p| else 0) +
        (∑ p : Fin m × Fin n, if h : p.2.1 + 1 < n then
          |u (p.1, ⟨p.2.1 + 1, h⟩) - u p| else 0) := by
    rw [anisotropicTV_def, ← Equiv.sum_comp e, Fintype.sum_sum_type]
    simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, tvDiffMatrix_mulVec_inl,
      tvDiffMatrix_mulVec_inr]
    rw [sum_subtype_dite (fun p : Fin m × Fin n ↦ p.1.1 + 1 < m)
      (fun p h ↦ |u (⟨p.1.1 + 1, h⟩, p.2) - u p|)]
    rw [sum_subtype_dite (fun p : Fin m × Fin n ↦ p.2.1 + 1 < n)
      (fun p h ↦ |u (p.1, ⟨p.2.1 + 1, h⟩) - u p|)]
  rw [h1, ← Finset.sum_add_distrib, isotropicTV, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  set a : ℝ := if h : p.1.1 + 1 < m then u (⟨p.1.1 + 1, h⟩, p.2) - u p else 0
  set b : ℝ := if h : p.2.1 + 1 < n then u (p.1, ⟨p.2.1 + 1, h⟩) - u p else 0
  have ha : |a| = if h : p.1.1 + 1 < m then |u (⟨p.1.1 + 1, h⟩, p.2) - u p| else 0 := by
    dsimp [a]; split_ifs <;> simp
  have hb : |b| = if h : p.2.1 + 1 < n then |u (p.1, ⟨p.2.1 + 1, h⟩) - u p| else 0 := by
    dsimp [b]; split_ifs <;> simp
  rw [← ha, ← hb]
  have hsq : (|a| + |b|) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (a ^ 2 + b ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt (by positivity)]
    have : 2 * (a ^ 2 + b ^ 2) - (|a| + |b|) ^ 2 = (|a| - |b|) ^ 2 := by
      rw [add_sq, sub_sq, sq_abs, sq_abs]; ring
    nlinarith [sq_nonneg (|a| - |b|)]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Connected-grid kernel theorem: for `1 ≤ m` and `1 ≤ n`, `D *ᵥ u = 0` iff `u` is constant. -/
theorem tvDiffMatrix_mulVec_eq_zero_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u : Fin m × Fin n → ℝ) :
    tvDiffMatrix m n *ᵥ u = 0 ↔ ∃ c : ℝ, u = fun _ ↦ c := by
  refine ⟨fun h ↦ ⟨u (⟨0, hm⟩, ⟨0, hn⟩), funext fun ⟨i, j⟩ ↦ ?_⟩, ?_⟩
  · have hrow : ∀ (a : ℕ) (ha : a < m) (b : ℕ) (hb : b < n),
        u (⟨a, ha⟩, ⟨b, hb⟩) = u (⟨0, hm⟩, ⟨b, hb⟩) := by
      intro a ha b hb
      induction a with
      | zero => rfl
      | succ k ih =>
        have hk : k < m := Nat.lt_of_succ_lt ha
        have hstep := congrFun h (Sum.inl ⟨⟨⟨k, hk⟩, ha⟩, ⟨b, hb⟩⟩)
        simp only [tvDiffMatrix_mulVec_inl, Pi.zero_apply, sub_eq_zero] at hstep
        exact hstep.trans (ih hk)
    have hcol : ∀ (b : ℕ) (hb : b < n),
        u (⟨0, hm⟩, ⟨b, hb⟩) = u (⟨0, hm⟩, ⟨0, hn⟩) := by
      intro b hb
      induction b with
      | zero => rfl
      | succ k ih =>
        have hk : k < n := Nat.lt_of_succ_lt hb
        have hstep := congrFun h (Sum.inr ⟨⟨0, hm⟩, ⟨⟨k, hk⟩, hb⟩⟩)
        simp only [tvDiffMatrix_mulVec_inr, Pi.zero_apply, sub_eq_zero] at hstep
        exact hstep.trans (ih hk)
    exact (hrow i.1 i.2 j.1 j.2).trans (hcol j.1 j.2)
  · rintro ⟨c, rfl⟩
    ext (⟨⟨i, hi⟩, j⟩ | ⟨i, ⟨j, hj⟩⟩) <;> simp

/-- `ker D = span {1}` and `rank D = m * n - 1` whenever `1 ≤ m, 1 ≤ n`. -/
theorem ker_tvDiffMatrix_eq_span_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    LinearMap.ker (tvDiffMatrix m n).mulVecLin = Submodule.span ℝ {(fun _ ↦ (1 : ℝ))} := by
  ext u
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, tvDiffMatrix_mulVec_eq_zero_iff hm hn,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by subst hc; ext _; simp⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc]; ext _; simp⟩⟩

theorem finrank_range_tvDiffMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (tvDiffMatrix m n).rank = m * n - 1 := by
  have hker : Module.finrank ℝ (LinearMap.ker (tvDiffMatrix m n).mulVecLin) = 1 := by
    rw [ker_tvDiffMatrix_eq_span_one hm hn, finrank_span_singleton]
    intro h0; exact one_ne_zero (congrFun h0 (⟨0, hm⟩, ⟨0, hn⟩))
  have hsum := LinearMap.finrank_range_add_finrank_ker (tvDiffMatrix m n).mulVecLin
  rw [hker, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hsum
  change Module.finrank ℝ (LinearMap.range (tvDiffMatrix m n).mulVecLin) = m * n - 1
  omega

/-- Row-redundancy witness for `2 ≤ m, 2 ≤ n`: the four edges around pixel `(0, 0)` satisfy a
nontrivial zero linear combination, so `D` does not have full row rank. -/
theorem tvDiffMatrix_cycle_linearDependent {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ¬ (tvDiffMatrix m n).HasFullRowRank := by
  rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]
  intro hinj
  let e_v0 : TVEdge m n := Sum.inl ⟨⟨⟨0, by omega⟩, by dsimp; omega⟩, ⟨0, by omega⟩⟩
  let e_v1 : TVEdge m n := Sum.inl ⟨⟨⟨0, by omega⟩, by dsimp; omega⟩, ⟨1, by omega⟩⟩
  let e_h0 : TVEdge m n := Sum.inr ⟨⟨0, by omega⟩, ⟨⟨0, by omega⟩, by dsimp; omega⟩⟩
  let e_h1 : TVEdge m n := Sum.inr ⟨⟨1, by omega⟩, ⟨⟨0, by omega⟩, by dsimp; omega⟩⟩
  let c : TVEdge m n → ℝ :=
    Pi.single e_v0 1 + Pi.single e_h1 1 - Pi.single e_v1 1 - Pi.single e_h0 1
  have hc0 : (tvDiffMatrix m n)ᵀ *ᵥ c = 0 := by
    ext p
    have hmul : ∀ e : TVEdge m n,
        ((tvDiffMatrix m n)ᵀ *ᵥ Pi.single e (1 : ℝ)) p = tvDiffMatrix m n e p := fun e ↦ by
      rw [Matrix.mulVec_transpose]
      simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    simp only [c, Matrix.mulVec_sub, Matrix.mulVec_add, Pi.sub_apply, Pi.add_apply, hmul,
      Pi.zero_apply]
    simp only [e_v0, e_v1, e_h0, e_h1, tvDiffMatrix, Matrix.of_apply]
    rcases p with ⟨i, j⟩
    by_cases hi0 : i = ⟨0, by omega⟩ <;> by_cases hi1 : i = ⟨1, by omega⟩ <;>
      by_cases hj0 : j = ⟨0, by omega⟩ <;> by_cases hj1 : j = ⟨1, by omega⟩ <;>
      simp [hi0, hi1, hj0, hj1]
  have hcz : c = 0 := hinj (hc0.trans (Matrix.mulVec_zero _).symm)
  have he : c e_v0 = 1 := by
    have hne1 : e_v0 ≠ e_h1 := by simp [e_v0, e_h1]
    have hne2 : e_v0 ≠ e_v1 := fun h ↦ by
      have := congrArg (fun x ↦ match x with | Sum.inl y => y.2.1 | Sum.inr _ => 0) h
      simp [e_v0, e_v1] at this
    have hne3 : e_v0 ≠ e_h0 := by simp [e_v0, e_h0]
    simp [c, hne1, hne2, hne3]
  exact one_ne_zero (he.symm.trans (congrFun hcz e_v0))

end TVDifferenceMatrix

/-! ### 2. Augmented Matrix `V`, Normal Equations `Vᵀ V`, Sparsity, and Bandwidth -/

section AugmentedMatrixAndBandwidth

/-- Augmented full-rank matrix `V` obtained by appending row `(0, ..., 0, 1)` to `D`. -/
def tvAugMatrix (m n : ℕ) : Matrix (TVEdge m n ⊕ Unit) (Fin m × Fin n) ℝ :=
  Matrix.of fun r p ↦ match r with
    | Sum.inl e => tvDiffMatrix m n e p
    | Sum.inr () => if h : 0 < m ∧ 0 < n then
        if p = (⟨m - 1, Nat.sub_lt h.1 Nat.one_pos⟩, ⟨n - 1, Nat.sub_lt h.2 Nat.one_pos⟩)
        then 1 else 0
      else 0

theorem tvAugMatrix_def (m n : ℕ) :
    tvAugMatrix m n = Matrix.of fun r p ↦ match r with
      | Sum.inl e => tvDiffMatrix m n e p
      | Sum.inr () => if h : 0 < m ∧ 0 < n then
          if p = (⟨m - 1, Nat.sub_lt h.1 Nat.one_pos⟩, ⟨n - 1, Nat.sub_lt h.2 Nat.one_pos⟩)
          then 1 else 0
        else 0 := rfl

@[simp, grind =] theorem tvAugMatrix_mulVec_inl {m n : ℕ} (e : TVEdge m n)
    (u : Fin m × Fin n → ℝ) :
    (tvAugMatrix m n *ᵥ u) (Sum.inl e) = (tvDiffMatrix m n *ᵥ u) e := rfl

@[simp, grind =] theorem tvAugMatrix_mulVec_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u : Fin m × Fin n → ℝ) :
    (tvAugMatrix m n *ᵥ u) (Sum.inr ()) =
      u (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  have hpos : 0 < m ∧ 0 < n := ⟨hm, hn⟩
  let pLast : Fin m × Fin n :=
    (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
  simp only [mulVec, dotProduct]
  refine (Finset.sum_eq_single pLast ?_ ?_).trans ?_
  · intro p _ hp
    rw [tvAugMatrix, Matrix.of_apply]
    split_ifs; simp [hp] at *
  · intro h; exact absurd (Finset.mem_univ _) h
  · by_cases h1 : 0 < m ∧ 0 < n
    · simp [tvAugMatrix, h1, pLast]
    · exact absurd hpos h1

theorem tvAugMatrix_mulVec_one {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tvAugMatrix m n *ᵥ (fun _ ↦ (1 : ℝ)) = Pi.single (Sum.inr ()) 1 := by
  ext (e | ⟨⟩)
  · rw [tvAugMatrix_mulVec_inl]
    rcases e with ⟨⟨i, hi⟩, j⟩ | ⟨i, ⟨j, hj⟩⟩ <;> simp
  · rw [tvAugMatrix_mulVec_inr hm hn]; simp

/-- Full column rank of `V` for `1 ≤ m, 1 ≤ n`: `V *ᵥ u = 0 → u = 0`. -/
theorem tvAugMatrix_mulVec_injective {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Function.Injective (tvAugMatrix m n).mulVecLin := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hD : tvDiffMatrix m n *ᵥ u = 0 := by ext e; exact congrFun hu (Sum.inl e)
  obtain ⟨c, rfl⟩ := (tvDiffMatrix_mulVec_eq_zero_iff hm hn u).mp hD
  have hc : c = 0 := by
    have hlast := congrFun hu (Sum.inr ())
    rwa [Matrix.mulVecLin_apply, tvAugMatrix_mulVec_inr hm hn, Pi.zero_apply] at hlast
  subst hc; rfl

theorem tvAugMatrix_rank {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (tvAugMatrix m n).rank = m * n := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (tvAugMatrix m n).mulVecLin
  have hker : Module.finrank ℝ (LinearMap.ker (tvAugMatrix m n).mulVecLin) = 0 := by
    rw [LinearMap.ker_eq_bot.mpr (tvAugMatrix_mulVec_injective hm hn)]; simp
  rw [hker, add_zero, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hsum
  exact hsum

/-- Normal-equations matrix `Vᵀ * V` is symmetric positive definite whenever `1 ≤ m, 1 ≤ n`. -/
theorem posDef_tvAugMatrix_normal {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((tvAugMatrix m n)ᵀ * tvAugMatrix m n).PosDef := by
  refine (Matrix.posDef_iff_dotProduct_mulVec).2 ⟨?_, fun u hu ↦ ?_⟩
  · ext p q; simp [Matrix.mul_apply, mul_comm]
  · have hquad : star u ⬝ᵥ (((tvAugMatrix m n)ᵀ * tvAugMatrix m n) *ᵥ u) =
        (tvAugMatrix m n *ᵥ u) ⬝ᵥ (tvAugMatrix m n *ᵥ u) := by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hquad]
    have hne : tvAugMatrix m n *ᵥ u ≠ 0 := fun h ↦
      hu ((tvAugMatrix_mulVec_injective hm hn) (by simpa using h))
    obtain ⟨r, hr⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨r, Finset.mem_univ r, mul_self_pos.mpr hr⟩

/-- Grid adjacency predicate between distinct pixels. -/
def gridAdj {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  (p.1.1 + 1 = q.1.1 ∧ p.2 = q.2) ∨ (q.1.1 + 1 = p.1.1 ∧ p.2 = q.2) ∨
    (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.1 = q.1 ∧ q.2.1 + 1 = p.2.1)

private lemma gridAdj_ne {m n : ℕ} {p q : Fin m × Fin n} (h : gridAdj p q) : p ≠ q := by
  intro hpq; subst hpq; rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

private lemma tvDiffMatrix_inl_mul_eq_ite {m n : ℕ} {p q : Fin m × Fin n} (hpq : p ≠ q)
    (i : Fin m) (hi : i.1 + 1 < m) (j : Fin n) :
    tvDiffMatrix m n (Sum.inl ⟨⟨i, hi⟩, j⟩) p *
        tvDiffMatrix m n (Sum.inl ⟨⟨i, hi⟩, j⟩) q =
      by classical exact
        if (p = (⟨i.1 + 1, hi⟩, j) ∧ q = (i, j)) ∨ (p = (i, j) ∧ q = (⟨i.1 + 1, hi⟩, j))
        then -1 else 0 := by
  classical
  have hne_i : i ≠ ⟨i.1 + 1, hi⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this
  dsimp only [tvDiffMatrix, Matrix.of_apply]
  by_cases hp1 : p = (⟨i.1 + 1, hi⟩, j)
  · subst hp1
    by_cases hq : q = (i, j)
    · simp [hq, hne_i]
    · simp [hq, hne_i.symm, hpq.symm]
  · by_cases hp2 : p = (i, j)
    · subst hp2
      by_cases hq : q = (⟨i.1 + 1, hi⟩, j)
      · simp [hq, hne_i]
      · simp [hq, hpq.symm]
    · simp [hp1, hp2]

private lemma tvDiffMatrix_inr_mul_eq_ite {m n : ℕ} {p q : Fin m × Fin n} (hpq : p ≠ q)
    (i : Fin m) (j : Fin n) (hj : j.1 + 1 < n) :
    tvDiffMatrix m n (Sum.inr ⟨i, ⟨j, hj⟩⟩) p *
        tvDiffMatrix m n (Sum.inr ⟨i, ⟨j, hj⟩⟩) q =
      by classical exact
        if (p = (i, ⟨j.1 + 1, hj⟩) ∧ q = (i, j)) ∨ (p = (i, j) ∧ q = (i, ⟨j.1 + 1, hj⟩))
        then -1 else 0 := by
  classical
  have hne_j : j ≠ ⟨j.1 + 1, hj⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this
  dsimp only [tvDiffMatrix, Matrix.of_apply]
  by_cases hp1 : p = (i, ⟨j.1 + 1, hj⟩)
  · subst hp1
    by_cases hq : q = (i, j)
    · simp [hq, hne_j]
    · simp [hq, hne_j.symm, hpq.symm]
  · by_cases hp2 : p = (i, j)
    · subst hp2
      by_cases hq : q = (i, ⟨j.1 + 1, hj⟩)
      · simp [hq, hne_j]
      · simp [hq, hpq.symm]
    · simp [hp1, hp2]

/-- Exact off-diagonal structure of `Vᵀ V`: `(Vᵀ V)_{pq} = -1` if `p, q` are grid neighbors, and
`0` otherwise. -/
theorem tvAugMatrix_normal_apply_of_ne {m n : ℕ} {p q : Fin m × Fin n} (hpq : p ≠ q) :
    ((tvAugMatrix m n)ᵀ * tvAugMatrix m n) p q =
      by classical exact if gridAdj p q then -1 else 0 := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
  dsimp only [tvAugMatrix, Matrix.of_apply]
  have hunit : (if h : 0 < m ∧ 0 < n then
      if p = (⟨m - 1, Nat.sub_lt h.1 Nat.one_pos⟩, ⟨n - 1, Nat.sub_lt h.2 Nat.one_pos⟩)
      then (1 : ℝ) else 0 else 0) *
      (if h : 0 < m ∧ 0 < n then
      if q = (⟨m - 1, Nat.sub_lt h.1 Nat.one_pos⟩, ⟨n - 1, Nat.sub_lt h.2 Nat.one_pos⟩)
      then 1 else 0 else 0) = 0 := by
    by_cases h1 : 0 < m ∧ 0 < n
    · simp only [h1]
      let pLast : Fin m × Fin n :=
        (⟨m - 1, Nat.sub_lt h1.1 Nat.one_pos⟩, ⟨n - 1, Nat.sub_lt h1.2 Nat.one_pos⟩)
      by_cases h2 : p = pLast
      · by_cases h3 : q = pLast
        · exact absurd (h2.trans h3.symm) hpq
        · simp [pLast, h3]
      · simp [pLast, h2]
    · simp [h1]
  rw [hunit, add_zero]
  have heq : ∑ e : TVEdge m n, tvDiffMatrix m n e p * tvDiffMatrix m n e q =
      (∑ e : {i : Fin m // i.1 + 1 < m} × Fin n,
        tvDiffMatrix m n (Sum.inl e) p * tvDiffMatrix m n (Sum.inl e) q) +
      (∑ e : Fin m × {j : Fin n // j.1 + 1 < n},
        tvDiffMatrix m n (Sum.inr e) p * tvDiffMatrix m n (Sum.inr e) q) :=
    Fintype.sum_sum_type _
  rw [heq]
  have hinl : ∑ e : {i : Fin m // i.1 + 1 < m} × Fin n,
      tvDiffMatrix m n (Sum.inl e) p * tvDiffMatrix m n (Sum.inl e) q =
      if (p.1.1 + 1 = q.1.1 ∧ p.2 = q.2) ∨ (q.1.1 + 1 = p.1.1 ∧ p.2 = q.2) then -1 else 0 := by
    rw [Finset.sum_congr rfl fun e _ ↦ tvDiffMatrix_inl_mul_eq_ite hpq e.1.1 e.1.2 e.2]
    by_cases h1 : p.1.1 + 1 = q.1.1 ∧ p.2 = q.2
    · rw [ite_eq_left_iff.mpr fun hm ↦ absurd (Or.inl h1) hm]
      have hq2 : p.1.1 + 1 < m := by omega
      let e₀ : {i : Fin m // i.1 + 1 < m} × Fin n := (⟨p.1, hq2⟩, p.2)
      rw [Finset.sum_eq_single e₀]
      · have hpe : p ≠ (⟨p.1.1 + 1, hq2⟩, p.2) := fun h ↦ by
          have := congrArg (fun x : Fin m × Fin n ↦ x.1.1) h; simp at this
        have hqe : q = (⟨p.1.1 + 1, hq2⟩, p.2) := Prod.ext (Fin.ext h1.1.symm) h1.2.symm
        simp [e₀, hqe, hpe]
      · rintro ⟨⟨i, hi⟩, j⟩ _ hne
        split_ifs with h
        · exfalso; rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · have h1x := congrArg (fun x : Fin m × Fin n ↦ x.1.1) hp
            have h2x := congrArg (fun x : Fin m × Fin n ↦ x.1.1) hq
            simp only at h1x h2x; omega
          · exact hne (Prod.ext (Subtype.ext (congrArg Prod.fst hp).symm)
              (congrArg Prod.snd hp).symm)
        · rfl
      · simp
    · by_cases h2 : q.1.1 + 1 = p.1.1 ∧ p.2 = q.2
      · rw [ite_eq_left_iff.mpr fun hm ↦ absurd (Or.inr h2) hm]
        have hp2 : q.1.1 + 1 < m := by omega
        let e₀ : {i : Fin m // i.1 + 1 < m} × Fin n := (⟨q.1, hp2⟩, q.2)
        rw [Finset.sum_eq_single e₀]
        · have hpe : p = (⟨q.1.1 + 1, hp2⟩, q.2) := Prod.ext (Fin.ext h2.1.symm) h2.2
          have hqe : q ≠ (⟨q.1.1 + 1, hp2⟩, q.2) := fun h ↦ by
            have := congrArg (fun x : Fin m × Fin n ↦ x.1.1) h; simp at this
          simp [e₀, hpe, hqe]
        · rintro ⟨⟨i, hi⟩, j⟩ _ hne
          split_ifs with h
          · exfalso; rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
            · exact hne (Prod.ext (Subtype.ext (congrArg Prod.fst hq).symm)
                (congrArg Prod.snd hq).symm)
            · have h1x := congrArg (fun x : Fin m × Fin n ↦ x.1.1) hp
              have h2x := congrArg (fun x : Fin m × Fin n ↦ x.1.1) hq
              simp only at h1x h2x; omega
          · rfl
        · simp
      · have hnone : ¬((p.1.1 + 1 = q.1.1 ∧ p.2 = q.2) ∨ (q.1.1 + 1 = p.1.1 ∧ p.2 = q.2)) :=
          not_or.mpr ⟨h1, h2⟩
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnone]
        refine Finset.sum_eq_zero fun ⟨⟨i, hi⟩, j⟩ _ ↦ ?_
        split_ifs with h
        · exfalso; rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · have h1x := congrArg (fun x : Fin m × Fin n ↦ x.1.1) hp
            have h2x := congrArg (fun x : Fin m × Fin n ↦ x.1.1) hq
            simp only at h1x h2x; exact h2 ⟨by omega, by rw [hp, hq]⟩
          · have h1x := congrArg (fun x : Fin m × Fin n ↦ x.1.1) hp
            have h2x := congrArg (fun x : Fin m × Fin n ↦ x.1.1) hq
            simp only at h1x h2x; exact h1 ⟨by omega, by rw [hp, hq]⟩
        · rfl
  have hinr : ∑ e : Fin m × {j : Fin n // j.1 + 1 < n},
      tvDiffMatrix m n (Sum.inr e) p * tvDiffMatrix m n (Sum.inr e) q =
      if (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.1 = q.1 ∧ q.2.1 + 1 = p.2.1) then -1 else 0 := by
    rw [Finset.sum_congr rfl fun e _ ↦ tvDiffMatrix_inr_mul_eq_ite hpq e.1 e.2.1 e.2.2]
    by_cases h1 : p.1 = q.1 ∧ p.2.1 + 1 = q.2.1
    · rw [ite_eq_left_iff.mpr fun hm ↦ absurd (Or.inl h1) hm]
      have hq2 : p.2.1 + 1 < n := by omega
      let e₀ : Fin m × {j : Fin n // j.1 + 1 < n} := (p.1, ⟨p.2, hq2⟩)
      rw [Finset.sum_eq_single e₀]
      · have hpe : p ≠ (p.1, ⟨p.2.1 + 1, hq2⟩) := fun h ↦ by
          have := congrArg (fun x : Fin m × Fin n ↦ x.2.1) h; simp at this
        have hqe : q = (p.1, ⟨p.2.1 + 1, hq2⟩) := Prod.ext h1.1.symm (Fin.ext h1.2.symm)
        simp [e₀, hqe, hpe]
      · rintro ⟨i, ⟨j, hj⟩⟩ _ hne
        split_ifs with h
        · exfalso; rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · have h1y := congrArg (fun x : Fin m × Fin n ↦ x.2.1) hp
            have h2y := congrArg (fun x : Fin m × Fin n ↦ x.2.1) hq
            simp only at h1y h2y; omega
          · exact hne (Prod.ext (congrArg Prod.fst hp).symm
              (Subtype.ext (congrArg Prod.snd hp).symm))
        · rfl
      · simp
    · by_cases h2 : p.1 = q.1 ∧ q.2.1 + 1 = p.2.1
      · rw [ite_eq_left_iff.mpr fun hm ↦ absurd (Or.inr h2) hm]
        have hp2 : q.2.1 + 1 < n := by omega
        let e₀ : Fin m × {j : Fin n // j.1 + 1 < n} := (q.1, ⟨q.2, hp2⟩)
        rw [Finset.sum_eq_single e₀]
        · have hpe : p = (q.1, ⟨q.2.1 + 1, hp2⟩) := Prod.ext h2.1 (Fin.ext h2.2.symm)
          have hqe : q ≠ (q.1, ⟨q.2.1 + 1, hp2⟩) := fun h ↦ by
            have := congrArg (fun x : Fin m × Fin n ↦ x.2.1) h; simp at this
          simp [e₀, hpe, hqe]
        · rintro ⟨i, ⟨j, hj⟩⟩ _ hne
          split_ifs with h
          · exfalso; rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
            · exact hne (Prod.ext (congrArg Prod.fst hq).symm
                (Subtype.ext (congrArg Prod.snd hq).symm))
            · have h1y := congrArg (fun x : Fin m × Fin n ↦ x.2.1) hp
              have h2y := congrArg (fun x : Fin m × Fin n ↦ x.2.1) hq
              simp only at h1y h2y; omega
          · rfl
        · simp
      · have hnone : ¬((p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.1 = q.1 ∧ q.2.1 + 1 = p.2.1)) :=
          not_or.mpr ⟨h1, h2⟩
        rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm hnone]
        refine Finset.sum_eq_zero fun ⟨i, ⟨j, hj⟩⟩ _ ↦ ?_
        split_ifs with h
        · exfalso; rcases h with ⟨hp, hq⟩ | ⟨hp, hq⟩
          · have h1y := congrArg (fun x : Fin m × Fin n ↦ x.2.1) hp
            have h2y := congrArg (fun x : Fin m × Fin n ↦ x.2.1) hq
            simp only at h1y h2y; exact h2 ⟨by rw [hp, hq], by omega⟩
          · have h1y := congrArg (fun x : Fin m × Fin n ↦ x.2.1) hp
            have h2y := congrArg (fun x : Fin m × Fin n ↦ x.2.1) hq
            simp only at h1y h2y; exact h1 ⟨by rw [hp, hq], by omega⟩
        · rfl
  rw [hinl, hinr]
  by_cases ha : (p.1.1 + 1 = q.1.1 ∧ p.2 = q.2) ∨ (q.1.1 + 1 = p.1.1 ∧ p.2 = q.2)
  · have hb : ¬((p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.1 = q.1 ∧ q.2.1 + 1 = p.2.1)) := by
      rintro (⟨h, _⟩ | ⟨h, _⟩) <;> rcases ha with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;> omega
    have hga : gridAdj p q := by
      rcases ha with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    simp [ha, hb, hga]
  · by_cases hb : (p.1 = q.1 ∧ p.2.1 + 1 = q.2.1) ∨ (p.1 = q.1 ∧ q.2.1 + 1 = p.2.1)
    · have hga : gridAdj p q := by
        rcases hb with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      simp [ha, hb, hga]
    · have hga : ¬ gridAdj p q := by
        rintro (h | h | h | h)
        · exact ha (Or.inl h)
        · exact ha (Or.inr h)
        · exact hb (Or.inl h)
        · exact hb (Or.inr h)
      simp [ha, hb, hga]

/-- Exact sparsity bound `nnz(Vᵀ V) ≤ 5 * m * n - 2 * m - 2 * n` for `1 ≤ m, 1 ≤ n`. -/
theorem nnz_tvAugMatrix_normal_le {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((tvAugMatrix m n)ᵀ * tvAugMatrix m n).nnz ≤ 5 * m * n - 2 * m - 2 * n := by
  classical
  let Dset : Finset ((Fin m × Fin n) × (Fin m × Fin n)) :=
    Finset.univ.image fun p : Fin m × Fin n ↦ (p, p)
  let Aset : Finset ((Fin m × Fin n) × (Fin m × Fin n)) :=
    (Finset.univ : Finset (TVEdge m n × Bool)).image fun ⟨e, b⟩ ↦
      match e with
      | Sum.inl ⟨⟨i, hi⟩, j⟩ =>
          if b then ((i, j), (⟨i.1 + 1, hi⟩, j)) else ((⟨i.1 + 1, hi⟩, j), (i, j))
      | Sum.inr ⟨i, ⟨j, hj⟩⟩ =>
          if b then ((i, j), (i, ⟨j.1 + 1, hj⟩)) else ((i, ⟨j.1 + 1, hj⟩), (i, j))
  have hsub : ((tvAugMatrix m n)ᵀ * tvAugMatrix m n).supportPattern ⊆
      ((Dset ∪ Aset : Finset _) : Set _) := by
    rintro ⟨p, q⟩ hpq
    simp only [Matrix.mem_supportPattern_iff, Finset.coe_union, Set.mem_union, Finset.mem_coe]
      at hpq ⊢
    by_cases heq : p = q
    · subst heq; exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ p))
    · rw [tvAugMatrix_normal_apply_of_ne heq] at hpq
      have hga : gridAdj p q := by
        by_contra h; exact hpq (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)
      refine Or.inr (Finset.mem_image.mpr ?_)
      rcases hga with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi : p.1.1 + 1 < m := h1 ▸ q.1.2
        exact ⟨(Sum.inl ⟨⟨p.1, hi⟩, p.2⟩, true), Finset.mem_univ _,
          Prod.ext rfl (Prod.ext (Fin.ext h1) h2)⟩
      · have hi : q.1.1 + 1 < m := h1 ▸ p.1.2
        exact ⟨(Sum.inl ⟨⟨q.1, hi⟩, q.2⟩, false), Finset.mem_univ _,
          Prod.ext (Prod.ext (Fin.ext h1) h2.symm) rfl⟩
      · have hj : p.2.1 + 1 < n := h2 ▸ q.2.2
        exact ⟨(Sum.inr ⟨p.1, ⟨p.2, hj⟩⟩, true), Finset.mem_univ _,
          Prod.ext rfl (Prod.ext h1 (Fin.ext h2))⟩
      · have hj : q.2.1 + 1 < n := h2 ▸ p.2.2
        exact ⟨(Sum.inr ⟨q.1, ⟨q.2, hj⟩⟩, false), Finset.mem_univ _,
          Prod.ext (Prod.ext h1.symm (Fin.ext h2)) rfl⟩
  rw [Matrix.nnz_def]
  have hD : Dset.card ≤ m * n := Finset.card_image_le.trans (by simp)
  have hA : Aset.card ≤ 2 * Fintype.card (TVEdge m n) :=
    Finset.card_image_le.trans (by simp [Fintype.card_prod, mul_comm])
  have hsum_le : 2 * m + 2 * n ≤ 5 * m * n := by nlinarith
  have hmn : m + n ≤ 2 * m * n := by nlinarith
  calc (((tvAugMatrix m n)ᵀ * tvAugMatrix m n).supportPattern).ncard
      ≤ ((Dset ∪ Aset : Finset _).card) := by
        rw [← Set.ncard_coe_finset (Dset ∪ Aset)]
        exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ ≤ Dset.card + Aset.card := Finset.card_union_le _ _
    _ ≤ m * n + 2 * Fintype.card (TVEdge m n) := Nat.add_le_add hD hA
    _ = 5 * m * n - 2 * m - 2 * n := by
        rw [card_tvEdge hm hn, Nat.sub_sub, Nat.sub_sub]; zify [hsum_le, hmn]; ring

/-- Row-major linear indexing `(i, j) ↦ i * n + j` on `Fin m × Fin n`. -/
def rowMajorEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.1.1 * n + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
  invFun k := (⟨k.1 / n, Nat.div_lt_of_lt_mul (by linarith [k.2])⟩,
    ⟨k.1 % n, Nat.mod_lt k.1 (Nat.pos_of_ne_zero fun hn ↦ by
      have hk : k.1 < m * n := k.2
      have hmul : m * n = 0 := by simp [hn]
      omega)⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by subst h; exact j.elim0
    ext
    · change (i.1 * n + j.1) / n = i.1
      rw [mul_comm i.1 n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.2, add_zero]
    · change (i.1 * n + j.1) % n = j.1
      rw [mul_comm i.1 n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  right_inv k := by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
      have hk : k.1 < m * n := k.2
      have hmul : m * n = 0 := by simp [h]
      omega
    ext; change (k.1 / n) * n + k.1 % n = k.1
    rw [mul_comm, Nat.div_add_mod]

/-- Column-major linear indexing `(i, j) ↦ j * m + i` on `Fin m × Fin n`. -/
def colMajorEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := ⟨p.2.1 * m + p.1.1, by nlinarith [p.1.2, p.2.2]⟩
  invFun k := (⟨k.1 % m, Nat.mod_lt k.1 (Nat.pos_of_ne_zero fun hm ↦ by
      have hk : k.1 < m * n := k.2
      have hmul : m * n = 0 := by simp [hm]
      omega)⟩,
    ⟨k.1 / m, Nat.div_lt_of_lt_mul k.2⟩)
  left_inv := fun ⟨i, j⟩ ↦ by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by subst h; exact i.elim0
    ext
    · change (j.1 * m + i.1) % m = i.1
      rw [mul_comm j.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
    · change (j.1 * m + i.1) / m = j.1
      rw [mul_comm j.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt i.2, add_zero]
  right_inv k := by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ by
      have hk : k.1 < m * n := k.2
      have hmul : m * n = 0 := by simp [h]
      omega
    ext; change (k.1 / m) * m + k.1 % m = k.1
    rw [mul_comm, Nat.div_add_mod]

/-- Bandwidth-minimizing linear ordering: row-major if `n ≤ m`, column-major if `m < n`. -/
def optimalGridEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) :=
  if n ≤ m then rowMajorEquiv m n else colMajorEquiv m n

/-- Normal matrix `Vᵀ V` reindexed under `optimalGridEquiv m n`. -/
def reindexedNormalMatrix (m n : ℕ) : Matrix (Fin (m * n)) (Fin (m * n)) ℝ :=
  ((tvAugMatrix m n)ᵀ * tvAugMatrix m n).submatrix
    (optimalGridEquiv m n).symm (optimalGridEquiv m n).symm

/-- **Bandwidth `min m n` of `Vᵀ V`** under row- or column-major pixel ordering. -/
theorem hasBandwidth_reindexedNormalMatrix (m n : ℕ) :
    (reindexedNormalMatrix m n).HasBandwidth (min m n) := by
  classical
  rw [Matrix.hasBandwidth_iff]
  intro a b hab
  set p := (optimalGridEquiv m n).symm a
  set q := (optimalGridEquiv m n).symm b
  have ha : a = optimalGridEquiv m n p := by simp [p]
  have hb : b = optimalGridEquiv m n q := by simp [q]
  rw [ha, hb]
  by_cases hpq : p = q
  · rw [hpq]; simp
  · have hne : ((tvAugMatrix m n)ᵀ * tvAugMatrix m n) p q ≠ 0 := by
      simpa [reindexedNormalMatrix] using hab
    rw [tvAugMatrix_normal_apply_of_ne hpq] at hne
    have hga : gridAdj p q := by
      by_contra h; exact hne (ite_eq_right_iff.mpr fun h' ↦ absurd h' h)
    by_cases hnm : n ≤ m
    · simp only [optimalGridEquiv, hnm, ↓reduceIte, Nat.min_eq_right hnm]
      change (((p.1.1 * n + p.2.1 : ℕ) : ℤ) - ((q.1.1 * n + q.2.1 : ℕ) : ℤ)).natAbs ≤ n
      rcases hga with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hsub : ((p.1.1 * n + p.2.1 : ℕ) : ℤ) - ((q.1.1 * n + q.2.1 : ℕ) : ℤ) =
            -(n : ℤ) := by rw [← h1, h2]; push_cast; ring
        rw [hsub, Int.natAbs_neg]; exact le_rfl
      · have hsub : ((p.1.1 * n + p.2.1 : ℕ) : ℤ) - ((q.1.1 * n + q.2.1 : ℕ) : ℤ) =
            (n : ℤ) := by rw [← h1, h2]; push_cast; ring
        rw [hsub]; exact le_rfl
      · have hn1 : 1 ≤ n := by omega
        have hsub : ((p.1.1 * n + p.2.1 : ℕ) : ℤ) - ((q.1.1 * n + q.2.1 : ℕ) : ℤ) = -1 := by
          rw [h1, ← h2]; push_cast; ring
        rw [hsub]; simpa using hn1
      · have hn1 : 1 ≤ n := by omega
        have hsub : ((p.1.1 * n + p.2.1 : ℕ) : ℤ) - ((q.1.1 * n + q.2.1 : ℕ) : ℤ) = 1 := by
          rw [h1, ← h2]; push_cast; ring
        rw [hsub]; simpa using hn1
    · have hmn : m ≤ n := le_of_not_ge hnm
      simp only [optimalGridEquiv, hnm, ↓reduceIte, Nat.min_eq_left hmn]
      change (((p.2.1 * m + p.1.1 : ℕ) : ℤ) - ((q.2.1 * m + q.1.1 : ℕ) : ℤ)).natAbs ≤ m
      rcases hga with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hm1 : 1 ≤ m := by omega
        have hsub : ((p.2.1 * m + p.1.1 : ℕ) : ℤ) - ((q.2.1 * m + q.1.1 : ℕ) : ℤ) = -1 := by
          rw [← h1, h2]; push_cast; ring
        rw [hsub]; simpa using hm1
      · have hm1 : 1 ≤ m := by omega
        have hsub : ((p.2.1 * m + p.1.1 : ℕ) : ℤ) - ((q.2.1 * m + q.1.1 : ℕ) : ℤ) = 1 := by
          rw [← h1, h2]; push_cast; ring
        rw [hsub]; simpa using hm1
      · have hsub : ((p.2.1 * m + p.1.1 : ℕ) : ℤ) - ((q.2.1 * m + q.1.1 : ℕ) : ℤ) =
            -(m : ℤ) := by rw [h1, ← h2]; push_cast; ring
        rw [hsub, Int.natAbs_neg]; exact le_rfl
      · have hsub : ((p.2.1 * m + p.1.1 : ℕ) : ℤ) - ((q.2.1 * m + q.1.1 : ℕ) : ℤ) =
            (m : ℤ) := by rw [h1, ← h2]; push_cast; ring
        rw [hsub]; exact le_rfl

end AugmentedMatrixAndBandwidth

/-! ### 3. Pseudoinverse `B = (Vᵀ V)⁻¹ Vᵀ`, Lasso Equivalence, `ρ_max`, and Path ODE -/

section PseudoinverseAndLassoODE

/-- Left inverse `B = (Vᵀ V)⁻¹ Vᵀ` mapping augmented differences back to images `u = B x`. -/
def tvPseudoinv (m n : ℕ) : Matrix (Fin m × Fin n) (TVEdge m n ⊕ Unit) ℝ :=
  ((tvAugMatrix m n)ᵀ * tvAugMatrix m n)⁻¹ * (tvAugMatrix m n)ᵀ

theorem tvPseudoinv_def (m n : ℕ) :
    tvPseudoinv m n = ((tvAugMatrix m n)ᵀ * tvAugMatrix m n)⁻¹ * (tvAugMatrix m n)ᵀ := rfl

/-- `B * V = I`, so `B *ᵥ (V *ᵥ u) = u` for all images `u`. -/
theorem tvPseudoinv_mul_tvAugMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tvPseudoinv m n * tvAugMatrix m n = 1 := by
  rw [tvPseudoinv, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (posDef_tvAugMatrix_normal hm hn).isUnit)

theorem tvPseudoinv_mulVec_tvAugMatrix {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (u : Fin m × Fin n → ℝ) : tvPseudoinv m n *ᵥ (tvAugMatrix m n *ᵥ u) = u := by
  rw [Matrix.mulVec_mulVec, tvPseudoinv_mul_tvAugMatrix hm hn, Matrix.one_mulVec]

/-- Last column of `B` is the all-ones constant vector (`B *ᵥ e_last = 1`). -/
theorem tvPseudoinv_mulVec_single_inr {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    tvPseudoinv m n *ᵥ Pi.single (Sum.inr ()) (1 : ℝ) = fun _ ↦ 1 := by
  rw [← tvAugMatrix_mulVec_one hm hn, tvPseudoinv_mulVec_tvAugMatrix hm hn]

/-- **Subspace-constrained Lasso reparameterization equivalence**:
minimizing `f(u) + ρ‖Du‖₁` over `u` is equivalent to minimizing `f(Bx) + ρ‖x_-‖₁` over
`x ∈ range V.mulVecLin`. -/
theorem denoiseAnisoObj_isMinOn_iff_tvLassoObj_range {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (f : (Fin m × Fin n → ℝ) → ℝ) (ρ : ℝ) (u : Fin m × Fin n → ℝ) :
    IsMinOn (denoiseAnisoObj f ρ) Set.univ u ↔
      IsMinOn (fun x : TVEdge m n ⊕ Unit → ℝ ↦
          f (tvPseudoinv m n *ᵥ x) + ρ * ∑ e : TVEdge m n, |x (Sum.inl e)|)
        (Set.range (tvAugMatrix m n).mulVecLin) (tvAugMatrix m n *ᵥ u) := by
  have hobj : ∀ v : Fin m × Fin n → ℝ,
      denoiseAnisoObj f ρ v =
        f (tvPseudoinv m n *ᵥ (tvAugMatrix m n *ᵥ v)) +
          ρ * ∑ e : TVEdge m n, |(tvAugMatrix m n *ᵥ v) (Sum.inl e)| := fun v ↦ by
    rw [tvPseudoinv_mulVec_tvAugMatrix hm hn]; rfl
  constructor
  · intro hmin x hx
    rcases hx with ⟨v, rfl⟩
    have hvu := hmin (mem_univ v)
    dsimp only [IsMinOn, IsMinFilter, Set.mem_ofPred_eq, Matrix.mulVecLin_apply] at hvu ⊢
    rw [← hobj u, ← hobj v]
    exact hvu
  · intro hmin v _
    have hmem : tvAugMatrix m n *ᵥ v ∈ Set.range (tvAugMatrix m n).mulVecLin := ⟨v, rfl⟩
    have hvu := hmin hmem
    dsimp only [IsMinOn, IsMinFilter, Set.mem_ofPred_eq] at hvu ⊢
    rw [← hobj u, ← hobj v] at hvu
    exact hvu

/-- Escape-time threshold `ρ_max = max_{e} |(Bᵀ ∇f(u_∞))_e|` over difference coordinates `e`. -/
def tvRhoMax (m n : ℕ) (gradf : Fin m × Fin n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (TVEdge m n)).Nonempty then
    Finset.univ.sup' h fun e : TVEdge m n ↦ |((tvPseudoinv m n)ᵀ *ᵥ gradf) (Sum.inl e)|
  else 0

theorem tvRhoMax_nonneg (m n : ℕ) (gradf : Fin m × Fin n → ℝ) : 0 ≤ tvRhoMax m n gradf := by
  dsimp only [tvRhoMax]; split_ifs with h
  · obtain ⟨e, he⟩ := h
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (fun e' : TVEdge m n ↦ |((tvPseudoinv m n)ᵀ *ᵥ gradf) (Sum.inl e')|) he)
  · exact le_rfl

/-- **Exact flat-image optimality above `ρ_max`**: if `f` is convex on `EuclideanSpace` and
differentiable at the optimal constant image `u_∞ = fun _ ↦ c₀`, then `u_∞` minimizes
`f(u) + ρ ‖D u‖₁` globally for every `ρ ≥ ρ_max`. -/
theorem isMinOn_denoiseAnisoObj_of_ge_tvRhoMax {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {f : (Fin m × Fin n → ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp))
    {c₀ : ℝ}
    (hdiff : DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
      (WithLp.toLp 2 (fun _ ↦ c₀)))
    (hc₀ : IsMinOn (fun c : ℝ ↦ f (fun _ ↦ c)) Set.univ c₀)
    {ρ : ℝ}
    (hρ : tvRhoMax m n
      (gradient (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
        (WithLp.toLp 2 (fun _ ↦ c₀))).ofLp ≤ ρ) :
    IsMinOn (denoiseAnisoObj f ρ) Set.univ (fun _ ↦ c₀) := by
  let φ : EuclideanSpace ℝ (Fin m × Fin n) → ℝ := fun u ↦ f u.ofLp
  let u₀ : EuclideanSpace ℝ (Fin m × Fin n) := WithLp.toLp 2 (fun _ ↦ c₀)
  let g₀ : Fin m × Fin n → ℝ := (gradient φ u₀).ofLp
  have hsum_g₀ : (fun _ : Fin m × Fin n ↦ (1 : ℝ)) ⬝ᵥ g₀ = 0 := by
    let ones : EuclideanSpace ℝ (Fin m × Fin n) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    have hγ_d : HasDerivAt (fun t : ℝ ↦ u₀ + t • ones) ones 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).smul_const ones).const_add u₀ using 1 <;> simp
    have hmin_φ : IsLocalMin (fun t : ℝ ↦ φ (u₀ + t • ones)) 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        have hpt : ∀ s : ℝ, φ (u₀ + s • ones) = f (fun _ ↦ c₀ + s) := fun s ↦ by
          dsimp [φ, u₀, ones]; congr 1; ext _; simp
        dsimp only; rw [hpt 0, hpt t, add_zero]
        exact hc₀ (mem_univ (c₀ + t))
    have hcomp : HasDerivAt (fun t : ℝ ↦ φ (u₀ + t • ones)) ⟪gradient φ u₀, ones⟫_ℝ 0 := by
      have hfd0 : HasFDerivAt φ (fderiv ℝ φ u₀) (u₀ + (0 : ℝ) • ones) := by
        simpa using hdiff.hasFDerivAt
      refine (hfd0.comp_hasDerivAt (0 : ℝ) hγ_d).congr_deriv ?_
      have hg : fderiv ℝ φ u₀ = (InnerProductSpace.toDual ℝ _) (gradient φ u₀) := by
        have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
            (fderiv ℝ φ u₀) (WithLp.toLp 2 (fun _ ↦ c₀)) := hdiff.hasFDerivAt
        have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
            ((InnerProductSpace.toDual ℝ _) (gradient φ u₀)) (WithLp.toLp 2 (fun _ ↦ c₀)) :=
          hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
        exact h1.unique h2
      rw [hg, InnerProductSpace.toDual_apply_apply]
    have hz := hmin_φ.deriv_eq_zero
    rw [hcomp.deriv, PiLp.inner_apply] at hz
    simpa [g₀, ones, dotProduct, RCLike.inner_apply, conj_trivial] using hz
  have hblast : ((tvPseudoinv m n)ᵀ *ᵥ g₀) (Sum.inr ()) = 0 := by
    rw [Matrix.mulVec_transpose, Matrix.vecMul_eq_sum]
    have h1 := tvPseudoinv_mulVec_single_inr hm hn
    calc ((∑ p, g₀ p • tvPseudoinv m n p) (Sum.inr ()))
        = ∑ p, g₀ p * tvPseudoinv m n p (Sum.inr ()) := by simp
      _ = ∑ p, (tvPseudoinv m n *ᵥ Pi.single (Sum.inr ()) (1 : ℝ)) p * g₀ p := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Matrix.mulVec_single]; simp [mul_comm]
      _ = (fun _ ↦ (1 : ℝ)) ⬝ᵥ g₀ := by rw [h1]; rfl
      _ = 0 := hsum_g₀
  have hsubgrad : ∀ u : Fin m × Fin n → ℝ,
      g₀ ⬝ᵥ (u - fun _ ↦ c₀) ≤ f u - f (fun _ ↦ c₀) := fun u ↦ by
    let v : EuclideanSpace ℝ (Fin m × Fin n) := WithLp.toLp 2 u
    have hline : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        (φ (u₀ + t • (v - u₀)) - φ u₀) / t ≤ φ v - φ u₀ := fun t ⟨ht0, ht1⟩ ↦ by
      have hcv := hconv.2 (mem_univ u₀) (mem_univ v) (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
      have hpt : (1 - t) • u₀ + t • v = u₀ + t • (v - u₀) := by module
      rw [hpt, smul_eq_mul, smul_eq_mul] at hcv
      rw [div_le_iff₀ ht0]; linarith
    have hderiv : HasDerivAt (fun t : ℝ ↦ φ (u₀ + t • (v - u₀))) ⟪gradient φ u₀, v - u₀⟫_ℝ 0 := by
      have hg : HasDerivAt (fun t : ℝ ↦ u₀ + t • (v - u₀)) (v - u₀) 0 := by
        convert ((hasDerivAt_id (0 : ℝ)).smul_const (v - u₀)).const_add u₀ using 1 <;> simp
      have hfd0 : HasFDerivAt φ (fderiv ℝ φ u₀) (u₀ + (0 : ℝ) • (v - u₀)) := by
        simpa using hdiff.hasFDerivAt
      refine (hfd0.comp_hasDerivAt (0 : ℝ) hg).congr_deriv ?_
      have hg_dual : fderiv ℝ φ u₀ = (InnerProductSpace.toDual ℝ _) (gradient φ u₀) := by
        have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
            (fderiv ℝ φ u₀) (WithLp.toLp 2 (fun _ ↦ c₀)) := hdiff.hasFDerivAt
        have h2 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
            ((InnerProductSpace.toDual ℝ _) (gradient φ u₀)) (WithLp.toLp 2 (fun _ ↦ c₀)) :=
          hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt
        exact h1.unique h2
      rw [hg_dual, InnerProductSpace.toDual_apply_apply]
    have htend : Tendsto (fun t : ℝ ↦ (φ (u₀ + t • (v - u₀)) - φ u₀) / t)
        (𝓝[>] (0 : ℝ)) (𝓝 ⟪gradient φ u₀, v - u₀⟫_ℝ) := by
      have hs := hasDerivAt_iff_tendsto_slope.mp hderiv
      refine (hs.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp [slope, vsub_eq_sub, sub_zero, smul_eq_mul, div_eq_inv_mul]
    have hle := le_of_tendsto htend (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht; exact hline t ht)
    rw [PiLp.inner_apply] at hle
    simpa only [φ, u₀, v, g₀, RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply,
      dotProduct, mul_comm] using hle
  intro u _
  dsimp only [Set.mem_ofPred_eq, denoiseAnisoObj]
  have hzero : anisotropicTV (fun _ : Fin m × Fin n ↦ c₀) = 0 := by
    rw [anisotropicTV_def]
    exact Finset.sum_eq_zero fun e _ ↦ by
      rcases e with ⟨⟨i, hi⟩, j⟩ | ⟨i, ⟨j, hj⟩⟩ <;> simp
  rw [hzero, mul_zero, add_zero]
  have hid : g₀ ⬝ᵥ (u - fun _ ↦ c₀) =
      ∑ e : TVEdge m n, ((tvPseudoinv m n)ᵀ *ᵥ g₀) (Sum.inl e) *
        (tvDiffMatrix m n *ᵥ u) e := by
    have hdiff_u : u - (fun _ ↦ c₀) =
        tvPseudoinv m n *ᵥ (tvAugMatrix m n *ᵥ (u - fun _ ↦ c₀)) :=
      (tvPseudoinv_mulVec_tvAugMatrix hm hn _).symm
    calc g₀ ⬝ᵥ (u - fun _ ↦ c₀)
        = (tvAugMatrix m n *ᵥ (u - fun _ ↦ c₀)) ⬝ᵥ ((tvPseudoinv m n)ᵀ *ᵥ g₀) := by
          nth_rw 1 [hdiff_u]
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = ∑ e : TVEdge m n, (tvDiffMatrix m n *ᵥ (u - fun _ ↦ c₀)) e *
            ((tvPseudoinv m n)ᵀ *ᵥ g₀) (Sum.inl e) := by
          rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
          simp [hblast, tvAugMatrix_mulVec_inl]
      _ = ∑ e : TVEdge m n, ((tvPseudoinv m n)ᵀ *ᵥ g₀) (Sum.inl e) *
            (tvDiffMatrix m n *ᵥ u) e := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          have hDc : tvDiffMatrix m n *ᵥ (u - fun _ ↦ c₀) = tvDiffMatrix m n *ᵥ u := by
            rw [Matrix.mulVec_sub, (tvDiffMatrix_mulVec_eq_zero_iff hm hn _).mpr ⟨c₀, rfl⟩,
              sub_zero]
          rw [hDc, mul_comm]
  have hbd : -(ρ * anisotropicTV u) ≤ g₀ ⬝ᵥ (u - fun _ ↦ c₀) := by
    rw [hid]
    have habs : |∑ e : TVEdge m n, ((tvPseudoinv m n)ᵀ *ᵥ g₀) (Sum.inl e) *
        (tvDiffMatrix m n *ᵥ u) e| ≤ ρ * anisotropicTV u := by
      calc |∑ e : TVEdge m n, _|
          ≤ ∑ e : TVEdge m n, |((tvPseudoinv m n)ᵀ *ᵥ g₀) (Sum.inl e) *
              (tvDiffMatrix m n *ᵥ u) e| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e : TVEdge m n, ρ * |(tvDiffMatrix m n *ᵥ u) e| := by
            refine Finset.sum_le_sum fun e _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
            have hne : (Finset.univ : Finset (TVEdge m n)).Nonempty := ⟨e, Finset.mem_univ e⟩
            have hle : |((tvPseudoinv m n)ᵀ *ᵥ g₀) (Sum.inl e)| ≤ tvRhoMax m n g₀ := by
              dsimp only [tvRhoMax]
              split_ifs
              exact Finset.le_sup'
                (fun e' : TVEdge m n ↦ |((tvPseudoinv m n)ᵀ *ᵥ g₀) (Sum.inl e')|)
                (Finset.mem_univ e)
            exact hle.trans hρ
        _ = ρ * anisotropicTV u := by rw [← Finset.mul_sum, anisotropicTV_def]
    exact (abs_le.mp habs).1
  linarith [hsubgrad u]

/-- **Isotropic ROF constant-image threshold**: for `f(u) = ½ ‖w - u‖₂²` and
`u_∞ = mean(w)`, `u_∞` is optimal for `rofIsotropicObj w ρ` whenever `ρ ≥ √2 * ρ_max`. -/
theorem rof_constant_image_of_ge_sqrt_two_mul_rhoMax {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (w : Fin m × Fin n → ℝ)
    {ρ : ℝ} :
    let u₀ : Fin m × Fin n → ℝ := fun _ ↦ (∑ p : Fin m × Fin n, w p) / (m * n : ℝ)
    Real.sqrt 2 * tvRhoMax m n (u₀ - w) ≤ ρ →
    IsMinOn (rofIsotropicObj w ρ) Set.univ u₀ := by
  intro u₀ hρ
  let f : (Fin m × Fin n → ℝ) → ℝ := fun u ↦ (1 / 2 : ℝ) * ∑ p : Fin m × Fin n, (w p - u p) ^ 2
  let u₀E : EuclideanSpace ℝ (Fin m × Fin n) := WithLp.toLp 2 u₀
  have hconv : ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply]
    have hpt : ∀ p : Fin m × Fin n,
        (w p - (a * x.ofLp p + b * y.ofLp p)) ^ 2 ≤
          a * (w p - x.ofLp p) ^ 2 + b * (w p - y.ofLp p) ^ 2 := fun p ↦ by
      have h1 : w p - (a * x.ofLp p + b * y.ofLp p) =
          a * (w p - x.ofLp p) + b * (w p - y.ofLp p) := by
        calc w p - (a * x.ofLp p + b * y.ofLp p)
            = (a + b) * w p - (a * x.ofLp p + b * y.ofLp p) := by rw [hab, one_mul]
          _ = a * (w p - x.ofLp p) + b * (w p - y.ofLp p) := by ring
      rw [h1]
      have h2 : a * (w p - x.ofLp p) ^ 2 + b * (w p - y.ofLp p) ^ 2 -
          (a * (w p - x.ofLp p) + b * (w p - y.ofLp p)) ^ 2 =
          a * b * ((w p - x.ofLp p) - (w p - y.ofLp p)) ^ 2 := by
        calc _ = (a - a ^ 2) * (w p - x.ofLp p) ^ 2 + (b - b ^ 2) * (w p - y.ofLp p) ^ 2 -
              2 * a * b * (w p - x.ofLp p) * (w p - y.ofLp p) := by ring
          _ = (a * (1 - a)) * (w p - x.ofLp p) ^ 2 + (b * (1 - b)) * (w p - y.ofLp p) ^ 2 -
              2 * a * b * (w p - x.ofLp p) * (w p - y.ofLp p) := by ring
          _ = a * b * ((w p - x.ofLp p) - (w p - y.ofLp p)) ^ 2 := by
              rw [show 1 - a = b by linarith, show 1 - b = a by linarith]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((w p - x.ofLp p) - (w p - y.ofLp p)))]
    calc (1 / 2 : ℝ) * ∑ p, (w p - (a * x.ofLp p + b * y.ofLp p)) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ p, (a * (w p - x.ofLp p) ^ 2 + b * (w p - y.ofLp p) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ hpt p) (by norm_num)
      _ = a * ((1 / 2 : ℝ) * ∑ p, (w p - x.ofLp p) ^ 2) +
            b * ((1 / 2 : ℝ) * ∑ p, (w p - y.ofLp p) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  have hgrad : HasGradientAt (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp)
      (WithLp.toLp 2 (u₀ - w)) u₀E := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcoord : ∀ p : Fin m × Fin n,
        HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ (w p - u.ofLp p) ^ 2)
          ((2 * (u₀ p - w p)) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p).comp
            (EuclideanSpace.equiv (Fin m × Fin n) ℝ).toContinuousLinearMap)) u₀E := fun p ↦ by
      let L : EuclideanSpace ℝ (Fin m × Fin n) →L[ℝ] ℝ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) p).comp
          (EuclideanSpace.equiv (Fin m × Fin n) ℝ).toContinuousLinearMap
      have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ w p - u.ofLp p)
          (-L) u₀E := by
        simpa [L] using L.hasFDerivAt.const_sub (w p)
      convert (h1.pow 2) using 1
      ext d; simp [L, u₀E, u₀]; ring
    have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun p _ ↦ hcoord p).const_mul (1 / 2 : ℝ)
    refine hsum.congr_fderiv ?_; ext d
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp only [one_div, FunLike.coe_smul, FunLike.coe_sum, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.proj_apply,
      PiLp.continuousLinearEquiv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hc₀ : IsMinOn (fun c : ℝ ↦ f (fun _ ↦ c)) Set.univ ((∑ p, w p) / (m * n : ℝ)) := by
    intro c _
    have hmn_pos : (0 : ℝ) < (m * n : ℝ) := by positivity
    have hsum : ∑ p : Fin m × Fin n, (w p - c) ^ 2 -
        ∑ p : Fin m × Fin n, (w p - (∑ q, w q) / (m * n : ℝ)) ^ 2 =
        (m * n : ℝ) * ((∑ q, w q) / (m * n : ℝ) - c) ^ 2 := by
      have hcard : ∑ _p : Fin m × Fin n, (1 : ℝ) = (m * n : ℝ) := by
        simp [Fintype.card_prod]
      have hcross : ∑ p : Fin m × Fin n, (w p - (∑ q, w q) / (m * n : ℝ)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, mul_div_cancel₀ _
            hmn_pos.ne', sub_self]
      calc ∑ p : Fin m × Fin n, (w p - c) ^ 2 -
            ∑ p : Fin m × Fin n, (w p - (∑ q, w q) / (m * n : ℝ)) ^ 2
          = ∑ p : Fin m × Fin n, ((w p - c) ^ 2 -
              (w p - (∑ q, w q) / (m * n : ℝ)) ^ 2) := by rw [Finset.sum_sub_distrib]
        _ = ∑ p, (2 * ((∑ q, w q) / (m * n : ℝ) - c) * (w p - (∑ q, w q) / (m * n : ℝ)) +
              ((∑ q, w q) / (m * n : ℝ) - c) ^ 2 * 1) :=
            Finset.sum_congr rfl fun p _ ↦ by ring
        _ = 2 * ((∑ q, w q) / (m * n : ℝ) - c) *
              ∑ p, (w p - (∑ q, w q) / (m * n : ℝ)) +
              (((∑ q, w q) / (m * n : ℝ) - c) ^ 2 * ∑ _p : Fin m × Fin n, (1 : ℝ)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, mul_one]; ring
        _ = (m * n : ℝ) * ((∑ q, w q) / (m * n : ℝ) - c) ^ 2 := by rw [hcross, hcard]; ring
    dsimp only [f]
    have hnn : 0 ≤ (m * n : ℝ) * ((∑ q, w q) / (m * n : ℝ) - c) ^ 2 := by positivity
    change (1 / 2 : ℝ) * ∑ p : Fin m × Fin n, (w p - (∑ q, w q) / (m * n : ℝ)) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ p : Fin m × Fin n, (w p - c) ^ 2
    linarith
  have hrho_ge : tvRhoMax m n (u₀ - w) ≤ ρ / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two), mul_comm]; exact hρ
  have hgrad_eq : (gradient (fun u : EuclideanSpace ℝ (Fin m × Fin n) ↦ f u.ofLp) u₀E).ofLp =
      u₀ - w := by rw [hgrad.gradient]
  have haniso := isMinOn_denoiseAnisoObj_of_ge_tvRhoMax hm hn hconv hgrad.differentiableAt hc₀
    (ρ := ρ / Real.sqrt 2) (by rw [hgrad_eq]; exact hrho_ge)
  intro u _
  have hu := haniso (mem_univ u)
  have hzero : isotropicTV u₀ = 0 := by
    rw [isotropicTV]; exact Finset.sum_eq_zero fun p _ ↦ by split_ifs <;> simp [u₀]
  have hzero_a : anisotropicTV u₀ = 0 := by
    rw [anisotropicTV_def]
    exact Finset.sum_eq_zero fun e _ ↦ by rcases e with ⟨⟨i, hi⟩, j⟩ | ⟨i, ⟨j, hj⟩⟩ <;> simp [u₀]
  have hle_iso := anisotropicTV_le_sqrt_two_mul_isotropicTV u
  have hρ_nonneg : 0 ≤ ρ := (mul_nonneg (Real.sqrt_nonneg 2) (tvRhoMax_nonneg m n _)).trans hρ
  have hcomp : (ρ / Real.sqrt 2) * anisotropicTV u ≤ ρ * isotropicTV u := by
    calc (ρ / Real.sqrt 2) * anisotropicTV u
        ≤ (ρ / Real.sqrt 2) * (Real.sqrt 2 * isotropicTV u) :=
          mul_le_mul_of_nonneg_left hle_iso (div_nonneg hρ_nonneg (Real.sqrt_nonneg 2))
      _ = ρ * isotropicTV u := by
          rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr zero_lt_two)]
  dsimp only [rofIsotropicObj]
  dsimp only [denoiseAnisoObj, f, Set.mem_ofPred_eq] at hu
  change (1 / 2 : ℝ) * ∑ p : Fin m × Fin n, (w p - u₀ p) ^ 2 + ρ * isotropicTV u₀ ≤
    (1 / 2 : ℝ) * ∑ p : Fin m × Fin n, (w p - u p) ^ 2 + ρ * isotropicTV u
  rw [hzero, mul_zero, add_zero]
  rw [hzero_a, mul_zero, add_zero] at hu
  dsimp only [u₀] at hu ⊢
  linarith

end PseudoinverseAndLassoODE

end Papers.arxiv_1201_3593

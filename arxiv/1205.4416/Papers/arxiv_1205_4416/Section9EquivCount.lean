/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
Source: Jean Bourgain and Alex Kontorovich, "On the Local-Global Conjecture for Integral
Apollonian Gaskets" (with an Appendix by Péter P. Varjú), arXiv:1205.4416v2.
-/
module

public import Papers.arxiv_1205_4416.LocalAnalysis
public import Papers.arxiv_1205_4416.Section8QSumBounds
public import Papers.arxiv_1205_4416.Section9Stabilizer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 9 $\mathrm{SL}_2(\mathbb{Z})$ Equivalence & Collision Count (`eq:fincK`, `eq:eqeq`)

Establishes the $\mathrm{SL}_2(\mathbb{Z})$ quadratic-form equivalence entry bound
(`sl2_equiv_quadForm_entries_le`, `Apoll19.tex:3052-3112`), the per-value representation fiber
bound (`quadForm_rep_fiber_card_le`), and the total nonzero diagonal collision count
(`section9_diag_eq_collision_count_le`, `eq:eqeq`) on `[-L, L]^2 \ {(0, 0)}`.
-/

public section

namespace Papers.arxiv_1205_4416

open Finset Matrix Real

/-- Pullback of binary quadratic form `(A, B, C)` (`A x^2 + 2 B x y + C y^2`) by `M : Mat₂(ℤ)`. -/
@[expose] def quadFormPullback (A B C : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ × ℤ × ℤ :=
  let g := M 0 0; let h := M 0 1; let i := M 1 0; let j := M 1 1
  (g ^ 2 * A + 2 * g * i * B + i ^ 2 * C,
   g * h * A + (g * j + h * i) * B + i * j * C,
   h ^ 2 * A + 2 * h * j * B + j ^ 2 * C)

private lemma quadFormPullback_mul (A B C : ℤ) (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ) :
    let q₁ := quadFormPullback A B C M₁
    quadFormPullback q₁.1 q₁.2.1 q₁.2.2 M₂ = quadFormPullback A B C (M₁ * M₂) := by
  simp only [quadFormPullback, Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

private lemma quadFormPullback_one (A B C : ℤ) :
    quadFormPullback A B C (1 : Matrix (Fin 2) (Fin 2) ℤ) = (A, B, C) := by
  simp [quadFormPullback]

private lemma quadFormPullback_disc (A B C : ℤ) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = 1) :
    let q := quadFormPullback A B C M
    q.1 * q.2.2 - q.2.1 ^ 2 = A * C - B ^ 2 := by
  simp only [quadFormPullback, Matrix.det_fin_two] at hdet ⊢
  calc (M 0 0 ^ 2 * A + 2 * M 0 0 * M 1 0 * B + M 1 0 ^ 2 * C) *
        (M 0 1 ^ 2 * A + 2 * M 0 1 * M 1 1 * B + M 1 1 ^ 2 * C) -
      (M 0 0 * M 0 1 * A + (M 0 0 * M 1 1 + M 0 1 * M 1 0) * B + M 1 0 * M 1 1 * C) ^ 2
      = (M 0 0 * M 1 1 - M 0 1 * M 1 0) ^ 2 * (A * C - B ^ 2) := by ring
    _ = A * C - B ^ 2 := by rw [hdet, one_pow, one_mul]

/-- Explicit inverse of a determinant-1 `2 × 2` integer matrix. -/
private def sl2Inv (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

private lemma sl2Inv_mul {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det = 1) :
    sl2Inv M * M = 1 := by
  simp only [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private lemma mul_sl2Inv {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det = 1) :
    M * sl2Inv M = 1 := by
  simp only [Matrix.det_fin_two] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- **Lemma (`eq:fincK`, `Apoll19.tex:3052-3112`)**: if two positive-definite forms `(A, B, C)`
and `(A', B', C')` of discriminant `a^2` both have `(1/2) cCurv T < a`,
`0 < A, C, A', C' ≤ 2 C_v T`, `|B| ≤ 2 C_v T`, and `quadFormPullback A B C M = (A', B', C')`,
absolute value at most `⌈(4 C_v / cCurv) * (1 + 16 C_v^2 / cCurv^2)⌉₊`. -/
theorem sl2_equiv_quadForm_entries_le {A B C A' B' C' a : ℤ} {cCurv T C_v : ℝ}
    (hcCurv : 0 < cCurv) (hT : 0 < T) (hCv : 1 ≤ C_v)
    (hdisc : A * C - B ^ 2 = a ^ 2)
    (ha_lb : (1 / 2 : ℝ) * cCurv * T < (a : ℝ))
    (hA_pos : 0 < A) (hC_pos : 0 < C)
    (hA_ub : (A : ℝ) ≤ 2 * C_v * T) (hC_ub : (C : ℝ) ≤ 2 * C_v * T)
    (hB_ub : |(B : ℝ)| ≤ 2 * C_v * T)
    (hA'_ub : (A' : ℝ) ≤ 2 * C_v * T) (hC'_ub : (C' : ℝ) ≤ 2 * C_v * T)
    {M : Matrix (Fin 2) (Fin 2) ℤ} (heq : quadFormPullback A B C M = (A', B', C')) :
    let K : ℕ := Nat.ceil ((4 * C_v / cCurv) * (1 + 16 * C_v ^ 2 / cCurv ^ 2))
    ∀ r c : Fin 2, (M r c).natAbs ≤ K := by
  intro K
  set R_bd : ℝ := (4 * C_v / cCurv) * (1 + 16 * C_v ^ 2 / cCurv ^ 2)
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
  have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  have haR : (0 : ℝ) < (a : ℝ) := lt_trans (by positivity) ha_lb
  have hdiscR : (A : ℝ) * (C : ℝ) - (B : ℝ) ^ 2 = (a : ℝ) ^ 2 := by exact_mod_cast hdisc
  have hC_lb : (cCurv ^ 2 / (8 * C_v)) * T ≤ (C : ℝ) := by
    have h1 : ((1 / 2 : ℝ) * cCurv * T) ^ 2 ≤ (A : ℝ) * (C : ℝ) :=
      (pow_le_pow_left₀ (by positivity) ha_lb.le 2).trans
        (by linarith [sq_nonneg (B : ℝ), hdiscR])
    have h2 : (A : ℝ) * (C : ℝ) ≤ (2 * C_v * T) * (C : ℝ) :=
      mul_le_mul_of_nonneg_right hA_ub hCR.le
    have h3 : (1 / 4 : ℝ) * cCurv ^ 2 * T ^ 2 ≤ (2 * C_v * (C : ℝ)) * T := by linarith
    have h4 : ((1 / 4 : ℝ) * cCurv ^ 2 * T) * T ≤ (2 * C_v * (C : ℝ)) * T := by linarith
    have h5 : (1 / 4 : ℝ) * cCurv ^ 2 * T ≤ 2 * C_v * (C : ℝ) := le_of_mul_le_mul_right h4 hT
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hcol : ∀ (g i : ℤ) (X' : ℤ),
      g ^ 2 * A + 2 * g * i * B + i ^ 2 * C = X' → (X' : ℝ) ≤ 2 * C_v * T →
      (g.natAbs : ℝ) ≤ R_bd ∧ (i.natAbs : ℝ) ≤ R_bd := by
    intro g i X' hX hX_ub
    have hX_R : (g : ℝ) ^ 2 * (A : ℝ) + 2 * (g : ℝ) * (i : ℝ) * (B : ℝ) +
        (i : ℝ) ^ 2 * (C : ℝ) = (X' : ℝ) := by exact_mod_cast hX
    have hcomp : (C : ℝ) * ((i : ℝ) + (g : ℝ) * (B : ℝ) / (C : ℝ)) ^ 2 +
        (g : ℝ) ^ 2 * ((a : ℝ) ^ 2 / (C : ℝ)) = (X' : ℝ) := by
      have hCne : (C : ℝ) ≠ 0 := hCR.ne'
      have hAC : (a : ℝ) ^ 2 = (A : ℝ) * (C : ℝ) - (B : ℝ) ^ 2 := hdiscR.symm
      rw [hAC, ← hX_R]; field_simp; ring
    have hg_sq : (g : ℝ) ^ 2 ≤ (4 * C_v / cCurv) ^ 2 := by
      have h1 : (g : ℝ) ^ 2 * ((a : ℝ) ^ 2 / (C : ℝ)) ≤ 2 * C_v * T := by
        nlinarith [sq_nonneg ((i : ℝ) + (g : ℝ) * (B : ℝ) / (C : ℝ))]
      have h2 : (g : ℝ) ^ 2 * (a : ℝ) ^ 2 ≤ 2 * C_v * T * (C : ℝ) := by
        rwa [mul_div_assoc', div_le_iff₀ hCR] at h1
      have h3 : (g : ℝ) ^ 2 * ((1 / 2 : ℝ) * cCurv * T) ^ 2 ≤ (2 * C_v * T) ^ 2 := by
        have hsqa : ((1 / 2 : ℝ) * cCurv * T) ^ 2 ≤ (a : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) ha_lb.le 2
        nlinarith [sq_nonneg (g : ℝ)]
      have h4 : ((g : ℝ) * ((1 / 2 : ℝ) * cCurv * T)) ^ 2 ≤ (2 * C_v * T) ^ 2 := by
        linarith [show ((g : ℝ) * ((1 / 2 : ℝ) * cCurv * T)) ^ 2 =
          (g : ℝ) ^ 2 * ((1 / 2 : ℝ) * cCurv * T) ^ 2 by ring]
      have h5 : |(g : ℝ)| * ((1 / 2 : ℝ) * cCurv * T) ≤ 2 * C_v * T := by
        have h5'' : |(g : ℝ) * ((1 / 2 : ℝ) * cCurv * T)| ≤ 2 * C_v * T :=
          abs_le_of_sq_le_sq h4 (by positivity)
        rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * cCurv * T)] at h5''
        exact h5''
      have hg_abs : |(g : ℝ)| ≤ 4 * C_v / cCurv := by
        rw [le_div_iff₀ hcCurv]
        have h6 : (|(g : ℝ)| * cCurv) * T ≤ (4 * C_v) * T := by linarith
        exact le_of_mul_le_mul_right h6 hT
      calc (g : ℝ) ^ 2 = |(g : ℝ)| ^ 2 := (sq_abs _).symm
        _ ≤ (4 * C_v / cCurv) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hg_abs 2
    have hg_abs : |(g : ℝ)| ≤ 4 * C_v / cCurv :=
      abs_le_of_sq_le_sq hg_sq (by positivity)
    have hshift_sq : ((i : ℝ) + (g : ℝ) * (B : ℝ) / (C : ℝ)) ^ 2 ≤ (4 * C_v / cCurv) ^ 2 := by
      have h1 : (C : ℝ) * ((i : ℝ) + (g : ℝ) * (B : ℝ) / (C : ℝ)) ^ 2 ≤ 2 * C_v * T := by
        have : 0 ≤ (g : ℝ) ^ 2 * ((a : ℝ) ^ 2 / (C : ℝ)) := by positivity
        linarith
      have h2 : ((cCurv ^ 2 / (8 * C_v)) * T) *
          ((i : ℝ) + (g : ℝ) * (B : ℝ) / (C : ℝ)) ^ 2 ≤ 2 * C_v * T :=
        (mul_le_mul_of_nonneg_right hC_lb (sq_nonneg _)).trans h1
      have h3 : (cCurv ^ 2 / (8 * C_v)) * ((i : ℝ) + (g : ℝ) * (B : ℝ) / (C : ℝ)) ^ 2 ≤
          2 * C_v := by
        have : (cCurv ^ 2 / (8 * C_v)) * ((i : ℝ) + (g : ℝ) * (B : ℝ) / (C : ℝ)) ^ 2 * T ≤
            (2 * C_v) * T := by linarith
        exact le_of_mul_le_mul_right this hT
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h3
      have : ((i : ℝ) + (g : ℝ) * (B : ℝ) / (C : ℝ)) ^ 2 * cCurv ^ 2 ≤ (4 * C_v) ^ 2 := by
        nlinarith
      rw [div_pow, le_div_iff₀ (by positivity)]
      exact this
    have hshift_abs : |(i : ℝ) + (g : ℝ) * (B : ℝ) / (C : ℝ)| ≤ 4 * C_v / cCurv :=
      abs_le_of_sq_le_sq hshift_sq (by positivity)
    have hBC : |(B : ℝ)| / (C : ℝ) ≤ 16 * C_v ^ 2 / cCurv ^ 2 := by
      rw [div_le_div_iff₀ hCR (by positivity)]
      have h1 : |(B : ℝ)| * cCurv ^ 2 ≤ (2 * C_v * T) * cCurv ^ 2 :=
        mul_le_mul_of_nonneg_right hB_ub (sq_nonneg _)
      have h2 : 16 * C_v ^ 2 * ((cCurv ^ 2 / (8 * C_v)) * T) ≤ 16 * C_v ^ 2 * (C : ℝ) :=
        mul_le_mul_of_nonneg_left hC_lb (by positivity)
      have h3 : 16 * C_v ^ 2 * ((cCurv ^ 2 / (8 * C_v)) * T) = (2 * C_v * T) * cCurv ^ 2 := by
        field_simp; ring
      linarith
    have hi_abs : |(i : ℝ)| ≤ R_bd := by
      have htri : |(i : ℝ)| ≤ |(i : ℝ) + (g : ℝ) * (B : ℝ) / (C : ℝ)| +
          |(g : ℝ) * (B : ℝ) / (C : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (i : ℝ) (-(g : ℝ) * (B : ℝ) / (C : ℝ))
        have hrew : (i : ℝ) - -(g : ℝ) * (B : ℝ) / (C : ℝ) =
            (i : ℝ) + (g : ℝ) * (B : ℝ) / (C : ℝ) := by ring
        have hneg : |-(g : ℝ) * (B : ℝ) / (C : ℝ)| = |(g : ℝ) * (B : ℝ) / (C : ℝ)| := by
          rw [neg_mul, neg_div, abs_neg]
        rw [hrew, hneg] at this; linarith
      have hmul : |(g : ℝ) * (B : ℝ) / (C : ℝ)| ≤
          (4 * C_v / cCurv) * (16 * C_v ^ 2 / cCurv ^ 2) := by
        rw [abs_div, abs_mul, abs_of_pos hCR, mul_div_assoc]
        exact mul_le_mul hg_abs hBC (by positivity) (by positivity)
      have hR_eq : R_bd = 4 * C_v / cCurv + (4 * C_v / cCurv) * (16 * C_v ^ 2 / cCurv ^ 2) := by
        dsimp only [R_bd]; ring
      linarith
    have hg_nat : (g.natAbs : ℝ) = |(g : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have hi_nat : (i.natAbs : ℝ) = |(i : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    have h4_le : 4 * C_v / cCurv ≤ R_bd := by
      have hR_eq : R_bd = 4 * C_v / cCurv + (4 * C_v / cCurv) * (16 * C_v ^ 2 / cCurv ^ 2) := by
        dsimp only [R_bd]; ring
      have : 0 ≤ (4 * C_v / cCurv) * (16 * C_v ^ 2 / cCurv ^ 2) := by positivity
      linarith
    exact ⟨by linarith, by linarith⟩
  have h1 := congr_arg Prod.fst heq
  have h3 := congr_arg (fun x ↦ x.2.2) heq
  dsimp only [quadFormPullback] at h1 h3
  obtain ⟨h00, h10⟩ := hcol (M 0 0) (M 1 0) A' h1 hA'_ub
  obtain ⟨h01, h11⟩ := hcol (M 0 1) (M 1 1) C' h3 hC'_ub
  intro r c
  have hleK : ∀ x : ℕ, (x : ℝ) ≤ R_bd → x ≤ K := fun x hx ↦ by
    exact_mod_cast hx.trans (Nat.le_ceil R_bd)
  fin_cases r <;> fin_cases c
  · exact hleK _ h00
  · exact hleK _ h01
  · exact hleK _ h10
  · exact hleK _ h11

/-- For a fixed `(A', C', a)` with `descartesForm v' = 0`, `v' 0 = a`, `parabolicA v' = A'`,
`parabolicC v' = C'`, there are at most `2` quadruples `v' : Fin 4 → ℤ`. -/
private lemma quadruple_card_le_two_of_parabolic (A' C' a : ℤ) :
    ∃ v₁ v₂ : Fin 4 → ℤ, ∀ v' : Fin 4 → ℤ,
      descartesForm v' = 0 → v' 0 = a → parabolicA v' = A' → parabolicC v' = C' →
      v' = v₁ ∨ v' = v₂ := by
  by_cases h1 : ∃ v₁ : Fin 4 → ℤ, descartesForm v₁ = 0 ∧ v₁ 0 = a ∧
      parabolicA v₁ = A' ∧ parabolicC v₁ = C'
  · obtain ⟨v₁, hd₁, h0₁, hA₁, hC₁⟩ := h1
    by_cases h2 : ∃ v₂ : Fin 4 → ℤ, descartesForm v₂ = 0 ∧ v₂ 0 = a ∧
        parabolicA v₂ = A' ∧ parabolicC v₂ = C' ∧ v₂ ≠ v₁
    · obtain ⟨v₂, hd₂, h0₂, hA₂, hC₂, hne⟩ := h2
      refine ⟨v₁, v₂, fun v' hd' h0' hA' hC' ↦ ?_⟩
      have h012 : ∀ u : Fin 4 → ℤ, u 0 = a → parabolicA u = A' → parabolicC u = C' →
          u 0 = a ∧ u 1 = A' - a ∧ u 2 = C' - a := fun u hu0 huA huC ↦ by
        unfold parabolicA at huA; unfold parabolicC at huC
        exact ⟨hu0, by omega, by omega⟩
      obtain ⟨_, hv1_1, hv1_2⟩ := h012 v₁ h0₁ hA₁ hC₁
      obtain ⟨_, hv2_1, hv2_2⟩ := h012 v₂ h0₂ hA₂ hC₂
      obtain ⟨_, hv'_1, hv'_2⟩ := h012 v' h0' hA' hC'
      set S3 : ℤ := a + (A' - a) + (C' - a)
      have hquad : ∀ u : Fin 4 → ℤ, descartesForm u = 0 →
          u 0 = a → u 1 = A' - a → u 2 = C' - a →
          (u 3 - S3) ^ 2 = S3 ^ 2 - (2 * (a ^ 2 + (A' - a) ^ 2 + (C' - a) ^ 2) - S3 ^ 2) := by
        intro u hdu hu0 hu1 hu2
        unfold descartesForm at hdu
        rw [hu0, hu1, hu2] at hdu
        have hrew : (u 3 - S3) ^ 2 -
            (S3 ^ 2 - (2 * (a ^ 2 + (A' - a) ^ 2 + (C' - a) ^ 2) - S3 ^ 2)) =
            2 * (a ^ 2 + (A' - a) ^ 2 + (C' - a) ^ 2 + u 3 ^ 2) -
              (a + (A' - a) + (C' - a) + u 3) ^ 2 := by dsimp only [S3]; ring
        linarith
      have hq1 := hquad v₁ hd₁ h0₁ hv1_1 hv1_2
      have hq2 := hquad v₂ hd₂ h0₂ hv2_1 hv2_2
      have hq' := hquad v' hd' h0' hv'_1 hv'_2
      have hdiff12 : v₂ 3 ≠ v₁ 3 := by
        intro heq; apply hne; funext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk] <;> omega
      have hsum12 : v₁ 3 + v₂ 3 = 2 * S3 := by
        have hfac : (v₂ 3 - v₁ 3) * (v₁ 3 + v₂ 3 - 2 * S3) =
            (v₂ 3 - S3) ^ 2 - (v₁ 3 - S3) ^ 2 := by ring
        rw [hq2, hq1, sub_self] at hfac
        rcases mul_eq_zero.mp hfac with h | h
        · exact absurd (by omega) hdiff12
        · omega
      have hprod' : (v' 3 - v₁ 3) * (v' 3 - v₂ 3) = 0 := by
        have hfac : (v' 3 - v₁ 3) * (v' 3 - v₂ 3) =
            (v' 3 - S3) ^ 2 - (v₁ 3 - S3) ^ 2 - (v' 3 - v₁ 3) * (v₁ 3 + v₂ 3 - 2 * S3) := by ring
        rw [hq', hq1, hsum12] at hfac
        linarith [show (v' 3 - v₁ 3) * (2 * S3 - 2 * S3) = 0 by ring]
      rcases mul_eq_zero.mp hprod' with h | h
      · left; funext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk] <;> omega
      · right; funext j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk] <;> omega
    · push Not at h2
      exact ⟨v₁, v₁, fun v' hd' h0' hA' hC' ↦ Or.inl (h2 v' hd' h0' hA' hC')⟩
  · push Not at h1
    exact ⟨0, 0, fun v' hd' h0' hA' hC' ↦ absurd hC' (h1 v' hd' h0' hA')⟩

/-- Fiber bound for a single positive value `k ≥ 1`: the number of triples `(p', m', n')` with
`p' ∈ Eact`, `v' 0 = a`, `|m'|, |n'| ≤ L`, and `f'(m', -n') = k` is at most
`4 * (2 * K + 1)^4 * #(apollonianSpinBall R₁) * τ(k)^2 * √(gcd(k, 4 * a^2))`. -/
theorem quadForm_rep_fiber_card_le
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) (hneg : ∃ i₀ : Fin 4, v₀ i₀ < 0)
    {cCurv R₁ R₂ C_v : ℝ} (hcCurv : 0 < cCurv) (hCv : 1 ≤ C_v)
    {Eact : Finset ({x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂})}
    (hEact_sub : Eact ⊆ spinProdEnsemble R₁ R₂)
    (hact_lb : ∀ p' ∈ Eact, (1 / 2 : ℝ) * cCurv * Real.exp (R₁ + R₂) <
      ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0 : ℝ))
    (hcurv_ub : ∀ p' ∈ Eact, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p' *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    (a k L : ℕ) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    let K : ℕ := Nat.ceil ((4 * C_v / cCurv) * (1 + 16 * C_v ^ 2 / cCurv ^ 2))
    let box := Finset.Icc (-(L : ℤ)) (L : ℤ)
    let fiber := (Eact ×ˢ (box ×ˢ box)).filter (fun x ↦
      let v' := spinProdMat R₁ R₂ x.1 *ᵥ v₀
      v' 0 = (a : ℤ) ∧
      parabolicA v' * x.2.1 ^ 2 - 2 * parabolicB v' * x.2.1 * x.2.2 +
        parabolicC v' * x.2.2 ^ 2 = (k : ℤ))
    (fiber.card : ℝ) ≤
      4 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 * ((apollonianSpinBall R₁).card : ℝ) *
        (k.divisors.card : ℝ) ^ 2 * Real.sqrt (Nat.gcd k (4 * a ^ 2)) := by
  classical
  intro K box fiber
  have hT_pos : 0 < Real.exp (R₁ + R₂) := Real.exp_pos _
  let proj : ({x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}) × ℤ × ℤ →
      (ℤ × ℤ × ℤ) × ℤ × ℤ := fun x ↦
    let v' := spinProdMat R₁ R₂ x.1 *ᵥ v₀
    ((parabolicA v', parabolicB v', parabolicC v'), x.2.1, x.2.2)
  set img := fiber.image proj
  have hproj_fiber : ∀ y ∈ img,
      (fiber.filter (fun x ↦ proj x = y)).card ≤ 4 * (apollonianSpinBall R₁).card := by
    intro y _
    rcases y with ⟨⟨A', B', C'⟩, m', n'⟩
    obtain ⟨v₁, v₂, hv⟩ := quadruple_card_le_two_of_parabolic A' C' (a : ℤ)
    have hsub : fiber.filter (fun x ↦ proj x = ((A', B', C'), m', n')) ⊆
        (((spinProdEnsemble R₁ R₂).filter (fun p' ↦ spinProdMat R₁ R₂ p' *ᵥ v₀ = v₁) ∪
          (spinProdEnsemble R₁ R₂).filter (fun p' ↦ spinProdMat R₁ R₂ p' *ᵥ v₀ = v₂)) ×ˢ
          {(m', n')}) := by
      intro x hx
      have hxf := (Finset.mem_filter.mp hx).1
      have hxeq := (Finset.mem_filter.mp hx).2
      have hxE : x.1 ∈ Eact := (Finset.mem_product.mp (Finset.mem_filter.mp hxf).1).1
      have hxa : (spinProdMat R₁ R₂ x.1 *ᵥ v₀) 0 = (a : ℤ) := (Finset.mem_filter.mp hxf).2.1
      have hmon := spinProdMat_mem_apollonianMonoid R₁ R₂ x.1
      have hdv' : descartesForm (spinProdMat R₁ R₂ x.1 *ᵥ v₀) = 0 :=
        apollonianMonoid_preserves_descartesForm_s9 hmon hdesc
      simp only [proj, Prod.mk.injEq] at hxeq
      obtain ⟨⟨hA', _, hC'⟩, hm', hn'⟩ := hxeq
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_singleton.mpr (Prod.ext hm' hn')⟩
      rcases hv _ hdv' hxa hA' hC' with h1' | h2'
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hEact_sub hxE, h1'⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hEact_sub hxE, h2'⟩)
    calc (fiber.filter (fun x ↦ proj x = ((A', B', C'), m', n'))).card
        ≤ _ := Finset.card_le_card hsub
      _ = ((spinProdEnsemble R₁ R₂).filter (fun p' ↦ spinProdMat R₁ R₂ p' *ᵥ v₀ = v₁) ∪
            (spinProdEnsemble R₁ R₂).filter (fun p' ↦ spinProdMat R₁ R₂ p' *ᵥ v₀ = v₂)).card := by
          rw [Finset.card_product, Finset.card_singleton, mul_one]
      _ ≤ ((spinProdEnsemble R₁ R₂).filter (fun p' ↦ spinProdMat R₁ R₂ p' *ᵥ v₀ = v₁)).card +
            ((spinProdEnsemble R₁ R₂).filter (fun p' ↦ spinProdMat R₁ R₂ p' *ᵥ v₀ = v₂)).card :=
          Finset.card_union_le _ _
      _ ≤ 2 * (apollonianSpinBall R₁).card + 2 * (apollonianSpinBall R₁).card :=
          Nat.add_le_add (spinProdMat_fiber_card_le hdesc hsum hneg R₁ R₂ v₁)
            (spinProdMat_fiber_card_le hdesc hsum hneg R₁ R₂ v₂)
      _ = 4 * (apollonianSpinBall R₁).card := by ring
  have hfiber_le_img :
      (fiber.card : ℝ) ≤ 4 * ((apollonianSpinBall R₁).card : ℝ) * (img.card : ℝ) := by
    have hnat : fiber.card ≤ ∑ y ∈ img, (fiber.filter (fun x ↦ proj x = y)).card := by
      have hdisj : (img : Set _).PairwiseDisjoint (fun y ↦ fiber.filter (fun x ↦ proj x = y)) := by
        intro y₁ _ y₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
      have hbi : (img.biUnion (fun y ↦ fiber.filter (fun x ↦ proj x = y))).card =
          ∑ y ∈ img, (fiber.filter (fun x ↦ proj x = y)).card :=
        Finset.card_biUnion hdisj
      rw [← hbi]
      exact Finset.card_le_card fun x hx ↦
        Finset.mem_biUnion.mpr ⟨proj x, Finset.mem_image_of_mem proj hx,
          Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    have hnat2 : fiber.card ≤ img.card * (4 * (apollonianSpinBall R₁).card) :=
      hnat.trans ((Finset.sum_le_sum hproj_fiber).trans (by simp))
    have hR : (fiber.card : ℝ) ≤ (img.card : ℝ) * (4 * ((apollonianSpinBall R₁).card : ℝ)) := by
      exact_mod_cast hnat2
    linarith
  have hy_props : ∀ y ∈ img,
      y.1.1 * y.1.2.2 - y.1.2.1 ^ 2 = (a : ℤ) ^ 2 ∧
      (1 / 2 : ℝ) * cCurv * Real.exp (R₁ + R₂) < (a : ℝ) ∧
      0 < y.1.1 ∧ 0 < y.1.2.2 ∧
      (y.1.1 : ℝ) ≤ 2 * C_v * Real.exp (R₁ + R₂) ∧
      (y.1.2.2 : ℝ) ≤ 2 * C_v * Real.exp (R₁ + R₂) ∧
      |(y.1.2.1 : ℝ)| ≤ 2 * C_v * Real.exp (R₁ + R₂) ∧
      y.1.1 * y.2.1 ^ 2 - 2 * y.1.2.1 * y.2.1 * y.2.2 + y.1.2.2 * y.2.2 ^ 2 = (k : ℤ) := by
    intro y hy
    obtain ⟨x, hxf, rfl⟩ := Finset.mem_image.mp hy
    have hxE : x.1 ∈ Eact := (Finset.mem_product.mp (Finset.mem_filter.mp hxf).1).1
    have hxa : (spinProdMat R₁ R₂ x.1 *ᵥ v₀) 0 = (a : ℤ) := (Finset.mem_filter.mp hxf).2.1
    have hxk := (Finset.mem_filter.mp hxf).2.2
    set v' := spinProdMat R₁ R₂ x.1 *ᵥ v₀
    have hmon := spinProdMat_mem_apollonianMonoid R₁ R₂ x.1
    have hdv' : descartesForm v' = 0 := apollonianMonoid_preserves_descartesForm_s9 hmon hdesc
    have hsv' : 0 < v' 0 + v' 1 + v' 2 + v' 3 :=
      apollonianMonoid_preserves_pos_cone_s9 hmon hdesc hsum
    have hdisc_v' : parabolicA v' * parabolicC v' - parabolicB v' ^ 2 = (a : ℤ) ^ 2 := by
      rw [← hxa]; exact parabolicQuad_disc hdv'
    have ha_lb : (1 / 2 : ℝ) * cCurv * Real.exp (R₁ + R₂) < (a : ℝ) := by
      have := hact_lb x.1 hxE
      have hcast : ((v' 0 : ℤ) : ℝ) = (a : ℝ) := by exact_mod_cast hxa
      rwa [← hcast]
    obtain ⟨hA_pos, hC_pos⟩ := parabolicAC_pos_of_pos_cone hdv' hsv' (by omega : 0 < v' 0)
    have hu0 := (abs_le.mp (hcurv_ub x.1 hxE 0)).2
    have hu1 := (abs_le.mp (hcurv_ub x.1 hxE 1)).2
    have hu2 := (abs_le.mp (hcurv_ub x.1 hxE 2)).2
    have hA_ub : (parabolicA v' : ℝ) ≤ 2 * C_v * Real.exp (R₁ + R₂) := by
      unfold parabolicA; push_cast; linarith
    have hC_ub : (parabolicC v' : ℝ) ≤ 2 * C_v * Real.exp (R₁ + R₂) := by
      unfold parabolicC; push_cast; linarith
    have hAR : (0 : ℝ) < (parabolicA v' : ℝ) := by exact_mod_cast hA_pos
    have hCR : (0 : ℝ) < (parabolicC v' : ℝ) := by exact_mod_cast hC_pos
    have hB_ub : |(parabolicB v' : ℝ)| ≤ 2 * C_v * Real.exp (R₁ + R₂) := by
      have hBsq : (parabolicB v' : ℝ) ^ 2 ≤ (parabolicA v' : ℝ) * (parabolicC v' : ℝ) := by
        have h1 : (parabolicA v' : ℝ) * (parabolicC v' : ℝ) - (parabolicB v' : ℝ) ^ 2 =
            (a : ℝ) ^ 2 := by exact_mod_cast hdisc_v'
        nlinarith [sq_nonneg (a : ℝ)]
      have hAC : (parabolicA v' : ℝ) * (parabolicC v' : ℝ) ≤
          (2 * C_v * Real.exp (R₁ + R₂)) ^ 2 := by
        rw [sq]; exact mul_le_mul hA_ub hC_ub hCR.le (by positivity)
      exact abs_le_of_sq_le_sq (hBsq.trans hAC) (by positivity)
    exact ⟨hdisc_v', ha_lb, hA_pos, hC_pos, hA_ub, hC_ub, hB_ub, hxk⟩
  have hex_wbM : ∀ y ∈ img, ∃ (w : ℕ) (b : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ),
      w ∈ k.divisors ∧ w ^ 2 ∣ k ∧
      b ∈ quadCongSet (k / w ^ 2) a ∧
      M.det = 1 ∧
      M *ᵥ ![1, 0] = ![y.2.1 / (w : ℤ), -(y.2.2 / (w : ℤ))] ∧
      (w : ℤ) ∣ y.2.1 ∧ (w : ℤ) ∣ y.2.2 ∧
      quadFormPullback y.1.1 y.1.2.1 y.1.2.2 M =
        (((k / w ^ 2 : ℕ) : ℤ), (b : ℤ), ((b : ℤ) ^ 2 + (a : ℤ) ^ 2) / ((k / w ^ 2 : ℕ) : ℤ)) := by
    intro y hy
    obtain ⟨hdisc_y, _, _, _, _, _, _, hrep⟩ := hy_props y hy
    set w := Int.gcd y.2.1 y.2.2
    have hw_pos : 1 ≤ w := by
      by_contra h0; push Not at h0
      have hw0 : w = 0 := by omega
      have hmn0 : y.2.1 = 0 ∧ y.2.2 = 0 := Int.gcd_eq_zero_iff.mp hw0
      rw [hmn0.1, hmn0.2] at hrep; simp at hrep; omega
    have hwd1 : (w : ℤ) ∣ y.2.1 := Int.gcd_dvd_left _ _
    have hwd2 : (w : ℤ) ∣ y.2.2 := Int.gcd_dvd_right _ _
    set m₁ := y.2.1 / (w : ℤ)
    set n₁ := y.2.2 / (w : ℤ)
    have hm_eq : y.2.1 = (w : ℤ) * m₁ := (Int.mul_ediv_cancel' hwd1).symm
    have hn_eq : y.2.2 = (w : ℤ) * n₁ := (Int.mul_ediv_cancel' hwd2).symm
    have hw2_dvd_k : w ^ 2 ∣ k := by
      have hZ : ((w ^ 2 : ℕ) : ℤ) ∣ (k : ℤ) := by
        refine ⟨y.1.1 * m₁ ^ 2 - 2 * y.1.2.1 * m₁ * n₁ + y.1.2.2 * n₁ ^ 2, ?_⟩
        rw [← hrep, hm_eq, hn_eq]; push_cast; ring
      exact Int.natCast_dvd_natCast.mp hZ
    have hw_mem : w ∈ k.divisors :=
      Nat.mem_divisors.mpr ⟨dvd_trans (dvd_pow_self w (by norm_num)) hw2_dvd_k, by omega⟩
    set k₁ := k / w ^ 2
    have hk₁_pos : 1 ≤ k₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hw2_dvd_k) (by positivity)
    have hrep₁ : y.1.1 * m₁ ^ 2 - 2 * y.1.2.1 * m₁ * n₁ + y.1.2.2 * n₁ ^ 2 = (k₁ : ℤ) := by
      have hk_eq : (k : ℤ) = ((w ^ 2 : ℕ) : ℤ) * (k₁ : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hw2_dvd_k).symm
      have h1 : ((w ^ 2 : ℕ) : ℤ) * (y.1.1 * m₁ ^ 2 - 2 * y.1.2.1 * m₁ * n₁ + y.1.2.2 * n₁ ^ 2) =
          ((w ^ 2 : ℕ) : ℤ) * (k₁ : ℤ) := by
        rw [← hk_eq, ← hrep, hm_eq, hn_eq]; push_cast; ring
      exact mul_left_cancel₀ (by positivity : ((w ^ 2 : ℕ) : ℤ) ≠ 0) h1
    have hcop_mn : Int.gcd m₁ n₁ = 1 := by
      have h1 : w * Int.gcd m₁ n₁ = w := by
        have := Int.gcd_mul_left (w : ℤ) m₁ n₁
        rw [← hm_eq, ← hn_eq, Int.natAbs_natCast] at this
        exact this.symm
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < w) (by simpa using h1)
    set s := Int.gcdA m₁ n₁
    set r := Int.gcdB m₁ n₁
    have hbez : m₁ * s + n₁ * r = 1 := by
      have h1 : (1 : ℤ) = m₁ * s + n₁ * r := by simpa [hcop_mn, s, r] using Int.gcd_eq_gcd_ab m₁ n₁
      exact h1.symm
    let M₁ : Matrix (Fin 2) (Fin 2) ℤ := !![m₁, r; -n₁, s]
    have hdet₁ : M₁.det = 1 := by simp [M₁, Matrix.det_fin_two]; linarith
    set q₁ := quadFormPullback y.1.1 y.1.2.1 y.1.2.2 M₁
    have hq₁_A : q₁.1 = (k₁ : ℤ) := by
      simp only [q₁, quadFormPullback, M₁, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val']
      linarith [hrep₁]
    set t : ℤ := -(q₁.2.1 / (k₁ : ℤ))
    let U : Matrix (Fin 2) (Fin 2) ℤ := !![1, t; 0, 1]
    have hdetU : U.det = 1 := by simp [U, Matrix.det_fin_two]
    let M := M₁ * U
    have hdetM : M.det = 1 := by rw [Matrix.det_mul, hdet₁, hdetU, mul_one]
    have hM_col : M *ᵥ ![1, 0] = ![m₁, -n₁] := by
      ext idx; fin_cases idx <;>
        simp [M, M₁, U, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    set q₂ := quadFormPullback y.1.1 y.1.2.1 y.1.2.2 M
    have hq₂_eq : q₂ = quadFormPullback q₁.1 q₁.2.1 q₁.2.2 U :=
      (quadFormPullback_mul y.1.1 y.1.2.1 y.1.2.2 M₁ U).symm
    have hq₂_A : q₂.1 = (k₁ : ℤ) := by
      rw [hq₂_eq]; simp [quadFormPullback, U, hq₁_A]
    have hq₂_B : q₂.2.1 = q₁.2.1 % (k₁ : ℤ) := by
      rw [hq₂_eq]
      simp only [quadFormPullback, U, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        hq₁_A, t]
      have hdiv := Int.mul_ediv_add_emod q₁.2.1 (k₁ : ℤ)
      linarith
    have hq₂_disc : q₂.1 * q₂.2.2 - q₂.2.1 ^ 2 = (a : ℤ) ^ 2 := by
      have := quadFormPullback_disc y.1.1 y.1.2.1 y.1.2.2 M hdetM
      rwa [hdisc_y] at this
    have hb_nn : 0 ≤ q₂.2.1 := by rw [hq₂_B]; exact Int.emod_nonneg _ (by positivity)
    have hb_lt : q₂.2.1 < (k₁ : ℤ) := by rw [hq₂_B]; exact Int.emod_lt_of_pos _ (by positivity)
    set b : ℕ := q₂.2.1.toNat
    have hb_cast : (b : ℤ) = q₂.2.1 := Int.toNat_of_nonneg hb_nn
    have hb_mem : b ∈ quadCongSet k₁ a := by
      unfold quadCongSet
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      have hZ : ((k₁ : ℤ)) ∣ ((b : ℤ) ^ 2 + (a : ℤ) ^ 2) := by
        refine ⟨q₂.2.2, ?_⟩; rw [hb_cast, ← hq₂_A]; linarith
      exact Int.natCast_dvd_natCast.mp (by exact_mod_cast hZ)
    have hq₂_C : q₂.2.2 = ((b : ℤ) ^ 2 + (a : ℤ) ^ 2) / (k₁ : ℤ) := by
      rw [hb_cast]
      have hmul : (k₁ : ℤ) * q₂.2.2 = q₂.2.1 ^ 2 + (a : ℤ) ^ 2 := by rw [← hq₂_A]; linarith
      rw [← hmul, Int.mul_ediv_cancel_left _ (by positivity)]
    refine ⟨w, b, M, hw_mem, hw2_dvd_k, hb_mem, hdetM, hM_col, hwd1, hwd2, ?_⟩
    exact Prod.ext hq₂_A (Prod.ext hb_cast.symm hq₂_C)
  let wbPairs : Finset (ℕ × ℕ) :=
    (k.divisors.filter (fun w ↦ w ^ 2 ∣ k)).biUnion
      (fun w ↦ (quadCongSet (k / w ^ 2) a).image (fun b ↦ (w, b)))
  let boxK : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  have hboxK_card : boxK.card = 2 * K + 1 := by simp only [boxK, Int.card_Icc]; omega
  have hwb_fiber : ∀ wb ∈ wbPairs,
      (img.filter (fun y ↦
        ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∧
          M *ᵥ ![1, 0] = ![y.2.1 / (wb.1 : ℤ), -(y.2.2 / (wb.1 : ℤ))] ∧
          (wb.1 : ℤ) ∣ y.2.1 ∧ (wb.1 : ℤ) ∣ y.2.2 ∧
          quadFormPullback y.1.1 y.1.2.1 y.1.2.2 M =
            (((k / wb.1 ^ 2 : ℕ) : ℤ), (wb.2 : ℤ),
              ((wb.2 : ℤ) ^ 2 + (a : ℤ) ^ 2) / ((k / wb.1 ^ 2 : ℕ) : ℤ)))).card ≤
        (2 * K + 1) ^ 4 := by
    intro wb _
    set S_wb := img.filter (fun y ↦
      ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∧
        M *ᵥ ![1, 0] = ![y.2.1 / (wb.1 : ℤ), -(y.2.2 / (wb.1 : ℤ))] ∧
        (wb.1 : ℤ) ∣ y.2.1 ∧ (wb.1 : ℤ) ∣ y.2.2 ∧
        quadFormPullback y.1.1 y.1.2.1 y.1.2.2 M =
          (((k / wb.1 ^ 2 : ℕ) : ℤ), (wb.2 : ℤ),
            ((wb.2 : ℤ) ^ 2 + (a : ℤ) ^ 2) / ((k / wb.1 ^ 2 : ℕ) : ℤ)))
    by_cases hne : S_wb.Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      have hy₀_img : y₀ ∈ img := (Finset.mem_filter.mp hy₀).1
      obtain ⟨M₀, hM₀_det, _, _, _, hM₀_pb⟩ := (Finset.mem_filter.mp hy₀).2
      obtain ⟨hd₀, ha_lb₀, hA₀_pos, hC₀_pos, hA₀_ub, hC₀_ub, hB₀_ub, _⟩ := hy_props y₀ hy₀_img
      let toQuad : ((ℤ × ℤ × ℤ) × ℤ × ℤ) → (ℤ × ℤ) × (ℤ × ℤ) := fun y ↦
        if h : y ∈ S_wb then
          let M := (Finset.mem_filter.mp h).2.choose
          let Pinv := M₀ * sl2Inv M
          ((Pinv 0 0, Pinv 0 1), (Pinv 1 0, Pinv 1 1))
        else ((0, 0), (0, 0))
      have hinj : Set.InjOn toQuad (S_wb : Set _) := by
        intro y₁ hy₁ y₂ hy₂ heq
        have hy₁' : y₁ ∈ S_wb := hy₁
        have hy₂' : y₂ ∈ S_wb := hy₂
        simp only [toQuad, hy₁', hy₂', ↓reduceDIte, Prod.mk.injEq] at heq
        set M₁ := (Finset.mem_filter.mp hy₁').2.choose
        set M₂ := (Finset.mem_filter.mp hy₂').2.choose
        obtain ⟨hM₁_det, hM₁_col, hd₁1, hd₁2, hM₁_pb⟩ := (Finset.mem_filter.mp hy₁').2.choose_spec
        obtain ⟨hM₂_det, hM₂_col, hd₂1, hd₂2, hM₂_pb⟩ := (Finset.mem_filter.mp hy₂').2.choose_spec
        have hPinv_eq : M₀ * sl2Inv M₁ = M₀ * sl2Inv M₂ := by
          ext r c; fin_cases r <;> fin_cases c
          · exact heq.1.1
          · exact heq.1.2
          · exact heq.2.1
          · exact heq.2.2
        have hM_eq : M₁ = M₂ := by
          have h1 : sl2Inv M₁ = sl2Inv M₂ := by
            have := congr_arg (sl2Inv M₀ * ·) hPinv_eq
            simpa only [← Matrix.mul_assoc, sl2Inv_mul hM₀_det, one_mul] using this
          have h2 : M₁ * sl2Inv M₂ = 1 := by rw [← h1, mul_sl2Inv hM₁_det]
          calc M₁ = M₁ * (sl2Inv M₂ * M₂) := by rw [sl2Inv_mul hM₂_det, mul_one]
            _ = (M₁ * sl2Inv M₂) * M₂ := by rw [Matrix.mul_assoc]
            _ = M₂ := by rw [h2, one_mul]
        have hq_eq : y₁.1 = y₂.1 := by
          have hpb12 : quadFormPullback y₁.1.1 y₁.1.2.1 y₁.1.2.2 M₁ =
              quadFormPullback y₂.1.1 y₂.1.2.1 y₂.1.2.2 M₁ := by
            rw [hM₁_pb, hM_eq, hM₂_pb]
          have hinv1 := congr_arg (fun q ↦ quadFormPullback q.1 q.2.1 q.2.2 (sl2Inv M₁)) hpb12
          rw [quadFormPullback_mul, quadFormPullback_mul, mul_sl2Inv hM₁_det,
            quadFormPullback_one, quadFormPullback_one] at hinv1
          exact hinv1
        have hmn_eq : y₁.2 = y₂.2 := by
          have hcol : ![y₁.2.1 / (wb.1 : ℤ), -(y₁.2.2 / (wb.1 : ℤ))] =
              ![y₂.2.1 / (wb.1 : ℤ), -(y₂.2.2 / (wb.1 : ℤ))] := by
            calc ![y₁.2.1 / (wb.1 : ℤ), -(y₁.2.2 / (wb.1 : ℤ))]
                = M₁ *ᵥ ![1, 0] := hM₁_col.symm
              _ = M₂ *ᵥ ![1, 0] := by rw [hM_eq]
              _ = ![y₂.2.1 / (wb.1 : ℤ), -(y₂.2.2 / (wb.1 : ℤ))] := hM₂_col
          have hm1 : y₁.2.1 / (wb.1 : ℤ) = y₂.2.1 / (wb.1 : ℤ) := congr_fun hcol 0
          have hn1 : y₁.2.2 / (wb.1 : ℤ) = y₂.2.2 / (wb.1 : ℤ) := by
            have := congr_fun hcol 1; simp at this; omega
          exact Prod.ext
            (by rw [← Int.mul_ediv_cancel' hd₁1, ← Int.mul_ediv_cancel' hd₂1, hm1])
            (by rw [← Int.mul_ediv_cancel' hd₁2, ← Int.mul_ediv_cancel' hd₂2, hn1])
        exact Prod.ext hq_eq hmn_eq
      have hsub_box : S_wb.image toQuad ⊆ (boxK ×ˢ boxK) ×ˢ (boxK ×ˢ boxK) := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        simp only [toQuad, hy, ↓reduceDIte]
        set M := (Finset.mem_filter.mp hy).2.choose
        obtain ⟨hM_det, _, _, _, hM_pb⟩ := (Finset.mem_filter.mp hy).2.choose_spec
        obtain ⟨_, _, _, _, hA_ub, hC_ub, _, _⟩ := hy_props y (Finset.mem_filter.mp hy).1
        have hpb : quadFormPullback y₀.1.1 y₀.1.2.1 y₀.1.2.2 (M₀ * sl2Inv M) = y.1 := by
          rw [← quadFormPullback_mul, hM₀_pb, ← hM_pb, quadFormPullback_mul,
            mul_sl2Inv hM_det, quadFormPullback_one]
        have hbd := sl2_equiv_quadForm_entries_le hcCurv hT_pos hCv hd₀ ha_lb₀
          hA₀_pos hC₀_pos hA₀_ub hC₀_ub hB₀_ub hA_ub hC_ub hpb
        have hmem_box : ∀ u : ℤ, u.natAbs ≤ K → u ∈ boxK := fun u hu ↦ by
          simp only [boxK, Finset.mem_Icc]
          have h1 : |u| ≤ (K : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hu
          exact abs_le.mp h1
        exact Finset.mem_product.mpr
          ⟨Finset.mem_product.mpr ⟨hmem_box _ (hbd 0 0), hmem_box _ (hbd 0 1)⟩,
           Finset.mem_product.mpr ⟨hmem_box _ (hbd 1 0), hmem_box _ (hbd 1 1)⟩⟩
      calc S_wb.card = (S_wb.image toQuad).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((boxK ×ˢ boxK) ×ˢ (boxK ×ˢ boxK)).card := Finset.card_le_card hsub_box
        _ = (2 * K + 1) ^ 4 := by simp only [Finset.card_product, hboxK_card]; ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  have himg_cover : img ⊆ wbPairs.biUnion (fun wb ↦
      img.filter (fun y ↦
        ∃ M : Matrix (Fin 2) (Fin 2) ℤ, M.det = 1 ∧
          M *ᵥ ![1, 0] = ![y.2.1 / (wb.1 : ℤ), -(y.2.2 / (wb.1 : ℤ))] ∧
          (wb.1 : ℤ) ∣ y.2.1 ∧ (wb.1 : ℤ) ∣ y.2.2 ∧
          quadFormPullback y.1.1 y.1.2.1 y.1.2.2 M =
            (((k / wb.1 ^ 2 : ℕ) : ℤ), (wb.2 : ℤ),
              ((wb.2 : ℤ) ^ 2 + (a : ℤ) ^ 2) / ((k / wb.1 ^ 2 : ℕ) : ℤ)))) := by
    intro y hy
    obtain ⟨w, b, M, hw_mem, hw2_dvd, hb_mem, hdetM, hM_col, hd1, hd2, hpb⟩ := hex_wbM y hy
    exact Finset.mem_biUnion.mpr ⟨(w, b),
      Finset.mem_biUnion.mpr ⟨w, Finset.mem_filter.mpr ⟨hw_mem, hw2_dvd⟩,
        Finset.mem_image_of_mem _ hb_mem⟩,
      Finset.mem_filter.mpr ⟨hy, M, hdetM, hM_col, hd1, hd2, hpb⟩⟩
  have hwb_card : (wbPairs.card : ℝ) ≤
      (k.divisors.card : ℝ) ^ 2 * Real.sqrt (Nat.gcd k (4 * a ^ 2)) := by
    have h1 : wbPairs.card ≤
        ∑ w ∈ k.divisors.filter (fun w ↦ w ^ 2 ∣ k), (quadCongSet (k / w ^ 2) a).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ ↦ Finset.card_image_le)
    have h1R : (wbPairs.card : ℝ) ≤
        ∑ w ∈ k.divisors.filter (fun w ↦ w ^ 2 ∣ k),
          ((quadCongSet (k / w ^ 2) a).card : ℝ) := by exact_mod_cast h1
    refine h1R.trans ?_
    calc ∑ w ∈ k.divisors.filter (fun w ↦ w ^ 2 ∣ k), ((quadCongSet (k / w ^ 2) a).card : ℝ)
        ≤ ∑ _w ∈ k.divisors.filter (fun w ↦ w ^ 2 ∣ k),
            ((k.divisors.card : ℝ) * Real.sqrt (Nat.gcd k (4 * a ^ 2))) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hwd : w ^ 2 ∣ k := (Finset.mem_filter.mp hw).2
          have hw_pos : 0 < w := Nat.pos_of_ne_zero (by
            intro h0; subst h0; simp at hwd; omega)
          have hk1 : 0 < k / w ^ 2 :=
            Nat.div_pos (Nat.le_of_dvd (by omega) hwd) (by positivity)
          refine (lemma_5_11_cong_count (k / w ^ 2) a hk1).trans ?_
          have hdiv_k : k / w ^ 2 ∣ k := Nat.div_dvd_of_dvd hwd
          have h2p : (2 : ℝ) ^ (k / w ^ 2).primeFactors.card ≤ (k.divisors.card : ℝ) := by
            have hle := Nat.two_pow_card_primeFactors_le_card_divisors (by omega : k / w ^ 2 ≠ 0)
            have hdiv_le : (k / w ^ 2).divisors.card ≤ k.divisors.card :=
              Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hdiv_k)
            exact_mod_cast hle.trans hdiv_le
          have hgcd_pos : 0 < Nat.gcd k (4 * a ^ 2) :=
            Nat.pos_of_ne_zero (by intro h0; have := (Nat.gcd_eq_zero_iff.mp h0).1; omega)
          have hgcd_dvd : Nat.gcd (k / w ^ 2) (a ^ 2) ∣ Nat.gcd k (4 * a ^ 2) :=
            Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) hdiv_k)
              (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left (a ^ 2) 4))
          have hgcd : Real.sqrt (Nat.gcd (k / w ^ 2) (a ^ 2)) ≤
              Real.sqrt (Nat.gcd k (4 * a ^ 2)) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_of_dvd hgcd_pos hgcd_dvd)
          exact mul_le_mul h2p hgcd (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
      _ = (((k.divisors.filter (fun w ↦ w ^ 2 ∣ k)).card : ℝ)) *
            ((k.divisors.card : ℝ) * Real.sqrt (Nat.gcd k (4 * a ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k.divisors.card : ℝ) *
            ((k.divisors.card : ℝ) * Real.sqrt (Nat.gcd k (4 * a ^ 2))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
      _ = (k.divisors.card : ℝ) ^ 2 * Real.sqrt (Nat.gcd k (4 * a ^ 2)) := by ring
  have himg_card : (img.card : ℝ) ≤
      ((2 * K + 1 : ℕ) : ℝ) ^ 4 * (k.divisors.card : ℝ) ^ 2 *
        Real.sqrt (Nat.gcd k (4 * a ^ 2)) := by
    have hnat : img.card ≤ wbPairs.card * (2 * K + 1) ^ 4 :=
      (Finset.card_le_card himg_cover).trans
        (Finset.card_biUnion_le.trans ((Finset.sum_le_sum hwb_fiber).trans (by simp)))
    have hR : (img.card : ℝ) ≤ (wbPairs.card : ℝ) * ((2 * K + 1 : ℕ) : ℝ) ^ 4 := by
      exact_mod_cast hnat
    calc (img.card : ℝ) ≤ (wbPairs.card : ℝ) * ((2 * K + 1 : ℕ) : ℝ) ^ 4 := hR
      _ ≤ ((k.divisors.card : ℝ) ^ 2 * Real.sqrt (Nat.gcd k (4 * a ^ 2))) *
            ((2 * K + 1 : ℕ) : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hwb_card (by positivity)
      _ = _ := by ring
  calc (fiber.card : ℝ) ≤ 4 * ((apollonianSpinBall R₁).card : ℝ) * (img.card : ℝ) := hfiber_le_img
    _ ≤ 4 * ((apollonianSpinBall R₁).card : ℝ) *
          (((2 * K + 1 : ℕ) : ℝ) ^ 4 * (k.divisors.card : ℝ) ^ 2 *
            Real.sqrt (Nat.gcd k (4 * a ^ 2))) :=
        mul_le_mul_of_nonneg_left himg_card (by positivity)
    _ = _ := by ring

/-- Helper: sum over a union of nonneg terms is bounded by the sum of the two sums. -/
private lemma finset_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

/-- Four-quadrant extension of `prop_5_14_divisor_sum` to `[-L, L]^2 \ {(0, 0)}`. -/
private lemma section9_quadrant_divisor_sum_le (A B C : ℤ) (a L : ℕ) (ha1 : 1 ≤ a) (hL : 1 ≤ L)
    (hprim : Int.gcd A (Int.gcd B C) = 1) (hdisc : A * C - B ^ 2 = (a : ℤ) ^ 2) :
    let box := Finset.Icc (-(L : ℤ)) (L : ℤ)
    ∑ mn ∈ (box ×ˢ box).filter (fun mn ↦ mn ≠ (0, 0)),
        Real.sqrt (Nat.gcd (A * mn.1 ^ 2 - 2 * B * mn.1 * mn.2 + C * mn.2 ^ 2).natAbs
          (4 * a ^ 2)) ≤
      4 * ((4 * a ^ 2).divisors.card : ℝ) *
        (2 * ((L + 1 : ℕ) : ℝ) ^ 2 + 6 * (a : ℝ) * ((L + 1 : ℕ) : ℝ)) := by
  classical
  intro box
  set nzBox := (box ×ˢ box).filter (fun mn ↦ mn ≠ (0, 0))
  set Rbox := Finset.range (L + 1) ×ˢ Finset.range (L + 1)
  have hcov : nzBox ⊆
      Rbox.image (fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))) ∪
      Rbox.image (fun p ↦ (-(p.1 : ℤ), -(p.2 : ℤ))) ∪
      Rbox.image (fun p ↦ ((p.1 : ℤ), -(p.2 : ℤ))) ∪
      Rbox.image (fun p ↦ (-(p.1 : ℤ), (p.2 : ℤ))) := by
    intro mn hmn
    have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmn).1).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hmn).1).2
    have hmem : (mn.1.natAbs, mn.2.natAbs) ∈ Rbox :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    rcases le_or_gt 0 mn.1 with hm1 | hm1 <;> rcases le_or_gt 0 mn.2 with hm2 | hm2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨_, hmem, Prod.ext (Int.natAbs_of_nonneg hm1)
          (Int.natAbs_of_nonneg hm2)⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hmem, Prod.ext (Int.natAbs_of_nonneg hm1) (by omega)⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hmem, Prod.ext (by omega) (Int.natAbs_of_nonneg hm2)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hmem, Prod.ext (by omega) (by omega)⟩)))
  let g : ℤ × ℤ → ℝ := fun mn ↦
    Real.sqrt (Nat.gcd (A * mn.1 ^ 2 - 2 * B * mn.1 * mn.2 + C * mn.2 ^ 2).natAbs (4 * a ^ 2))
  have hgnn : ∀ mn, 0 ≤ g mn := fun _ ↦ Real.sqrt_nonneg _
  set I1 := Rbox.image (fun p ↦ ((p.1 : ℤ), (p.2 : ℤ)))
  set I2 := Rbox.image (fun p ↦ (-(p.1 : ℤ), -(p.2 : ℤ)))
  set I3 := Rbox.image (fun p ↦ ((p.1 : ℤ), -(p.2 : ℤ)))
  set I4 := Rbox.image (fun p ↦ (-(p.1 : ℤ), (p.2 : ℤ)))
  have hsum_cov : ∑ mn ∈ nzBox, g mn ≤
      ∑ p ∈ Rbox, g ((p.1 : ℤ), (p.2 : ℤ)) +
      ∑ p ∈ Rbox, g (-(p.1 : ℤ), -(p.2 : ℤ)) +
      ∑ p ∈ Rbox, g ((p.1 : ℤ), -(p.2 : ℤ)) +
      ∑ p ∈ Rbox, g (-(p.1 : ℤ), (p.2 : ℤ)) := by
    have h1 : ∑ mn ∈ nzBox, g mn ≤ ∑ mn ∈ I1 ∪ I2 ∪ I3 ∪ I4, g mn :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov (fun mn _ _ ↦ hgnn mn)
    have h2 := finset_sum_union_le (I1 ∪ I2 ∪ I3) I4 g hgnn
    have h3 := finset_sum_union_le (I1 ∪ I2) I3 g hgnn
    have h4 := finset_sum_union_le I1 I2 g hgnn
    have hi1 : ∑ mn ∈ I1, g mn ≤ ∑ p ∈ Rbox, g ((p.1 : ℤ), (p.2 : ℤ)) :=
      Finset.sum_image_le_of_nonneg (fun _ _ ↦ hgnn _)
    have hi2 : ∑ mn ∈ I2, g mn ≤ ∑ p ∈ Rbox, g (-(p.1 : ℤ), -(p.2 : ℤ)) :=
      Finset.sum_image_le_of_nonneg (fun _ _ ↦ hgnn _)
    have hi3 : ∑ mn ∈ I3, g mn ≤ ∑ p ∈ Rbox, g ((p.1 : ℤ), -(p.2 : ℤ)) :=
      Finset.sum_image_le_of_nonneg (fun _ _ ↦ hgnn _)
    have hi4 : ∑ mn ∈ I4, g mn ≤ ∑ p ∈ Rbox, g (-(p.1 : ℤ), (p.2 : ℤ)) :=
      Finset.sum_image_le_of_nonneg (fun _ _ ↦ hgnn _)
    linarith
  have hp1 := prop_5_14_divisor_sum A B C a (L + 1) ha1 (by omega) hprim hdisc
  have hprim_neg : Int.gcd A (Int.gcd (-B) C) = 1 := by simpa [Int.gcd] using hprim
  have hdisc_neg : A * C - (-B) ^ 2 = (a : ℤ) ^ 2 := by simpa using hdisc
  have hp2 := prop_5_14_divisor_sum A (-B) C a (L + 1) ha1 (by omega) hprim_neg hdisc_neg
  have heq1 : ∑ p ∈ Rbox, g (-(p.1 : ℤ), -(p.2 : ℤ)) = ∑ p ∈ Rbox, g ((p.1 : ℤ), (p.2 : ℤ)) :=
    Finset.sum_congr rfl fun p _ ↦ by dsimp only [g]; congr 4; ring
  have heq2 : ∑ p ∈ Rbox, g (-(p.1 : ℤ), (p.2 : ℤ)) = ∑ p ∈ Rbox, g ((p.1 : ℤ), -(p.2 : ℤ)) :=
    Finset.sum_congr rfl fun p _ ↦ by dsimp only [g]; congr 4; ring
  have heq3 : ∑ p ∈ Rbox, g ((p.1 : ℤ), -(p.2 : ℤ)) =
      ∑ p ∈ Rbox, Real.sqrt (Nat.gcd (A * (p.1 : ℤ) ^ 2 -
        2 * (-B) * (p.1 : ℤ) * (p.2 : ℤ) + C * (p.2 : ℤ) ^ 2).natAbs (4 * a ^ 2)) :=
    Finset.sum_congr rfl fun p _ ↦ by dsimp only [g]; congr 4; ring
  linarith

/-- **Section 9 Nonzero Diagonal Collision Count (`eq:eqeq` on `[-L, L]^2 \ {(0,0)}`)**:
for a fixed `p ∈ Eact` with curvature `a = (v 0).natAbs ≥ 1` and primitive form `(A, B, C)`,
bounds the total number of tuples `(m, n, p', m', n')` with `|m|, |n|, |m'|, |n'| ≤ L`,
`(m, n) ≠ (0, 0)`, `p' ∈ Eact`, `a' = a`, and `f(m, -n) = f'(m', -n')`. -/
theorem section9_diag_eq_collision_count_le
    {v₀ : Fin 4 → ℤ} (hdesc : descartesForm v₀ = 0)
    (hprim : ∀ p, Nat.Prime p → ∃ j : Fin 4, ¬ (p : ℤ) ∣ v₀ j)
    (hsum : 0 < v₀ 0 + v₀ 1 + v₀ 2 + v₀ 3) (hneg : ∃ i₀ : Fin 4, v₀ i₀ < 0)
    {cCurv R₁ R₂ C_v ε : ℝ} (hcCurv : 0 < cCurv) (hCv : 1 ≤ C_v) (hε : 0 < ε)
    {Eact : Finset ({x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂})}
    (hEact_sub : Eact ⊆ spinProdEnsemble R₁ R₂)
    (hact_lb : ∀ p' ∈ Eact, (1 / 2 : ℝ) * cCurv * Real.exp (R₁ + R₂) <
      ((spinProdMat R₁ R₂ p' *ᵥ v₀) 0 : ℝ))
    (hcurv_ub : ∀ p' ∈ Eact, ∀ j : Fin 4,
      |((spinProdMat R₁ R₂ p' *ᵥ v₀) j : ℝ)| ≤ C_v * Real.exp (R₁ + R₂))
    {p : {x // x ∈ apollonianSpinBall R₁} × {x // x ∈ apollonianSpinBall R₂}} (hp : p ∈ Eact)
    (L : ℕ) (hL : 1 ≤ L) :
    let v := spinProdMat R₁ R₂ p *ᵥ v₀
    let a := (v 0).natAbs
    let K : ℕ := Nat.ceil ((4 * C_v / cCurv) * (1 + 16 * C_v ^ 2 / cCurv ^ 2))
    let C_τ : ℝ := Nat.divisorRpowBoundConst ε
    let box := Finset.Icc (-(L : ℤ)) (L : ℤ)
    let S := ((box ×ˢ box).filter (fun mn ↦ mn ≠ (0, 0))) ×ˢ (Eact ×ˢ (box ×ˢ box))
    ((S.filter (fun z ↦
      let v' := spinProdMat R₁ R₂ z.2.1 *ᵥ v₀
      v' 0 = v 0 ∧
      parabolicA v * z.1.1 ^ 2 - 2 * parabolicB v * z.1.1 * z.1.2 +
        parabolicC v * z.1.2 ^ 2 =
      parabolicA v' * z.2.2.1 ^ 2 - 2 * parabolicB v' * z.2.2.1 * z.2.2.2 +
        parabolicC v' * z.2.2.2 ^ 2)).card : ℝ) ≤
      16 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 * ((apollonianSpinBall R₁).card : ℝ) *
        (C_τ * (8 * C_v * Real.exp (R₁ + R₂) * (L : ℝ) ^ 2) ^ ε) ^ 2 *
        ((4 * a ^ 2).divisors.card : ℝ) *
        (2 * ((L + 1 : ℕ) : ℝ) ^ 2 + 6 * (a : ℝ) * ((L + 1 : ℕ) : ℝ)) := by
  classical
  intro v a K C_τ box S
  have hT_pos : 0 < Real.exp (R₁ + R₂) := Real.exp_pos _
  have hmon := spinProdMat_mem_apollonianMonoid R₁ R₂ p
  have hdv : descartesForm v = 0 := apollonianMonoid_preserves_descartesForm_s9 hmon hdesc
  have hsv : 0 < v 0 + v 1 + v 2 + v 3 := apollonianMonoid_preserves_pos_cone_s9 hmon hdesc hsum
  have ha_pos : 0 < v 0 := by
    have := hact_lb p hp
    have : (0 : ℝ) < (v 0 : ℝ) := lt_trans (by positivity) this
    exact_mod_cast this
  have ha_cast : (a : ℤ) = v 0 := Int.natAbs_of_nonneg ha_pos.le
  have ha1 : 1 ≤ a := by omega
  obtain ⟨hA_pos, hC_pos⟩ := parabolicAC_pos_of_pos_cone hdv hsv ha_pos
  have hdisc_v : parabolicA v * parabolicC v - parabolicB v ^ 2 = (a : ℤ) ^ 2 := by
    rw [ha_cast]; exact parabolicQuad_disc hdv
  have hprim_v : Int.gcd (parabolicA v) (Int.gcd (parabolicB v) (parabolicC v)) = 1 := by
    have hv_p := apollonianMonoid_preserves_prim hmon hprim
    by_contra hne
    set g := Int.gcd (parabolicA v) (Int.gcd (parabolicB v) (parabolicC v))
    have hg0 : g ≠ 0 := by
      intro h0; have := (Int.gcd_eq_zero_iff.mp h0).1; omega
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hq_eq := parabolic_gcd_eq_one_of_prim hdv hv_p q
    have hqA : q ∣ (parabolicA v).natAbs :=
      dvd_trans hq_dvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _))
    have hqBC : q ∣ (Int.gcd (parabolicB v) (parabolicC v)) :=
      dvd_trans hq_dvd (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
    have hqB : q ∣ (parabolicB v).natAbs :=
      dvd_trans hqBC (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left _ _))
    have hqC : q ∣ (parabolicC v).natAbs :=
      dvd_trans hqBC (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))
    have hq_all : q ∣ Nat.gcd (parabolicA v).natAbs
        (Nat.gcd (parabolicB v).natAbs (Nat.gcd (parabolicC v).natAbs q)) :=
      Nat.dvd_gcd hqA (Nat.dvd_gcd hqB (Nat.dvd_gcd hqC dvd_rfl))
    rw [hq_eq] at hq_all
    exact hq_prime.not_dvd_one hq_all
  have hAR : (0 : ℝ) < (parabolicA v : ℝ) := by exact_mod_cast hA_pos
  have hCR : (0 : ℝ) < (parabolicC v : ℝ) := by exact_mod_cast hC_pos
  have hA_ub : (parabolicA v : ℝ) ≤ 2 * C_v * Real.exp (R₁ + R₂) := by
    have hu0 := (abs_le.mp (hcurv_ub p hp 0)).2
    have hu1 := (abs_le.mp (hcurv_ub p hp 1)).2
    unfold parabolicA; push_cast; linarith
  have hC_ub : (parabolicC v : ℝ) ≤ 2 * C_v * Real.exp (R₁ + R₂) := by
    have hu0 := (abs_le.mp (hcurv_ub p hp 0)).2
    have hu2 := (abs_le.mp (hcurv_ub p hp 2)).2
    unfold parabolicC; push_cast; linarith
  have hB_ub : |(parabolicB v : ℝ)| ≤ 2 * C_v * Real.exp (R₁ + R₂) := by
    have h1 : (parabolicA v : ℝ) * (parabolicC v : ℝ) - (parabolicB v : ℝ) ^ 2 = (a : ℝ) ^ 2 := by
      exact_mod_cast hdisc_v
    have hAC : (parabolicA v : ℝ) * (parabolicC v : ℝ) ≤ (2 * C_v * Real.exp (R₁ + R₂)) ^ 2 := by
      rw [sq]; exact mul_le_mul hA_ub hC_ub hCR.le (by positivity)
    have hsq : (parabolicB v : ℝ) ^ 2 ≤ (2 * C_v * Real.exp (R₁ + R₂)) ^ 2 := by
      linarith [sq_nonneg (a : ℝ), h1, hAC]
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have hCτ_nn : 0 ≤ C_τ := by
    have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε 1
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at h1
    dsimp only [C_τ]; linarith
  set nzBox := (box ×ˢ box).filter (fun mn ↦ mn ≠ (0, 0))
  have hcard_eq : ((S.filter (fun z ↦
      let v' := spinProdMat R₁ R₂ z.2.1 *ᵥ v₀
      v' 0 = v 0 ∧
      parabolicA v * z.1.1 ^ 2 - 2 * parabolicB v * z.1.1 * z.1.2 +
        parabolicC v * z.1.2 ^ 2 =
      parabolicA v' * z.2.2.1 ^ 2 - 2 * parabolicB v' * z.2.2.1 * z.2.2.2 +
        parabolicC v' * z.2.2.2 ^ 2)).card : ℝ) =
      ∑ mn ∈ nzBox, (((Eact ×ˢ (box ×ˢ box)).filter (fun x ↦
        let v' := spinProdMat R₁ R₂ x.1 *ᵥ v₀
        v' 0 = (a : ℤ) ∧
        parabolicA v' * x.2.1 ^ 2 - 2 * parabolicB v' * x.2.1 * x.2.2 +
          parabolicC v' * x.2.2 ^ 2 =
        parabolicA v * mn.1 ^ 2 - 2 * parabolicB v * mn.1 * mn.2 +
          parabolicC v * mn.2 ^ 2)).card : ℝ) := by
    have hnat : (S.filter (fun z ↦
        let v' := spinProdMat R₁ R₂ z.2.1 *ᵥ v₀
        v' 0 = v 0 ∧
        parabolicA v * z.1.1 ^ 2 - 2 * parabolicB v * z.1.1 * z.1.2 +
          parabolicC v * z.1.2 ^ 2 =
        parabolicA v' * z.2.2.1 ^ 2 - 2 * parabolicB v' * z.2.2.1 * z.2.2.2 +
          parabolicC v' * z.2.2.2 ^ 2)).card =
        ∑ mn ∈ nzBox, ((Eact ×ˢ (box ×ˢ box)).filter (fun x ↦
          let v' := spinProdMat R₁ R₂ x.1 *ᵥ v₀
          v' 0 = (a : ℤ) ∧
          parabolicA v' * x.2.1 ^ 2 - 2 * parabolicB v' * x.2.1 * x.2.2 +
            parabolicC v' * x.2.2 ^ 2 =
          parabolicA v * mn.1 ^ 2 - 2 * parabolicB v * mn.1 * mn.2 +
            parabolicC v * mn.2 ^ 2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun mn _ ↦ ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [ha_cast, eq_comm]
    exact_mod_cast hnat
  rw [hcard_eq]
  have hper_mn : ∀ mn ∈ nzBox,
      (((Eact ×ˢ (box ×ˢ box)).filter (fun x ↦
        let v' := spinProdMat R₁ R₂ x.1 *ᵥ v₀
        v' 0 = (a : ℤ) ∧
        parabolicA v' * x.2.1 ^ 2 - 2 * parabolicB v' * x.2.1 * x.2.2 +
          parabolicC v' * x.2.2 ^ 2 =
        parabolicA v * mn.1 ^ 2 - 2 * parabolicB v * mn.1 * mn.2 +
          parabolicC v * mn.2 ^ 2)).card : ℝ) ≤
      4 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 * ((apollonianSpinBall R₁).card : ℝ) *
        (C_τ * (8 * C_v * Real.exp (R₁ + R₂) * (L : ℝ) ^ 2) ^ ε) ^ 2 *
        Real.sqrt (Nat.gcd (parabolicA v * mn.1 ^ 2 - 2 * parabolicB v * mn.1 * mn.2 +
          parabolicC v * mn.2 ^ 2).natAbs (4 * a ^ 2)) := by
    intro mn hmn
    have hmn_box := Finset.mem_product.mp (Finset.mem_filter.mp hmn).1
    have hmn_ne : mn ≠ (0, 0) := (Finset.mem_filter.mp hmn).2
    set val : ℤ := parabolicA v * mn.1 ^ 2 - 2 * parabolicB v * mn.1 * mn.2 +
      parabolicC v * mn.2 ^ 2
    have hval_pos : 0 < val := by
      have h1 : parabolicA v * val =
          (parabolicA v * mn.1 - parabolicB v * mn.2) ^ 2 + (a : ℤ) ^ 2 * mn.2 ^ 2 := by
        dsimp only [val]
        rw [← hdisc_v]; ring
      have h2 : 0 < parabolicA v * val := by
        by_cases hm2 : mn.2 = 0
        · have hm1 : mn.1 ≠ 0 := fun h ↦ hmn_ne (Prod.ext h hm2)
          rw [h1, hm2]
          simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, add_zero]
          exact sq_pos_of_ne_zero (mul_ne_zero hA_pos.ne' hm1)
        · rw [h1]
          have hpos1 : 0 ≤ (parabolicA v * mn.1 - parabolicB v * mn.2) ^ 2 := sq_nonneg _
          have hpos2 : 0 < (a : ℤ) ^ 2 * mn.2 ^ 2 :=
            mul_pos (sq_pos_of_pos (by omega : (0 : ℤ) < (a : ℤ))) (sq_pos_of_ne_zero hm2)
          linarith
      by_contra hle; push Not at hle
      have : parabolicA v * val ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA_pos.le hle
      omega
    set k : ℕ := val.natAbs
    have hk_cast : (k : ℤ) = val := Int.natAbs_of_nonneg hval_pos.le
    have hk_pos : 1 ≤ k := by omega
    have hfib := quadForm_rep_fiber_card_le hdesc hsum hneg hcCurv hCv hEact_sub hact_lb
      hcurv_ub a k L ha1 hk_pos
    simp only [hk_cast] at hfib
    have hm_abs : |(mn.1 : ℝ)| ≤ (L : ℝ) := by
      have := Finset.mem_Icc.mp hmn_box.1
      exact abs_le.mpr ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    have hn_abs : |(mn.2 : ℝ)| ≤ (L : ℝ) := by
      have := Finset.mem_Icc.mp hmn_box.2
      exact abs_le.mpr ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    have hk_ub : (k : ℝ) ≤ 8 * C_v * Real.exp (R₁ + R₂) * (L : ℝ) ^ 2 := by
      have h1 : (k : ℝ) = (parabolicA v : ℝ) * (mn.1 : ℝ) ^ 2 -
          2 * (parabolicB v : ℝ) * (mn.1 : ℝ) * (mn.2 : ℝ) +
          (parabolicC v : ℝ) * (mn.2 : ℝ) ^ 2 := by exact_mod_cast hk_cast
      have hm2 : (mn.1 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm_abs 2
      have hn2 : (mn.2 : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hn_abs 2
      have hAm : (parabolicA v : ℝ) * (mn.1 : ℝ) ^ 2 ≤ 2 * C_v * Real.exp (R₁ + R₂) * (L : ℝ) ^ 2 :=
        mul_le_mul hA_ub hm2 (sq_nonneg _) (by positivity)
      have hCn : (parabolicC v : ℝ) * (mn.2 : ℝ) ^ 2 ≤ 2 * C_v * Real.exp (R₁ + R₂) * (L : ℝ) ^ 2 :=
        mul_le_mul hC_ub hn2 (sq_nonneg _) (by positivity)
      have hmn_abs : |2 * (parabolicB v : ℝ) * (mn.1 : ℝ) * (mn.2 : ℝ)| ≤
          4 * C_v * Real.exp (R₁ + R₂) * (L : ℝ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1' : 2 * |(parabolicB v : ℝ)| * |(mn.1 : ℝ)| * |(mn.2 : ℝ)| ≤
            2 * (2 * C_v * Real.exp (R₁ + R₂)) * (L : ℝ) * (L : ℝ) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hB_ub (by norm_num))
            hm_abs (abs_nonneg _) (by positivity)) hn_abs (abs_nonneg _) (by positivity)
        linarith
      have hmid := (abs_le.mp hmn_abs).1
      linarith
    have hτk : (k.divisors.card : ℝ) ≤
        C_τ * (8 * C_v * Real.exp (R₁ + R₂) * (L : ℝ) ^ 2) ^ ε :=
      (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε k).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hk_ub hε.le) hCτ_nn)
    refine hfib.trans ?_
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hτk 2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by positivity)) (Real.sqrt_nonneg _)
  have hquad_sum := section9_quadrant_divisor_sum_le
    (parabolicA v) (parabolicB v) (parabolicC v) a L ha1 hL hprim_v hdisc_v
  calc ∑ mn ∈ nzBox, _
      ≤ ∑ mn ∈ nzBox,
          (4 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 * ((apollonianSpinBall R₁).card : ℝ) *
            (C_τ * (8 * C_v * Real.exp (R₁ + R₂) * (L : ℝ) ^ 2) ^ ε) ^ 2 *
            Real.sqrt (Nat.gcd (parabolicA v * mn.1 ^ 2 - 2 * parabolicB v * mn.1 * mn.2 +
              parabolicC v * mn.2 ^ 2).natAbs (4 * a ^ 2))) := Finset.sum_le_sum hper_mn
    _ = 4 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 * ((apollonianSpinBall R₁).card : ℝ) *
          (C_τ * (8 * C_v * Real.exp (R₁ + R₂) * (L : ℝ) ^ 2) ^ ε) ^ 2 *
          ∑ mn ∈ nzBox, Real.sqrt (Nat.gcd (parabolicA v * mn.1 ^ 2 -
            2 * parabolicB v * mn.1 * mn.2 + parabolicC v * mn.2 ^ 2).natAbs (4 * a ^ 2)) := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * ((2 * K + 1 : ℕ) : ℝ) ^ 4 * ((apollonianSpinBall R₁).card : ℝ) *
          (C_τ * (8 * C_v * Real.exp (R₁ + R₂) * (L : ℝ) ^ 2) ^ ε) ^ 2 *
          (4 * ((4 * a ^ 2).divisors.card : ℝ) *
            (2 * ((L + 1 : ℕ) : ℝ) ^ 2 + 6 * (a : ℝ) * ((L + 1 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hquad_sum (by positivity)
    _ = _ := by ring

end Papers.arxiv_1205_4416

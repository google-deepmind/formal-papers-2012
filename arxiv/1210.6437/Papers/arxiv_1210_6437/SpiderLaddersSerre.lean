/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.SpiderLadders

import Mathlib.Tactic.Linarith

/-!
# Divided-Power Serre and $E/F$ Commutation Relations on Multi-Strand Upward Webs

Proves:
1. Multi-strand divided-power Serre relations (Eq. (5.5) of `arXiv:1210.6437v4`) for
   `spiderTensorLadderF` (`spiderTensorLadder_serre_F`) and `spiderTensorLadderE`
   (`spiderTensorLadder_serre_E`) on `spiderUpTensor K q n k`, reducing to
   `Spider.serre_web_divided`, `Spider.serre_web_divided_F010`,
   `Spider.serre_web_divided_F101`, and `Spider.serre_web_divided_E101`.
2. Commutativity of $E_{p'}^{(s)}$ and $F_p^{(r)}$ for all `p ≠ p'`
   (`spiderTensorLadder_comm_EF`), covering both adjacent rungs (Eqs. (5.1)–(5.2)) and distant
   isotopy.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory TauCeti

namespace Papers.arxiv_1210_6437

universe u

section SpiderTensorSerre

variable {K : Type u} [Field K] {q : K}

private theorem eqToIso_tensor3 {n : ℕ} {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (T : Spider K q n) :
    (eqToIso (show Spider.strandObj K q n a₁ .up ⊗
        (Spider.strandObj K q n b₁ .up ⊗ (Spider.strandObj K q n c₁ .up ⊗ T)) =
      Spider.strandObj K q n a₂ .up ⊗
        (Spider.strandObj K q n b₂ .up ⊗ (Spider.strandObj K q n c₂ .up ⊗ T)) by
      rw [ha, hb, hc])).hom =
      (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) ha)).hom ⊗ₘ
        ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) hb)).hom ⊗ₘ
          ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) hc)).hom ⊗ₘ 𝟙 T)) := by
  subst ha hb hc; simp

/-! ### 1. Multi-Strand Divided-Power Serre Relations (Eq. (5.5)) -/

theorem natWeight_serreF_eq1 {m : ℕ} (k : Fin m → ℕ) (p p' : Fin (m - 1))
    (hadj : p.val + 1 = p'.val ∨ p'.val + 1 = p.val)
    (hbd : p.val + 1 = p'.val → 1 ≤ k ⟨p.val + 1, by omega⟩ ∧ 1 ≤ k ⟨p'.val + 1, by omega⟩)
    (hbd' : p'.val + 1 = p.val → 2 ≤ k ⟨p.val + 1, by omega⟩)
    (h1 : 1 ≤ k ⟨p'.val + 1, by omega⟩) :
    natWeightAddR (natWeightAddR k p' 1) p 2 =
      natWeightAddR (natWeightAddR (natWeightAddR k p 1) p' 1) p 1 := by
  ext j; simp only [natWeightAddR_apply, Fin.ext_iff]
  rcases hadj with h | h
  · have ⟨hb1, _⟩ := hbd h
    have hkeq : k ⟨p.val + 1, by omega⟩ = k ⟨p'.val, by omega⟩ := congrArg k (Fin.ext h)
    have hpne : p.val ≠ p'.val := by omega
    have hpne2 : p'.val + 1 ≠ p.val := by omega
    by_cases c1 : j.val = p.val + 1
    · simp only [c1, h, show p'.val ≠ p'.val + 1 by omega, ↓reduceIte]; omega
    · by_cases c2 : j.val = p.val
      · simp only [c2, hpne, hpne2.symm, show p.val ≠ p.val + 1 by omega, ↓reduceIte]
      · by_cases c3 : j.val = p'.val + 1
        · simp only [c3, show p'.val + 1 ≠ p.val + 1 by omega, hpne2, ↓reduceIte]
        · simp only [c1, c2, c3, show j.val ≠ p'.val by omega, ↓reduceIte]
  · have _ := hbd' h
    have hkeq : k ⟨p'.val + 1, by omega⟩ = k ⟨p.val, by omega⟩ := congrArg k (Fin.ext h)
    have hpne : p.val ≠ p'.val := by omega
    have hpne2 : p.val + 1 ≠ p'.val := by omega
    by_cases c1 : j.val = p.val + 1
    · simp only [c1, show p.val + 1 ≠ p'.val + 1 by omega, hpne2, ↓reduceIte]; omega
    · by_cases c2 : j.val = p.val
      · simp only [c2, ← h, show p'.val + 1 ≠ p'.val + 1 + 1 by omega, ↓reduceIte]; omega
      · by_cases c3 : j.val = p'.val
        · simp only [c3, show p'.val ≠ p'.val + 1 by omega, show p'.val ≠ p.val + 1 by omega,
            hpne.symm, ↓reduceIte]
        · simp only [c1, c2, c3, show j.val ≠ p'.val + 1 by omega, ↓reduceIte]

theorem natWeight_serreF_eq2 {m : ℕ} (k : Fin m → ℕ) (p p' : Fin (m - 1))
    (hadj : p.val + 1 = p'.val ∨ p'.val + 1 = p.val)
    (hbd : p.val + 1 = p'.val → 1 ≤ k ⟨p.val + 1, by omega⟩ ∧ 1 ≤ k ⟨p'.val + 1, by omega⟩)
    (hbd' : p'.val + 1 = p.val → 2 ≤ k ⟨p.val + 1, by omega⟩)
    (h2 : 2 ≤ k ⟨p.val + 1, by omega⟩) :
    natWeightAddR (natWeightAddR k p 2) p' 1 =
      natWeightAddR (natWeightAddR (natWeightAddR k p 1) p' 1) p 1 := by
  ext j; simp only [natWeightAddR_apply, Fin.ext_iff]
  rcases hadj with h | h
  · have ⟨hb1, _⟩ := hbd h
    have hkeq : k ⟨p.val + 1, by omega⟩ = k ⟨p'.val, by omega⟩ := congrArg k (Fin.ext h)
    have hpne : p.val ≠ p'.val := by omega
    have hpne2 : p'.val + 1 ≠ p.val := by omega
    by_cases c1 : j.val = p.val + 1
    · simp only [c1, h, show p'.val ≠ p'.val + 1 by omega, ↓reduceIte]; omega
    · by_cases c2 : j.val = p.val
      · simp only [c2, hpne, hpne2.symm, show p.val ≠ p.val + 1 by omega, ↓reduceIte]
      · by_cases c3 : j.val = p'.val + 1
        · simp only [c3, show p'.val + 1 ≠ p.val + 1 by omega, hpne2, ↓reduceIte]
        · simp only [c1, c2, c3, show j.val ≠ p'.val by omega, ↓reduceIte]
  · have _ := hbd' h
    have hkeq : k ⟨p'.val + 1, by omega⟩ = k ⟨p.val, by omega⟩ := congrArg k (Fin.ext h)
    have hpne : p.val ≠ p'.val := by omega
    have hpne2 : p.val + 1 ≠ p'.val := by omega
    by_cases c1 : j.val = p.val + 1
    · simp only [c1, show p.val + 1 ≠ p'.val + 1 by omega, hpne2, ↓reduceIte]; omega
    · by_cases c2 : j.val = p.val
      · simp only [c2, ← h, show p'.val + 1 ≠ p'.val + 1 + 1 by omega, ↓reduceIte]; omega
      · by_cases c3 : j.val = p'.val
        · simp only [c3, show p'.val ≠ p'.val + 1 by omega, show p'.val ≠ p.val + 1 by omega,
            hpne.symm, ↓reduceIte]
        · simp only [c1, c2, c3, show j.val ≠ p'.val + 1 by omega, ↓reduceIte]

theorem natWeight_serreE_eq1 {m : ℕ} (k : Fin m → ℕ) (p p' : Fin (m - 1))
    (hadj : p.val + 1 = p'.val ∨ p'.val + 1 = p.val)
    (hbd : p.val + 1 = p'.val → 2 ≤ k ⟨p.val, by omega⟩)
    (hbd' : p'.val + 1 = p.val → 1 ≤ k ⟨p'.val, by omega⟩ ∧ 1 ≤ k ⟨p.val, by omega⟩)
    (h1 : 1 ≤ k ⟨p'.val, by omega⟩) :
    natWeightSubR (natWeightSubR k p' 1) p 2 =
      natWeightSubR (natWeightSubR (natWeightSubR k p 1) p' 1) p 1 := by
  ext j; simp only [natWeightSubR_apply, Fin.ext_iff]
  rcases hadj with h | h
  · have _ := hbd h
    have hkeq : k ⟨p.val + 1, by omega⟩ = k ⟨p'.val, by omega⟩ := congrArg k (Fin.ext h)
    have hpne : p.val ≠ p'.val := by omega
    have hpne2 : p'.val + 1 ≠ p.val := by omega
    by_cases c1 : j.val = p.val + 1
    · simp only [c1, h, show p'.val ≠ p'.val + 1 by omega, ↓reduceIte]; omega
    · by_cases c2 : j.val = p.val
      · simp only [c2, hpne, hpne2.symm, show p.val ≠ p.val + 1 by omega, ↓reduceIte]; omega
      · by_cases c3 : j.val = p'.val + 1
        · simp only [c3, show p'.val + 1 ≠ p.val + 1 by omega, hpne2, ↓reduceIte]
        · simp only [c1, c2, c3, show j.val ≠ p'.val by omega, ↓reduceIte]
  · have ⟨_, hb1⟩ := hbd' h
    have hkeq : k ⟨p'.val + 1, by omega⟩ = k ⟨p.val, by omega⟩ := congrArg k (Fin.ext h)
    have hpne : p.val ≠ p'.val := by omega
    have hpne2 : p.val + 1 ≠ p'.val := by omega
    by_cases c1 : j.val = p.val + 1
    · simp only [c1, show p.val + 1 ≠ p'.val + 1 by omega, hpne2, ↓reduceIte]
    · by_cases c2 : j.val = p.val
      · simp only [c2, ← h, show p'.val + 1 ≠ p'.val + 1 + 1 by omega, ↓reduceIte]; omega
      · by_cases c3 : j.val = p'.val
        · simp only [c3, show p'.val ≠ p'.val + 1 by omega, show p'.val ≠ p.val + 1 by omega,
            hpne.symm, ↓reduceIte]
        · simp only [c1, c2, c3, show j.val ≠ p'.val + 1 by omega, ↓reduceIte]

theorem natWeight_serreE_eq2 {m : ℕ} (k : Fin m → ℕ) (p p' : Fin (m - 1))
    (hadj : p.val + 1 = p'.val ∨ p'.val + 1 = p.val)
    (hbd : p.val + 1 = p'.val → 2 ≤ k ⟨p.val, by omega⟩)
    (hbd' : p'.val + 1 = p.val → 1 ≤ k ⟨p'.val, by omega⟩ ∧ 1 ≤ k ⟨p.val, by omega⟩)
    (h2 : 2 ≤ k ⟨p.val, by omega⟩) :
    natWeightSubR (natWeightSubR k p 2) p' 1 =
      natWeightSubR (natWeightSubR (natWeightSubR k p 1) p' 1) p 1 := by
  ext j; simp only [natWeightSubR_apply, Fin.ext_iff]
  rcases hadj with h | h
  · have _ := hbd h
    have hkeq : k ⟨p.val + 1, by omega⟩ = k ⟨p'.val, by omega⟩ := congrArg k (Fin.ext h)
    have hpne : p.val ≠ p'.val := by omega
    have hpne2 : p'.val + 1 ≠ p.val := by omega
    by_cases c1 : j.val = p.val + 1
    · simp only [c1, h, show p'.val ≠ p'.val + 1 by omega, ↓reduceIte]; omega
    · by_cases c2 : j.val = p.val
      · simp only [c2, hpne, hpne2.symm, show p.val ≠ p.val + 1 by omega, ↓reduceIte]; omega
      · by_cases c3 : j.val = p'.val + 1
        · simp only [c3, show p'.val + 1 ≠ p.val + 1 by omega, hpne2, ↓reduceIte]
        · simp only [c1, c2, c3, show j.val ≠ p'.val by omega, ↓reduceIte]
  · have ⟨_, hb1⟩ := hbd' h
    have hkeq : k ⟨p'.val + 1, by omega⟩ = k ⟨p.val, by omega⟩ := congrArg k (Fin.ext h)
    have hpne : p.val ≠ p'.val := by omega
    have hpne2 : p.val + 1 ≠ p'.val := by omega
    by_cases c1 : j.val = p.val + 1
    · simp only [c1, show p.val + 1 ≠ p'.val + 1 by omega, hpne2, ↓reduceIte]
    · by_cases c2 : j.val = p.val
      · simp only [c2, ← h, show p'.val + 1 ≠ p'.val + 1 + 1 by omega, ↓reduceIte]; omega
      · by_cases c3 : j.val = p'.val
        · simp only [c3, show p'.val ≠ p'.val + 1 by omega, show p'.val ≠ p.val + 1 by omega,
            hpne.symm, ↓reduceIte]
        · simp only [c1, c2, c3, show j.val ≠ p'.val + 1 by omega, ↓reduceIte]

private theorem spiderTensorLadder_serre_F_01 (hq : IsGenericQuantumParameter q) {n m : ℕ}
    (k : Fin (m + 3) → ℕ) (hk : ∀ j, k j ≤ n)
    (ha2 : k 0 + 2 ≤ n) (hb1 : 1 ≤ k 1) (hc1 : 1 ≤ k 2) :
    spiderTensorLadderF K q n k ⟨0, Nat.succ_pos _⟩ 1 ≫
      spiderTensorLadderF K q n (natWeightAddR k ⟨0, Nat.succ_pos _⟩ 1) ⟨1, by omega⟩ 1 ≫
      spiderTensorLadderF K q n
        (natWeightAddR (natWeightAddR k ⟨0, Nat.succ_pos _⟩ 1) ⟨1, by omega⟩ 1)
        ⟨0, Nat.succ_pos _⟩ 1 =
    (if h1 : 1 ≤ k 2 ∧ k 1 + 1 ≤ n then
      spiderTensorLadderF K q n k ⟨1, by omega⟩ 1 ≫
        spiderTensorLadderF K q n (natWeightAddR k ⟨1, by omega⟩ 1) ⟨0, Nat.succ_pos _⟩ 2 ≫
        (eqToIso (congrArg (spiderUpTensor K q n)
          (natWeight_serreF_eq1 k ⟨0, Nat.succ_pos _⟩ ⟨1, by omega⟩ (Or.inl rfl)
            (fun _ ↦ ⟨hb1, hc1⟩) (fun h ↦ by dsimp only at h; omega) h1.left))).hom
    else 0) +
    (if h2 : 2 ≤ k 1 ∧ k 0 + 2 ≤ n then
      spiderTensorLadderF K q n k ⟨0, Nat.succ_pos _⟩ 2 ≫
        spiderTensorLadderF K q n (natWeightAddR k ⟨0, Nat.succ_pos _⟩ 2) ⟨1, by omega⟩ 1 ≫
        (eqToIso (congrArg (spiderUpTensor K q n)
          (natWeight_serreF_eq2 k ⟨0, Nat.succ_pos _⟩ ⟨1, by omega⟩ (Or.inl rfl)
            (fun _ ↦ ⟨hb1, hc1⟩) (fun h ↦ by dsimp only at h; omega) h2.left))).hom
    else 0) := by
  set T := spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ)
  -- Unfold `spiderTensorLadderF` and `natWeightAddR` on the leading three strands.
  change ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
    (Spider.strandObj K q n (k 0 + 1) .up ◁ ((α_ _ _ T).inv ≫
      (Spider.ladderF K q n (k 1 - 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
    ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0 + 1) (k 1 - 1 + 1) 1 ▷ _) ≫ (α_ _ _ _).hom) =
    (if h1 : 1 ≤ k 2 ∧ k 1 + 1 ≤ n then
      (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderF K q n (k 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1 + 1) 2 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (eqToIso (show Spider.strandObj K q n (k 0 + 2) .up ⊗
          (Spider.strandObj K q n (k 1 + 1 - 2) .up ⊗ (Spider.strandObj K q n (k 2 - 1) .up ⊗ T)) =
        Spider.strandObj K q n (k 0 + 1 + 1) .up ⊗
          (Spider.strandObj K q n (k 1 - 1 + 1 - 1) .up ⊗
            (Spider.strandObj K q n (k 2 - 1) .up ⊗ T)) by
        have h_a : k 0 + 2 = k 0 + 1 + 1 := by omega
        have h_b : k 1 + 1 - 2 = k 1 - 1 + 1 - 1 := by omega
        rw [h_a, h_b])).hom
    else 0) +
    (if h2 : 2 ≤ k 1 ∧ k 0 + 2 ≤ n then
      ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) 2 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 + 2) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderF K q n (k 1 - 2) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      (eqToIso (show Spider.strandObj K q n (k 0 + 2) .up ⊗
          (Spider.strandObj K q n (k 1 - 2 + 1) .up ⊗ (Spider.strandObj K q n (k 2 - 1) .up ⊗ T)) =
        Spider.strandObj K q n (k 0 + 1 + 1) .up ⊗
          (Spider.strandObj K q n (k 1 - 1 + 1 - 1) .up ⊗
            (Spider.strandObj K q n (k 2 - 1) .up ⊗ T)) by
        have h_a : k 0 + 2 = k 0 + 1 + 1 := by omega
        have h_b : k 1 - 2 + 1 = k 1 - 1 + 1 - 1 := by omega
        rw [h_a, h_b])).hom
    else 0)
  apply eq_of_iso_conj (isoThreeRaw (k 0) (k 1) (k 2) T)
    (isoThreeRaw (k 0 + 1 + 1) (k 1 - 1 + 1 - 1) (k 2 - 1) T)
  rw [Preadditive.add_comp, Preadditive.comp_add]
  have hL : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 + 1) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderF K q n (k 1 - 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0 + 1) (k 1 - 1 + 1) 1 ▷ _) ≫ (α_ _ _ _).hom)) ≫
      (isoThreeRaw (k 0 + 1 + 1) (k 1 - 1 + 1 - 1) (k 2 - 1) T).hom =
      (Spider.ladderF0 K q n (k 0) (k 1) (k 2) 1 ≫
        Spider.ladderF1 K q n (k 0 + 1) (k 1 - 1) (k 2) 1 ≫
        Spider.ladderF0 K q n (k 0 + 1) (k 1 - 1 + 1) (k 2 - 1) 1) ▷ T := by
    rw [iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0 + 1) (k 1 - 1) (k 2) T)
        (isoThreeRaw (k 0 + 1) (k 1 - 1 + 1) (k 2 - 1) T)
        (isoThreeRaw (k 0 + 1 + 1) (k 1 - 1 + 1 - 1) (k 2 - 1) T),
      isoThreeRaw_conj_0 (Spider.ladderF K q n (k 0) (k 1) 1),
      isoThreeRaw_conj_1 (Spider.ladderF K q n (k 1 - 1) (k 2) 1),
      isoThreeRaw_conj_0 (Spider.ladderF K q n (k 0 + 1) (k 1 - 1 + 1) 1),
      ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
  have hR1 : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (if h1 : 1 ≤ k 2 ∧ k 1 + 1 ≤ n then
        (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
          (Spider.ladderF K q n (k 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
        ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1 + 1) 2 ▷ _) ≫ (α_ _ _ _).hom) ≫
        (eqToIso (show Spider.strandObj K q n (k 0 + 2) .up ⊗
            (Spider.strandObj K q n (k 1 + 1 - 2) .up ⊗
              (Spider.strandObj K q n (k 2 - 1) .up ⊗ T)) =
          Spider.strandObj K q n (k 0 + 1 + 1) .up ⊗
            (Spider.strandObj K q n (k 1 - 1 + 1 - 1) .up ⊗
              (Spider.strandObj K q n (k 2 - 1) .up ⊗ T)) by
          have h_a : k 0 + 2 = k 0 + 1 + 1 := by omega
          have h_b : k 1 + 1 - 2 = k 1 - 1 + 1 - 1 := by omega
          rw [h_a, h_b])).hom
      else 0) ≫ (isoThreeRaw (k 0 + 1 + 1) (k 1 - 1 + 1 - 1) (k 2 - 1) T).hom =
      (Spider.ladderF1 K q n (k 0) (k 1) (k 2) 1 ≫
        Spider.ladderF0 K q n (k 0) (k 1 + 1) (k 2 - 1) 2 ≫
        (((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso rfl).hom)) ▷ T := by
    by_cases h1 : 1 ≤ k 2 ∧ k 1 + 1 ≤ n
    · rw [dite_eq_left_of_eq_true (eq_true h1),
        eqToIso_tensor3 (show k 0 + 2 = k 0 + 1 + 1 by omega)
          (show k 1 + 1 - 2 = k 1 - 1 + 1 - 1 by omega) (rfl : k 2 - 1 = k 2 - 1) T,
        iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0) (k 1 + 1) (k 2 - 1) T)
          (isoThreeRaw (k 0 + 2) (k 1 + 1 - 2) (k 2 - 1) T)
          (isoThreeRaw (k 0 + 1 + 1) (k 1 - 1 + 1 - 1) (k 2 - 1) T),
        isoThreeRaw_conj_1 (Spider.ladderF K q n (k 1) (k 2) 1),
        isoThreeRaw_conj_0 (Spider.ladderF K q n (k 0) (k 1 + 1) 2),
        isoThreeRaw_conj_eq (show k 0 + 2 = k 0 + 1 + 1 by omega)
          (show k 1 + 1 - 2 = k 1 - 1 + 1 - 1 by omega) rfl T,
        ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false h1), Limits.zero_comp, Limits.comp_zero]
      have hz : Spider.ladderF1 K q n (k 0) (k 1) (k 2) 1 = 0 := by
        unfold Spider.ladderF1; rw [Spider.ladderF_eq_zero (by omega)]; simp
      rw [hz, Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight]
  have hR2 : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (if h2 : 2 ≤ k 1 ∧ k 0 + 2 ≤ n then
        ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) 2 ▷ _) ≫ (α_ _ _ _).hom) ≫
        (Spider.strandObj K q n (k 0 + 2) .up ◁ ((α_ _ _ T).inv ≫
          (Spider.ladderF K q n (k 1 - 2) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
        (eqToIso (show Spider.strandObj K q n (k 0 + 2) .up ⊗
            (Spider.strandObj K q n (k 1 - 2 + 1) .up ⊗
              (Spider.strandObj K q n (k 2 - 1) .up ⊗ T)) =
          Spider.strandObj K q n (k 0 + 1 + 1) .up ⊗
            (Spider.strandObj K q n (k 1 - 1 + 1 - 1) .up ⊗
              (Spider.strandObj K q n (k 2 - 1) .up ⊗ T)) by
          have h_a : k 0 + 2 = k 0 + 1 + 1 := by omega
          have h_b : k 1 - 2 + 1 = k 1 - 1 + 1 - 1 := by omega
          rw [h_a, h_b])).hom
      else 0) ≫ (isoThreeRaw (k 0 + 1 + 1) (k 1 - 1 + 1 - 1) (k 2 - 1) T).hom =
      (if hb2 : 2 ≤ k 1 then
        Spider.ladderF0 K q n (k 0) (k 1) (k 2) 2 ≫
          Spider.ladderF1 K q n (k 0 + 2) (k 1 - 2) (k 2) 1 ≫
          (((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
            (eqToIso rfl).hom)
      else 0) ▷ T := by
    by_cases hb2 : 2 ≤ k 1
    · have h2 : 2 ≤ k 1 ∧ k 0 + 2 ≤ n := ⟨hb2, ha2⟩
      rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true hb2),
        eqToIso_tensor3 (show k 0 + 2 = k 0 + 1 + 1 by omega)
          (show k 1 - 2 + 1 = k 1 - 1 + 1 - 1 by omega) (rfl : k 2 - 1 = k 2 - 1) T,
        iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0 + 2) (k 1 - 2) (k 2) T)
          (isoThreeRaw (k 0 + 2) (k 1 - 2 + 1) (k 2 - 1) T)
          (isoThreeRaw (k 0 + 1 + 1) (k 1 - 1 + 1 - 1) (k 2 - 1) T),
        isoThreeRaw_conj_0 (Spider.ladderF K q n (k 0) (k 1) 2),
        isoThreeRaw_conj_1 (Spider.ladderF K q n (k 1 - 2) (k 2) 1),
        isoThreeRaw_conj_eq (show k 0 + 2 = k 0 + 1 + 1 by omega)
          (show k 1 - 2 + 1 = k 1 - 1 + 1 - 1 by omega) rfl T,
        ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
    · have h2 : ¬ (2 ≤ k 1 ∧ k 0 + 2 ≤ n) := fun h ↦ hb2 h.left
      rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false hb2)]
      simp
  rw [hL, hR1, hR2, ← MonoidalPreadditive.add_whiskerRight]
  congr 1
  have hser := Spider.serre_web_divided_F010 (K := K) (q := q) (n := n) hq
    (k 0) (k 1) (k 2) (hk 0) (hk 1) (hk 2)
  have hpost := congrArg (· ≫ (((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
      (show k 0 + 2 = k 0 + 1 + 1 by omega))).hom ⊗ₘ
    (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
      (show k 1 - 1 = k 1 - 1 + 1 - 1 by omega))).hom) ⊗ₘ (eqToIso rfl).hom)) hser
  simp only [eqToIso.hom, eqToHom_refl, tensorHom_id, MonoidalCategory.id_whiskerRight,
    Category.comp_id] at hpost
  rw [hpost]; congr 1
  · simp only [eqToIso.hom, eqToHom_refl, tensorHom_id, MonoidalCategory.id_whiskerRight,
      Category.comp_id]
  · split_ifs
    · simp only [eqToIso.hom, eqToHom_refl, tensorHom_id]
    · rfl

private theorem spiderTensorLadder_serre_F_10 (hq : IsGenericQuantumParameter q) {n m : ℕ}
    (k : Fin (m + 3) → ℕ) (hk : ∀ j, k j ≤ n)
    (ha1 : k 0 + 1 ≤ n) (_hb1 : k 1 + 1 ≤ n) (hc2 : 2 ≤ k 2) :
    spiderTensorLadderF K q n k ⟨1, by omega⟩ 1 ≫
      spiderTensorLadderF K q n (natWeightAddR k ⟨1, by omega⟩ 1) ⟨0, Nat.succ_pos _⟩ 1 ≫
      spiderTensorLadderF K q n
        (natWeightAddR (natWeightAddR k ⟨1, by omega⟩ 1) ⟨0, Nat.succ_pos _⟩ 1)
        ⟨1, by omega⟩ 1 =
    (if h1 : 1 ≤ k 1 ∧ k 0 + 1 ≤ n then
      spiderTensorLadderF K q n k ⟨0, Nat.succ_pos _⟩ 1 ≫
        spiderTensorLadderF K q n (natWeightAddR k ⟨0, Nat.succ_pos _⟩ 1) ⟨1, by omega⟩ 2 ≫
        (eqToIso (congrArg (spiderUpTensor K q n)
          (natWeight_serreF_eq1 k ⟨1, by omega⟩ ⟨0, Nat.succ_pos _⟩ (Or.inr rfl)
            (fun h ↦ by dsimp only at h; omega) (fun _ ↦ hc2) h1.left))).hom
    else 0) +
    (if h2 : 2 ≤ k 2 ∧ k 1 + 2 ≤ n then
      spiderTensorLadderF K q n k ⟨1, by omega⟩ 2 ≫
        spiderTensorLadderF K q n (natWeightAddR k ⟨1, by omega⟩ 2) ⟨0, Nat.succ_pos _⟩ 1 ≫
        (eqToIso (congrArg (spiderUpTensor K q n)
          (natWeight_serreF_eq2 k ⟨1, by omega⟩ ⟨0, Nat.succ_pos _⟩ (Or.inr rfl)
            (fun h ↦ by dsimp only at h; omega) (fun _ ↦ hc2) h2.left))).hom
    else 0) := by
  set T := spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ)
  -- Unfold `spiderTensorLadderF` and `natWeightAddR` on the leading three strands.
  change (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
      (Spider.ladderF K q n (k 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
    ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1 + 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
    (Spider.strandObj K q n (k 0 + 1) .up ◁ ((α_ _ _ T).inv ≫
      (Spider.ladderF K q n (k 1 + 1 - 1) (k 2 - 1) 1 ▷ T) ≫ (α_ _ _ T).hom)) =
    (if h1 : 1 ≤ k 1 ∧ k 0 + 1 ≤ n then
      ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 + 1) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderF K q n (k 1 - 1) (k 2) 2 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      (eqToIso (show Spider.strandObj K q n (k 0 + 1) .up ⊗
          (Spider.strandObj K q n (k 1 - 1 + 2) .up ⊗ (Spider.strandObj K q n (k 2 - 2) .up ⊗ T)) =
        Spider.strandObj K q n (k 0 + 1) .up ⊗
          (Spider.strandObj K q n (k 1 + 1 - 1 + 1) .up ⊗
            (Spider.strandObj K q n (k 2 - 1 - 1) .up ⊗ T)) by
        have h_b : k 1 - 1 + 2 = k 1 + 1 - 1 + 1 := by omega
        have h_c : k 2 - 2 = k 2 - 1 - 1 := by omega
        rw [h_b, h_c])).hom
    else 0) +
    (if h2 : 2 ≤ k 2 ∧ k 1 + 2 ≤ n then
      (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderF K q n (k 1) (k 2) 2 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1 + 2) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (eqToIso (show Spider.strandObj K q n (k 0 + 1) .up ⊗
          (Spider.strandObj K q n (k 1 + 2 - 1) .up ⊗ (Spider.strandObj K q n (k 2 - 2) .up ⊗ T)) =
        Spider.strandObj K q n (k 0 + 1) .up ⊗
          (Spider.strandObj K q n (k 1 + 1 - 1 + 1) .up ⊗
            (Spider.strandObj K q n (k 2 - 1 - 1) .up ⊗ T)) by
        have h_b : k 1 + 2 - 1 = k 1 + 1 - 1 + 1 := by omega
        have h_c : k 2 - 2 = k 2 - 1 - 1 := by omega
        rw [h_b, h_c])).hom
    else 0)
  apply eq_of_iso_conj (isoThreeRaw (k 0) (k 1) (k 2) T)
    (isoThreeRaw (k 0 + 1) (k 1 + 1 - 1 + 1) (k 2 - 1 - 1) T)
  rw [Preadditive.add_comp, Preadditive.comp_add]
  have hL : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      ((Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderF K q n (k 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1 + 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 + 1) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderF K q n (k 1 + 1 - 1) (k 2 - 1) 1 ▷ T) ≫ (α_ _ _ T).hom))) ≫
      (isoThreeRaw (k 0 + 1) (k 1 + 1 - 1 + 1) (k 2 - 1 - 1) T).hom =
      (Spider.ladderF1 K q n (k 0) (k 1) (k 2) 1 ≫
        Spider.ladderF0 K q n (k 0) (k 1 + 1) (k 2 - 1) 1 ≫
        Spider.ladderF1 K q n (k 0 + 1) (k 1 + 1 - 1) (k 2 - 1) 1) ▷ T := by
    rw [iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0) (k 1 + 1) (k 2 - 1) T)
        (isoThreeRaw (k 0 + 1) (k 1 + 1 - 1) (k 2 - 1) T)
        (isoThreeRaw (k 0 + 1) (k 1 + 1 - 1 + 1) (k 2 - 1 - 1) T),
      isoThreeRaw_conj_1 (Spider.ladderF K q n (k 1) (k 2) 1),
      isoThreeRaw_conj_0 (Spider.ladderF K q n (k 0) (k 1 + 1) 1),
      isoThreeRaw_conj_1 (Spider.ladderF K q n (k 1 + 1 - 1) (k 2 - 1) 1),
      ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
  have hR1 : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (if h1 : 1 ≤ k 1 ∧ k 0 + 1 ≤ n then
        ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
        (Spider.strandObj K q n (k 0 + 1) .up ◁ ((α_ _ _ T).inv ≫
          (Spider.ladderF K q n (k 1 - 1) (k 2) 2 ▷ T) ≫ (α_ _ _ T).hom)) ≫
        (eqToIso (show Spider.strandObj K q n (k 0 + 1) .up ⊗
            (Spider.strandObj K q n (k 1 - 1 + 2) .up ⊗
              (Spider.strandObj K q n (k 2 - 2) .up ⊗ T)) =
          Spider.strandObj K q n (k 0 + 1) .up ⊗
            (Spider.strandObj K q n (k 1 + 1 - 1 + 1) .up ⊗
              (Spider.strandObj K q n (k 2 - 1 - 1) .up ⊗ T)) by
          have h_b : k 1 - 1 + 2 = k 1 + 1 - 1 + 1 := by omega
          have h_c : k 2 - 2 = k 2 - 1 - 1 := by omega
          rw [h_b, h_c])).hom
      else 0) ≫ (isoThreeRaw (k 0 + 1) (k 1 + 1 - 1 + 1) (k 2 - 1 - 1) T).hom =
      (if hb0 : 1 ≤ k 1 then
        Spider.ladderF0 K q n (k 0) (k 1) (k 2) 1 ≫
          Spider.ladderF1 K q n (k 0 + 1) (k 1 - 1) (k 2) 2 ≫
          (((eqToIso rfl).hom ⊗ₘ
            (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
            (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom)
      else 0) ▷ T := by
    by_cases hb0 : 1 ≤ k 1
    · have h1 : 1 ≤ k 1 ∧ k 0 + 1 ≤ n := ⟨hb0, ha1⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hb0),
        eqToIso_tensor3 rfl (show k 1 - 1 + 2 = k 1 + 1 - 1 + 1 by omega)
          (show k 2 - 2 = k 2 - 1 - 1 by omega) T,
        iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0 + 1) (k 1 - 1) (k 2) T)
          (isoThreeRaw (k 0 + 1) (k 1 - 1 + 2) (k 2 - 2) T)
          (isoThreeRaw (k 0 + 1) (k 1 + 1 - 1 + 1) (k 2 - 1 - 1) T),
        isoThreeRaw_conj_0 (Spider.ladderF K q n (k 0) (k 1) 1),
        isoThreeRaw_conj_1 (Spider.ladderF K q n (k 1 - 1) (k 2) 2),
        isoThreeRaw_conj_eq rfl (show k 1 - 1 + 2 = k 1 + 1 - 1 + 1 by omega)
          (show k 2 - 2 = k 2 - 1 - 1 by omega) T,
        ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
    · have h1 : ¬ (1 ≤ k 1 ∧ k 0 + 1 ≤ n) := fun h ↦ hb0 h.left
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false hb0)]
      simp
  have hR2 : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (if h2 : 2 ≤ k 2 ∧ k 1 + 2 ≤ n then
        (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
          (Spider.ladderF K q n (k 1) (k 2) 2 ▷ T) ≫ (α_ _ _ T).hom)) ≫
        ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1 + 2) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
        (eqToIso (show Spider.strandObj K q n (k 0 + 1) .up ⊗
            (Spider.strandObj K q n (k 1 + 2 - 1) .up ⊗
              (Spider.strandObj K q n (k 2 - 2) .up ⊗ T)) =
          Spider.strandObj K q n (k 0 + 1) .up ⊗
            (Spider.strandObj K q n (k 1 + 1 - 1 + 1) .up ⊗
              (Spider.strandObj K q n (k 2 - 1 - 1) .up ⊗ T)) by
          have h_b : k 1 + 2 - 1 = k 1 + 1 - 1 + 1 := by omega
          have h_c : k 2 - 2 = k 2 - 1 - 1 := by omega
          rw [h_b, h_c])).hom
      else 0) ≫ (isoThreeRaw (k 0 + 1) (k 1 + 1 - 1 + 1) (k 2 - 1 - 1) T).hom =
      (Spider.ladderF1 K q n (k 0) (k 1) (k 2) 2 ≫
        Spider.ladderF0 K q n (k 0) (k 1 + 2) (k 2 - 2) 1 ≫
        (((eqToIso rfl).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom)) ▷ T := by
    by_cases h2 : 2 ≤ k 2 ∧ k 1 + 2 ≤ n
    · rw [dite_eq_left_of_eq_true (eq_true h2),
        eqToIso_tensor3 rfl (show k 1 + 2 - 1 = k 1 + 1 - 1 + 1 by omega)
          (show k 2 - 2 = k 2 - 1 - 1 by omega) T,
        iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0) (k 1 + 2) (k 2 - 2) T)
          (isoThreeRaw (k 0 + 1) (k 1 + 2 - 1) (k 2 - 2) T)
          (isoThreeRaw (k 0 + 1) (k 1 + 1 - 1 + 1) (k 2 - 1 - 1) T),
        isoThreeRaw_conj_1 (Spider.ladderF K q n (k 1) (k 2) 2),
        isoThreeRaw_conj_0 (Spider.ladderF K q n (k 0) (k 1 + 2) 1),
        isoThreeRaw_conj_eq rfl (show k 1 + 2 - 1 = k 1 + 1 - 1 + 1 by omega)
          (show k 2 - 2 = k 2 - 1 - 1 by omega) T,
        ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false h2), Limits.zero_comp, Limits.comp_zero]
      have hz : Spider.ladderF1 K q n (k 0) (k 1) (k 2) 2 = 0 := by
        unfold Spider.ladderF1; rw [Spider.ladderF_eq_zero (by omega)]; simp
      rw [hz, Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight]
  rw [hL, hR1, hR2, ← MonoidalPreadditive.add_whiskerRight]
  congr 1
  have hser := (Spider.serre_web_divided_F101 (K := K) (q := q) (n := n) hq
    (k 0) (k 1) (k 2) (hk 0) (hk 1) (hk 2)).trans (add_comm _ _)
  simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id,
    MonoidalCategory.id_whiskerRight, Category.comp_id]
  refine hser.trans ?_; congr 1
  split_ifs
  · simp only [eqToIso.hom, id_tensorHom]
  · rfl

/-- Eq. (5.5) divided-power Serre relation for $F$ on `spiderUpTensor`
($F_p F_{p'} F_p = F_{p'} F_p^{(2)} + F_p^{(2)} F_{p'}$ for $|p - p'| = 1$). -/
theorem spiderTensorLadder_serre_F (hq : IsGenericQuantumParameter q) {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ) (_hk : ∀ j, k j ≤ n) (p p' : Fin (m - 1))
      (hadj : p.val + 1 = p'.val ∨ p'.val + 1 = p.val)
      (hbd : p.val + 1 = p'.val →
        k ⟨p.val, by omega⟩ + 2 ≤ n ∧ 1 ≤ k ⟨p.val + 1, by omega⟩ ∧ 1 ≤ k ⟨p'.val + 1, by omega⟩)
      (hbd' : p'.val + 1 = p.val →
        k ⟨p'.val, by omega⟩ + 1 ≤ n ∧ k ⟨p.val, by omega⟩ + 1 ≤ n ∧ 2 ≤ k ⟨p.val + 1, by omega⟩),
      spiderTensorLadderF K q n k p 1 ≫
        spiderTensorLadderF K q n (natWeightAddR k p 1) p' 1 ≫
        spiderTensorLadderF K q n (natWeightAddR (natWeightAddR k p 1) p' 1) p 1 =
      (if h1 : 1 ≤ k ⟨p'.val + 1, by omega⟩ ∧ k ⟨p'.val, by omega⟩ + 1 ≤ n then
        spiderTensorLadderF K q n k p' 1 ≫
          spiderTensorLadderF K q n (natWeightAddR k p' 1) p 2 ≫
          (eqToIso (congrArg (spiderUpTensor K q n)
            (natWeight_serreF_eq1 k p p' hadj (fun h ↦ ⟨(hbd h).right.left, (hbd h).right.right⟩)
              (fun h ↦ (hbd' h).right.right) h1.left))).hom
      else 0) +
      (if h2 : 2 ≤ k ⟨p.val + 1, by omega⟩ ∧ k ⟨p.val, by omega⟩ + 2 ≤ n then
        spiderTensorLadderF K q n k p 2 ≫
          spiderTensorLadderF K q n (natWeightAddR k p 2) p' 1 ≫
          (eqToIso (congrArg (spiderUpTensor K q n)
            (natWeight_serreF_eq2 k p p' hadj (fun h ↦ ⟨(hbd h).right.left, (hbd h).right.right⟩)
              (fun h ↦ (hbd' h).right.right) h2.left))).hom
      else 0) := by
  intro m
  induction m with
  | zero => intro _ _ p; exact Fin.elim0 p
  | succ m ih_m =>
    cases m with
    | zero => intro _ _ p; exact Fin.elim0 p
    | succ m =>
      intro k hk p p' hadj hbd hbd'
      rcases p with ⟨_ | i, hi⟩ <;> rcases p' with ⟨_ | j, hj⟩
      · omega
      · cases j with
        | zero =>
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          obtain ⟨ha2, hb1, hc1⟩ := hbd rfl
          exact spiderTensorLadder_serre_F_01 hq k hk ha2 hb1 hc1
        | succ _ => dsimp only at hadj; omega
      · cases i with
        | zero =>
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          obtain ⟨ha1, hb1, hc2⟩ := hbd' rfl
          exact spiderTensorLadder_serre_F_10 hq k hk ha1 hb1 hc2
        | succ _ => dsimp only at hadj; omega
      · let pi : Fin (m + 1 - 1) := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        let pj : Fin (m + 1 - 1) := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        have hadj' : pi.val + 1 = pj.val ∨ pj.val + 1 = pi.val := by dsimp [pi, pj] at hadj ⊢; omega
        have hbd_s : pi.val + 1 = pj.val →
            k (⟨pi.val, by omega⟩ : Fin (m + 1)).succ + 2 ≤ n ∧
              1 ≤ k (⟨pi.val + 1, by omega⟩ : Fin (m + 1)).succ ∧
              1 ≤ k (⟨pj.val + 1, by omega⟩ : Fin (m + 1)).succ :=
          fun h ↦ hbd (by dsimp [pi, pj] at h ⊢; omega)
        have hbd'_s : pj.val + 1 = pi.val →
            k (⟨pj.val, by omega⟩ : Fin (m + 1)).succ + 1 ≤ n ∧
              k (⟨pi.val, by omega⟩ : Fin (m + 1)).succ + 1 ≤ n ∧
              2 ≤ k (⟨pi.val + 1, by omega⟩ : Fin (m + 1)).succ :=
          fun h ↦ hbd' (by dsimp [pi, pj] at h ⊢; omega)
        have ih := ih_m (fun t ↦ k t.succ) (fun t ↦ hk t.succ) pi pj hadj' hbd_s hbd'_s
        have hcon := congrArg (Spider.strandObj K q n (k 0) .up ◁ ·) ih
        rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
          MonoidalPreadditive.whiskerLeft_add] at hcon
        refine hcon.trans ?_
        congr 1
        · by_cases h1 : 1 ≤ k ⟨j + 1 + 1, by omega⟩ ∧ k ⟨j + 1, by omega⟩ + 1 ≤ n
          · have h1' : 1 ≤ k (⟨pj.val + 1, by omega⟩ : Fin (m + 1)).succ ∧
                k (⟨pj.val, by omega⟩ : Fin (m + 1)).succ + 1 ≤ n := h1
            have heq1 := natWeight_serreF_eq1 (fun t ↦ k t.succ) pi pj hadj'
              (fun h ↦ ⟨(hbd_s h).right.left, (hbd_s h).right.right⟩)
              (fun h ↦ (hbd'_s h).right.right) h1'.left
            rw [dite_eq_left_of_eq_true (eq_true h1)]
            have hstep : Spider.strandObj K q n (k 0) .up ◁
                (if h : 1 ≤ k (⟨pj.val + 1, by omega⟩ : Fin (m + 1)).succ ∧
                    k (⟨pj.val, by omega⟩ : Fin (m + 1)).succ + 1 ≤ n then
                  spiderTensorLadderF K q n (fun t ↦ k t.succ) pj 1 ≫
                    spiderTensorLadderF K q n
                      (natWeightAddR (fun t ↦ k t.succ) pj 1) pi 2 ≫
                    (eqToIso (congrArg (spiderUpTensor K q n)
                      (natWeight_serreF_eq1 (fun t ↦ k t.succ) pi pj hadj'
                        (fun h ↦ ⟨(hbd_s h).right.left, (hbd_s h).right.right⟩)
                        (fun h ↦ (hbd'_s h).right.right) h.left))).hom
                else 0) =
                (Spider.strandObj K q n (k 0) .up ◁
                  spiderTensorLadderF K q n (fun t ↦ k t.succ) pj 1) ≫
                (Spider.strandObj K q n (k 0) .up ◁
                  spiderTensorLadderF K q n
                    (natWeightAddR (fun t ↦ k t.succ) pj 1) pi 2) ≫
                (eqToIso (show Spider.strandObj K q n (k 0) .up ⊗
                    spiderUpTensor K q n
                      (natWeightAddR (natWeightAddR (fun t ↦ k t.succ) pj 1) pi 2) =
                  Spider.strandObj K q n (k 0) .up ⊗
                    spiderUpTensor K q n
                      (natWeightAddR (natWeightAddR (natWeightAddR (fun t ↦ k t.succ)
                        pi 1) pj 1) pi 1) by rw [heq1])).hom := by
              rw [dite_eq_left_of_eq_true (eq_true h1'), MonoidalCategory.whiskerLeft_comp,
                MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToIso_cons (k 0) heq1]
            exact hstep
          · have h1' : ¬ (1 ≤ k (⟨pj.val + 1, by omega⟩ : Fin (m + 1)).succ ∧
                k (⟨pj.val, by omega⟩ : Fin (m + 1)).succ + 1 ≤ n) := h1
            rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_right_of_eq_false (eq_false h1),
              MonoidalPreadditive.whiskerLeft_zero]; rfl
        · by_cases h2 : 2 ≤ k ⟨i + 1 + 1, by omega⟩ ∧ k ⟨i + 1, by omega⟩ + 2 ≤ n
          · have h2' : 2 ≤ k (⟨pi.val + 1, by omega⟩ : Fin (m + 1)).succ ∧
                k (⟨pi.val, by omega⟩ : Fin (m + 1)).succ + 2 ≤ n := h2
            have heq2 := natWeight_serreF_eq2 (fun t ↦ k t.succ) pi pj hadj'
              (fun h ↦ ⟨(hbd_s h).right.left, (hbd_s h).right.right⟩)
              (fun h ↦ (hbd'_s h).right.right) h2'.left
            rw [dite_eq_left_of_eq_true (eq_true h2)]
            have hstep : Spider.strandObj K q n (k 0) .up ◁
                (if h : 2 ≤ k (⟨pi.val + 1, by omega⟩ : Fin (m + 1)).succ ∧
                    k (⟨pi.val, by omega⟩ : Fin (m + 1)).succ + 2 ≤ n then
                  spiderTensorLadderF K q n (fun t ↦ k t.succ) pi 2 ≫
                    spiderTensorLadderF K q n
                      (natWeightAddR (fun t ↦ k t.succ) pi 2) pj 1 ≫
                    (eqToIso (congrArg (spiderUpTensor K q n)
                      (natWeight_serreF_eq2 (fun t ↦ k t.succ) pi pj hadj'
                        (fun h ↦ ⟨(hbd_s h).right.left, (hbd_s h).right.right⟩)
                        (fun h ↦ (hbd'_s h).right.right) h.left))).hom
                else 0) =
                (Spider.strandObj K q n (k 0) .up ◁
                  spiderTensorLadderF K q n (fun t ↦ k t.succ) pi 2) ≫
                (Spider.strandObj K q n (k 0) .up ◁
                  spiderTensorLadderF K q n
                    (natWeightAddR (fun t ↦ k t.succ) pi 2) pj 1) ≫
                (eqToIso (show Spider.strandObj K q n (k 0) .up ⊗
                    spiderUpTensor K q n
                      (natWeightAddR (natWeightAddR (fun t ↦ k t.succ) pi 2) pj 1) =
                  Spider.strandObj K q n (k 0) .up ⊗
                    spiderUpTensor K q n
                      (natWeightAddR (natWeightAddR (natWeightAddR (fun t ↦ k t.succ)
                        pi 1) pj 1) pi 1) by rw [heq2])).hom := by
              rw [dite_eq_left_of_eq_true (eq_true h2'), MonoidalCategory.whiskerLeft_comp,
                MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToIso_cons (k 0) heq2]
            exact hstep
          · have h2' : ¬ (2 ≤ k (⟨pi.val + 1, by omega⟩ : Fin (m + 1)).succ ∧
                k (⟨pi.val, by omega⟩ : Fin (m + 1)).succ + 2 ≤ n) := h2
            rw [dite_eq_right_of_eq_false (eq_false h2'), dite_eq_right_of_eq_false (eq_false h2),
              MonoidalPreadditive.whiskerLeft_zero]; rfl

private theorem spiderTensorLadder_serre_E_01 (hq : IsGenericQuantumParameter q) {n m : ℕ}
    (k : Fin (m + 3) → ℕ) (hk : ∀ j, k j ≤ n)
    (ha2 : 2 ≤ k 0) (_hb1 : k 1 + 1 ≤ n) (hc1 : k 2 + 1 ≤ n) :
    spiderTensorLadderE K q n k ⟨0, Nat.succ_pos _⟩ 1 ≫
      spiderTensorLadderE K q n (natWeightSubR k ⟨0, Nat.succ_pos _⟩ 1) ⟨1, by omega⟩ 1 ≫
      spiderTensorLadderE K q n
        (natWeightSubR (natWeightSubR k ⟨0, Nat.succ_pos _⟩ 1) ⟨1, by omega⟩ 1)
        ⟨0, Nat.succ_pos _⟩ 1 =
    (if h1 : 1 ≤ k 1 ∧ k 2 + 1 ≤ n then
      spiderTensorLadderE K q n k ⟨1, by omega⟩ 1 ≫
        spiderTensorLadderE K q n (natWeightSubR k ⟨1, by omega⟩ 1) ⟨0, Nat.succ_pos _⟩ 2 ≫
        (eqToIso (congrArg (spiderUpTensor K q n)
          (natWeight_serreE_eq1 k ⟨0, Nat.succ_pos _⟩ ⟨1, by omega⟩ (Or.inl rfl)
            (fun _ ↦ ha2) (fun h ↦ by dsimp only at h; omega) h1.left))).hom
    else 0) +
    (if h2 : 2 ≤ k 0 ∧ k 1 + 2 ≤ n then
      spiderTensorLadderE K q n k ⟨0, Nat.succ_pos _⟩ 2 ≫
        spiderTensorLadderE K q n (natWeightSubR k ⟨0, Nat.succ_pos _⟩ 2) ⟨1, by omega⟩ 1 ≫
        (eqToIso (congrArg (spiderUpTensor K q n)
          (natWeight_serreE_eq2 k ⟨0, Nat.succ_pos _⟩ ⟨1, by omega⟩ (Or.inl rfl)
            (fun _ ↦ ha2) (fun h ↦ by dsimp only at h; omega) h2.left))).hom
    else 0) := by
  set T := spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ)
  -- Unfold `spiderTensorLadderE` and `natWeightSubR` on the leading three strands.
  change ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
    (Spider.strandObj K q n (k 0 - 1) .up ◁ ((α_ _ _ T).inv ≫
      (Spider.ladderE K q n (k 1 + 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
    ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0 - 1) (k 1 + 1 - 1) 1 ▷ _) ≫ (α_ _ _ _).hom) =
    (if h1 : 1 ≤ k 1 ∧ k 2 + 1 ≤ n then
      (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderE K q n (k 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1 - 1) 2 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (eqToIso (show Spider.strandObj K q n (k 0 - 2) .up ⊗
          (Spider.strandObj K q n (k 1 - 1 + 2) .up ⊗ (Spider.strandObj K q n (k 2 + 1) .up ⊗ T)) =
        Spider.strandObj K q n (k 0 - 1 - 1) .up ⊗
          (Spider.strandObj K q n (k 1 + 1 - 1 + 1) .up ⊗
            (Spider.strandObj K q n (k 2 + 1) .up ⊗ T)) by
        have h_a : k 0 - 2 = k 0 - 1 - 1 := by omega
        have h_b : k 1 - 1 + 2 = k 1 + 1 - 1 + 1 := by omega
        rw [h_a, h_b])).hom
    else 0) +
    (if h2 : 2 ≤ k 0 ∧ k 1 + 2 ≤ n then
      ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) 2 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 - 2) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderE K q n (k 1 + 2) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      (eqToIso (show Spider.strandObj K q n (k 0 - 2) .up ⊗
          (Spider.strandObj K q n (k 1 + 2 - 1) .up ⊗ (Spider.strandObj K q n (k 2 + 1) .up ⊗ T)) =
        Spider.strandObj K q n (k 0 - 1 - 1) .up ⊗
          (Spider.strandObj K q n (k 1 + 1 - 1 + 1) .up ⊗
            (Spider.strandObj K q n (k 2 + 1) .up ⊗ T)) by
        have h_a : k 0 - 2 = k 0 - 1 - 1 := by omega
        have h_b : k 1 + 2 - 1 = k 1 + 1 - 1 + 1 := by omega
        rw [h_a, h_b])).hom
    else 0)
  apply eq_of_iso_conj (isoThreeRaw (k 0) (k 1) (k 2) T)
    (isoThreeRaw (k 0 - 1 - 1) (k 1 + 1 - 1 + 1) (k 2 + 1) T)
  rw [Preadditive.add_comp, Preadditive.comp_add]
  have hL : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 - 1) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderE K q n (k 1 + 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0 - 1) (k 1 + 1 - 1) 1 ▷ _) ≫ (α_ _ _ _).hom)) ≫
      (isoThreeRaw (k 0 - 1 - 1) (k 1 + 1 - 1 + 1) (k 2 + 1) T).hom =
      (Spider.ladderE0 K q n (k 0) (k 1) (k 2) 1 ≫
        Spider.ladderE1 K q n (k 0 - 1) (k 1 + 1) (k 2) 1 ≫
        Spider.ladderE0 K q n (k 0 - 1) (k 1 + 1 - 1) (k 2 + 1) 1) ▷ T := by
    rw [iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0 - 1) (k 1 + 1) (k 2) T)
        (isoThreeRaw (k 0 - 1) (k 1 + 1 - 1) (k 2 + 1) T)
        (isoThreeRaw (k 0 - 1 - 1) (k 1 + 1 - 1 + 1) (k 2 + 1) T),
      isoThreeRaw_conj_0 (Spider.ladderE K q n (k 0) (k 1) 1),
      isoThreeRaw_conj_1 (Spider.ladderE K q n (k 1 + 1) (k 2) 1),
      isoThreeRaw_conj_0 (Spider.ladderE K q n (k 0 - 1) (k 1 + 1 - 1) 1),
      ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
  have hR1 : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (if h1 : 1 ≤ k 1 ∧ k 2 + 1 ≤ n then
        (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
          (Spider.ladderE K q n (k 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
        ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1 - 1) 2 ▷ _) ≫ (α_ _ _ _).hom) ≫
        (eqToIso (show Spider.strandObj K q n (k 0 - 2) .up ⊗
            (Spider.strandObj K q n (k 1 - 1 + 2) .up ⊗
              (Spider.strandObj K q n (k 2 + 1) .up ⊗ T)) =
          Spider.strandObj K q n (k 0 - 1 - 1) .up ⊗
            (Spider.strandObj K q n (k 1 + 1 - 1 + 1) .up ⊗
              (Spider.strandObj K q n (k 2 + 1) .up ⊗ T)) by
          have h_a : k 0 - 2 = k 0 - 1 - 1 := by omega
          have h_b : k 1 - 1 + 2 = k 1 + 1 - 1 + 1 := by omega
          rw [h_a, h_b])).hom
      else 0) ≫ (isoThreeRaw (k 0 - 1 - 1) (k 1 + 1 - 1 + 1) (k 2 + 1) T).hom =
      (if hb0 : 1 ≤ k 1 then
        Spider.ladderE1 K q n (k 0) (k 1) (k 2) 1 ≫
          Spider.ladderE0 K q n (k 0) (k 1 - 1) (k 2 + 1) 2 ≫
          (((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
            (eqToIso rfl).hom)
      else 0) ▷ T := by
    by_cases hb0 : 1 ≤ k 1
    · have h1 : 1 ≤ k 1 ∧ k 2 + 1 ≤ n := ⟨hb0, hc1⟩
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hb0),
        eqToIso_tensor3 (show k 0 - 2 = k 0 - 1 - 1 by omega)
          (show k 1 - 1 + 2 = k 1 + 1 - 1 + 1 by omega) rfl T,
        iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0) (k 1 - 1) (k 2 + 1) T)
          (isoThreeRaw (k 0 - 2) (k 1 - 1 + 2) (k 2 + 1) T)
          (isoThreeRaw (k 0 - 1 - 1) (k 1 + 1 - 1 + 1) (k 2 + 1) T),
        isoThreeRaw_conj_1 (Spider.ladderE K q n (k 1) (k 2) 1),
        isoThreeRaw_conj_0 (Spider.ladderE K q n (k 0) (k 1 - 1) 2),
        isoThreeRaw_conj_eq (show k 0 - 2 = k 0 - 1 - 1 by omega)
          (show k 1 - 1 + 2 = k 1 + 1 - 1 + 1 by omega) rfl T,
        ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
    · have h1 : ¬ (1 ≤ k 1 ∧ k 2 + 1 ≤ n) := fun h ↦ hb0 h.left
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false hb0)]
      simp
  have hR2 : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (if h2 : 2 ≤ k 0 ∧ k 1 + 2 ≤ n then
        ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) 2 ▷ _) ≫ (α_ _ _ _).hom) ≫
        (Spider.strandObj K q n (k 0 - 2) .up ◁ ((α_ _ _ T).inv ≫
          (Spider.ladderE K q n (k 1 + 2) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
        (eqToIso (show Spider.strandObj K q n (k 0 - 2) .up ⊗
            (Spider.strandObj K q n (k 1 + 2 - 1) .up ⊗
              (Spider.strandObj K q n (k 2 + 1) .up ⊗ T)) =
          Spider.strandObj K q n (k 0 - 1 - 1) .up ⊗
            (Spider.strandObj K q n (k 1 + 1 - 1 + 1) .up ⊗
              (Spider.strandObj K q n (k 2 + 1) .up ⊗ T)) by
          have h_a : k 0 - 2 = k 0 - 1 - 1 := by omega
          have h_b : k 1 + 2 - 1 = k 1 + 1 - 1 + 1 := by omega
          rw [h_a, h_b])).hom
      else 0) ≫ (isoThreeRaw (k 0 - 1 - 1) (k 1 + 1 - 1 + 1) (k 2 + 1) T).hom =
      (Spider.ladderE0 K q n (k 0) (k 1) (k 2) 2 ≫
        Spider.ladderE1 K q n (k 0 - 2) (k 1 + 2) (k 2) 1 ≫
        (((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso rfl).hom)) ▷ T := by
    by_cases h2 : 2 ≤ k 0 ∧ k 1 + 2 ≤ n
    · rw [dite_eq_left_of_eq_true (eq_true h2),
        eqToIso_tensor3 (show k 0 - 2 = k 0 - 1 - 1 by omega)
          (show k 1 + 2 - 1 = k 1 + 1 - 1 + 1 by omega) rfl T,
        iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0 - 2) (k 1 + 2) (k 2) T)
          (isoThreeRaw (k 0 - 2) (k 1 + 2 - 1) (k 2 + 1) T)
          (isoThreeRaw (k 0 - 1 - 1) (k 1 + 1 - 1 + 1) (k 2 + 1) T),
        isoThreeRaw_conj_0 (Spider.ladderE K q n (k 0) (k 1) 2),
        isoThreeRaw_conj_1 (Spider.ladderE K q n (k 1 + 2) (k 2) 1),
        isoThreeRaw_conj_eq (show k 0 - 2 = k 0 - 1 - 1 by omega)
          (show k 1 + 2 - 1 = k 1 + 1 - 1 + 1 by omega) rfl T,
        ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false h2), Limits.zero_comp, Limits.comp_zero]
      have hz : Spider.ladderE0 K q n (k 0) (k 1) (k 2) 2 = 0 := by
        unfold Spider.ladderE0; rw [Spider.ladderE_eq_zero (by omega)]; simp
      rw [hz, Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight]
  rw [hL, hR1, hR2, ← MonoidalPreadditive.add_whiskerRight]
  congr 1
  have hser := (Spider.serre_web_divided (K := K) (q := q) (n := n) hq
    (k 0) (k 1) (k 2) (hk 0) (hk 1) (hk 2)).trans (add_comm _ _)
  simp only [eqToIso_refl, Iso.refl_hom, tensorHom_id,
    MonoidalCategory.id_whiskerRight, Category.comp_id]
  refine hser.trans ?_; congr 1
  split_ifs
  · simp only [eqToIso.hom, id_tensorHom]
  · rfl

private theorem spiderTensorLadder_serre_E_10 (hq : IsGenericQuantumParameter q) {n m : ℕ}
    (k : Fin (m + 3) → ℕ) (hk : ∀ j, k j ≤ n)
    (ha1 : 1 ≤ k 0) (hb1 : 1 ≤ k 1) (hc2 : k 2 + 2 ≤ n) :
    spiderTensorLadderE K q n k ⟨1, by omega⟩ 1 ≫
      spiderTensorLadderE K q n (natWeightSubR k ⟨1, by omega⟩ 1) ⟨0, Nat.succ_pos _⟩ 1 ≫
      spiderTensorLadderE K q n
        (natWeightSubR (natWeightSubR k ⟨1, by omega⟩ 1) ⟨0, Nat.succ_pos _⟩ 1)
        ⟨1, by omega⟩ 1 =
    (if h1 : 1 ≤ k 0 ∧ k 1 + 1 ≤ n then
      spiderTensorLadderE K q n k ⟨0, Nat.succ_pos _⟩ 1 ≫
        spiderTensorLadderE K q n (natWeightSubR k ⟨0, Nat.succ_pos _⟩ 1) ⟨1, by omega⟩ 2 ≫
        (eqToIso (congrArg (spiderUpTensor K q n)
          (natWeight_serreE_eq1 k ⟨1, by omega⟩ ⟨0, Nat.succ_pos _⟩ (Or.inr rfl)
            (fun h ↦ by dsimp only at h; omega) (fun _ ↦ ⟨ha1, hb1⟩) h1.left))).hom
    else 0) +
    (if h2 : 2 ≤ k 1 ∧ k 2 + 2 ≤ n then
      spiderTensorLadderE K q n k ⟨1, by omega⟩ 2 ≫
        spiderTensorLadderE K q n (natWeightSubR k ⟨1, by omega⟩ 2) ⟨0, Nat.succ_pos _⟩ 1 ≫
        (eqToIso (congrArg (spiderUpTensor K q n)
          (natWeight_serreE_eq2 k ⟨1, by omega⟩ ⟨0, Nat.succ_pos _⟩ (Or.inr rfl)
            (fun h ↦ by dsimp only at h; omega) (fun _ ↦ ⟨ha1, hb1⟩) h2.left))).hom
    else 0) := by
  set T := spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ)
  -- Unfold `spiderTensorLadderE` and `natWeightSubR` on the leading three strands.
  change (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
      (Spider.ladderE K q n (k 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
    ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1 - 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
    (Spider.strandObj K q n (k 0 - 1) .up ◁ ((α_ _ _ T).inv ≫
      (Spider.ladderE K q n (k 1 - 1 + 1) (k 2 + 1) 1 ▷ T) ≫ (α_ _ _ T).hom)) =
    (if h1 : 1 ≤ k 0 ∧ k 1 + 1 ≤ n then
      ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 - 1) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderE K q n (k 1 + 1) (k 2) 2 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      (eqToIso (show Spider.strandObj K q n (k 0 - 1) .up ⊗
          (Spider.strandObj K q n (k 1 + 1 - 2) .up ⊗ (Spider.strandObj K q n (k 2 + 2) .up ⊗ T)) =
        Spider.strandObj K q n (k 0 - 1) .up ⊗
          (Spider.strandObj K q n (k 1 - 1 + 1 - 1) .up ⊗
            (Spider.strandObj K q n (k 2 + 1 + 1) .up ⊗ T)) by
        have h_b : k 1 + 1 - 2 = k 1 - 1 + 1 - 1 := by omega
        have h_c : k 2 + 2 = k 2 + 1 + 1 := by omega
        rw [h_b, h_c])).hom
    else 0) +
    (if h2 : 2 ≤ k 1 ∧ k 2 + 2 ≤ n then
      (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderE K q n (k 1) (k 2) 2 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1 - 2) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (eqToIso (show Spider.strandObj K q n (k 0 - 1) .up ⊗
          (Spider.strandObj K q n (k 1 - 2 + 1) .up ⊗ (Spider.strandObj K q n (k 2 + 2) .up ⊗ T)) =
        Spider.strandObj K q n (k 0 - 1) .up ⊗
          (Spider.strandObj K q n (k 1 - 1 + 1 - 1) .up ⊗
            (Spider.strandObj K q n (k 2 + 1 + 1) .up ⊗ T)) by
        have h_b : k 1 - 2 + 1 = k 1 - 1 + 1 - 1 := by omega
        have h_c : k 2 + 2 = k 2 + 1 + 1 := by omega
        rw [h_b, h_c])).hom
    else 0)
  apply eq_of_iso_conj (isoThreeRaw (k 0) (k 1) (k 2) T)
    (isoThreeRaw (k 0 - 1) (k 1 - 1 + 1 - 1) (k 2 + 1 + 1) T)
  rw [Preadditive.add_comp, Preadditive.comp_add]
  have hL : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      ((Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderE K q n (k 1) (k 2) 1 ▷ T) ≫ (α_ _ _ T).hom)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1 - 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 - 1) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderE K q n (k 1 - 1 + 1) (k 2 + 1) 1 ▷ T) ≫ (α_ _ _ T).hom))) ≫
      (isoThreeRaw (k 0 - 1) (k 1 - 1 + 1 - 1) (k 2 + 1 + 1) T).hom =
      (Spider.ladderE1 K q n (k 0) (k 1) (k 2) 1 ≫
        Spider.ladderE0 K q n (k 0) (k 1 - 1) (k 2 + 1) 1 ≫
        Spider.ladderE1 K q n (k 0 - 1) (k 1 - 1 + 1) (k 2 + 1) 1) ▷ T := by
    rw [iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0) (k 1 - 1) (k 2 + 1) T)
        (isoThreeRaw (k 0 - 1) (k 1 - 1 + 1) (k 2 + 1) T)
        (isoThreeRaw (k 0 - 1) (k 1 - 1 + 1 - 1) (k 2 + 1 + 1) T),
      isoThreeRaw_conj_1 (Spider.ladderE K q n (k 1) (k 2) 1),
      isoThreeRaw_conj_0 (Spider.ladderE K q n (k 0) (k 1 - 1) 1),
      isoThreeRaw_conj_1 (Spider.ladderE K q n (k 1 - 1 + 1) (k 2 + 1) 1),
      ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
  have hR1 : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (if h1 : 1 ≤ k 0 ∧ k 1 + 1 ≤ n then
        ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
        (Spider.strandObj K q n (k 0 - 1) .up ◁ ((α_ _ _ T).inv ≫
          (Spider.ladderE K q n (k 1 + 1) (k 2) 2 ▷ T) ≫ (α_ _ _ T).hom)) ≫
        (eqToIso (show Spider.strandObj K q n (k 0 - 1) .up ⊗
            (Spider.strandObj K q n (k 1 + 1 - 2) .up ⊗
              (Spider.strandObj K q n (k 2 + 2) .up ⊗ T)) =
          Spider.strandObj K q n (k 0 - 1) .up ⊗
            (Spider.strandObj K q n (k 1 - 1 + 1 - 1) .up ⊗
              (Spider.strandObj K q n (k 2 + 1 + 1) .up ⊗ T)) by
          have h_b : k 1 + 1 - 2 = k 1 - 1 + 1 - 1 := by omega
          have h_c : k 2 + 2 = k 2 + 1 + 1 := by omega
          rw [h_b, h_c])).hom
      else 0) ≫ (isoThreeRaw (k 0 - 1) (k 1 - 1 + 1 - 1) (k 2 + 1 + 1) T).hom =
      (Spider.ladderE0 K q n (k 0) (k 1) (k 2) 1 ≫
        Spider.ladderE1 K q n (k 0 - 1) (k 1 + 1) (k 2) 2 ≫
        (((eqToIso rfl).hom ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
          (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom)) ▷ T := by
    by_cases h1 : 1 ≤ k 0 ∧ k 1 + 1 ≤ n
    · rw [dite_eq_left_of_eq_true (eq_true h1),
        eqToIso_tensor3 rfl (show k 1 + 1 - 2 = k 1 - 1 + 1 - 1 by omega)
          (show k 2 + 2 = k 2 + 1 + 1 by omega) T,
        iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0 - 1) (k 1 + 1) (k 2) T)
          (isoThreeRaw (k 0 - 1) (k 1 + 1 - 2) (k 2 + 2) T)
          (isoThreeRaw (k 0 - 1) (k 1 - 1 + 1 - 1) (k 2 + 1 + 1) T),
        isoThreeRaw_conj_0 (Spider.ladderE K q n (k 0) (k 1) 1),
        isoThreeRaw_conj_1 (Spider.ladderE K q n (k 1 + 1) (k 2) 2),
        isoThreeRaw_conj_eq rfl (show k 1 + 1 - 2 = k 1 - 1 + 1 - 1 by omega)
          (show k 2 + 2 = k 2 + 1 + 1 by omega) T,
        ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false h1), Limits.zero_comp, Limits.comp_zero]
      have hz : Spider.ladderE0 K q n (k 0) (k 1) (k 2) 1 = 0 := by
        unfold Spider.ladderE0; rw [Spider.ladderE_eq_zero (by omega)]; simp
      rw [hz, Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight]
  have hR2 : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (if h2 : 2 ≤ k 1 ∧ k 2 + 2 ≤ n then
        (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
          (Spider.ladderE K q n (k 1) (k 2) 2 ▷ T) ≫ (α_ _ _ T).hom)) ≫
        ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1 - 2) 1 ▷ _) ≫ (α_ _ _ _).hom) ≫
        (eqToIso (show Spider.strandObj K q n (k 0 - 1) .up ⊗
            (Spider.strandObj K q n (k 1 - 2 + 1) .up ⊗
              (Spider.strandObj K q n (k 2 + 2) .up ⊗ T)) =
          Spider.strandObj K q n (k 0 - 1) .up ⊗
            (Spider.strandObj K q n (k 1 - 1 + 1 - 1) .up ⊗
              (Spider.strandObj K q n (k 2 + 1 + 1) .up ⊗ T)) by
          have h_b : k 1 - 2 + 1 = k 1 - 1 + 1 - 1 := by omega
          have h_c : k 2 + 2 = k 2 + 1 + 1 := by omega
          rw [h_b, h_c])).hom
      else 0) ≫ (isoThreeRaw (k 0 - 1) (k 1 - 1 + 1 - 1) (k 2 + 1 + 1) T).hom =
      (if hb2 : 2 ≤ k 1 then
        Spider.ladderE1 K q n (k 0) (k 1) (k 2) 2 ≫
          Spider.ladderE0 K q n (k 0) (k 1 - 2) (k 2 + 2) 1 ≫
          (((eqToIso rfl).hom ⊗ₘ
            (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom) ⊗ₘ
            (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) (by omega))).hom)
      else 0) ▷ T := by
    by_cases hb2 : 2 ≤ k 1
    · have h2 : 2 ≤ k 1 ∧ k 2 + 2 ≤ n := ⟨hb2, hc2⟩
      rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true hb2),
        eqToIso_tensor3 rfl (show k 1 - 2 + 1 = k 1 - 1 + 1 - 1 by omega)
          (show k 2 + 2 = k 2 + 1 + 1 by omega) T,
        iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0) (k 1 - 2) (k 2 + 2) T)
          (isoThreeRaw (k 0 - 1) (k 1 - 2 + 1) (k 2 + 2) T)
          (isoThreeRaw (k 0 - 1) (k 1 - 1 + 1 - 1) (k 2 + 1 + 1) T),
        isoThreeRaw_conj_1 (Spider.ladderE K q n (k 1) (k 2) 2),
        isoThreeRaw_conj_0 (Spider.ladderE K q n (k 0) (k 1 - 2) 1),
        isoThreeRaw_conj_eq rfl (show k 1 - 2 + 1 = k 1 - 1 + 1 - 1 by omega)
          (show k 2 + 2 = k 2 + 1 + 1 by omega) T,
        ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
    · have h2 : ¬ (2 ≤ k 1 ∧ k 2 + 2 ≤ n) := fun h ↦ hb2 h.left
      rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false hb2)]
      simp
  rw [hL, hR1, hR2, ← MonoidalPreadditive.add_whiskerRight]
  congr 1
  have hser := Spider.serre_web_divided_E101 (K := K) (q := q) (n := n) hq
    (k 0) (k 1) (k 2) (hk 0) (hk 1) (hk 2)
  have hpost := congrArg (· ≫ (((eqToIso rfl).hom ⊗ₘ
    (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
      (show k 1 - 1 = k 1 - 1 + 1 - 1 by omega))).hom) ⊗ₘ
    (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
      (show k 2 + 2 = k 2 + 1 + 1 by omega))).hom)) hser
  simp only [eqToIso.hom, eqToHom_refl, tensorHom_id, MonoidalCategory.id_whiskerRight,
    Category.comp_id] at hpost
  rw [hpost]; congr 1
  · simp only [eqToIso.hom, eqToHom_refl, tensorHom_id, MonoidalCategory.id_whiskerRight,
      Category.comp_id]
  · split_ifs
    · simp only [eqToIso.hom, eqToHom_refl, tensorHom_id]
    · rfl

/-- Mirror of Eq. (5.5) divided-power Serre relation for $E$ on `spiderUpTensor`
($E_p E_{p'} E_p = E_{p'} E_p^{(2)} + E_p^{(2)} E_{p'}$ for $|p - p'| = 1$). -/
theorem spiderTensorLadder_serre_E (hq : IsGenericQuantumParameter q) {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ) (_hk : ∀ j, k j ≤ n) (p p' : Fin (m - 1))
      (hadj : p.val + 1 = p'.val ∨ p'.val + 1 = p.val)
      (hbd : p.val + 1 = p'.val →
        2 ≤ k ⟨p.val, by omega⟩ ∧ k ⟨p.val + 1, by omega⟩ + 1 ≤ n ∧
          k ⟨p'.val + 1, by omega⟩ + 1 ≤ n)
      (hbd' : p'.val + 1 = p.val →
        1 ≤ k ⟨p'.val, by omega⟩ ∧ 1 ≤ k ⟨p.val, by omega⟩ ∧ k ⟨p.val + 1, by omega⟩ + 2 ≤ n),
      spiderTensorLadderE K q n k p 1 ≫
        spiderTensorLadderE K q n (natWeightSubR k p 1) p' 1 ≫
        spiderTensorLadderE K q n (natWeightSubR (natWeightSubR k p 1) p' 1) p 1 =
      (if h1 : 1 ≤ k ⟨p'.val, by omega⟩ ∧ k ⟨p'.val + 1, by omega⟩ + 1 ≤ n then
        spiderTensorLadderE K q n k p' 1 ≫
          spiderTensorLadderE K q n (natWeightSubR k p' 1) p 2 ≫
          (eqToIso (congrArg (spiderUpTensor K q n)
            (natWeight_serreE_eq1 k p p' hadj (fun h ↦ (hbd h).left)
              (fun h ↦ ⟨(hbd' h).left, (hbd' h).right.left⟩) h1.left))).hom
      else 0) +
      (if h2 : 2 ≤ k ⟨p.val, by omega⟩ ∧ k ⟨p.val + 1, by omega⟩ + 2 ≤ n then
        spiderTensorLadderE K q n k p 2 ≫
          spiderTensorLadderE K q n (natWeightSubR k p 2) p' 1 ≫
          (eqToIso (congrArg (spiderUpTensor K q n)
            (natWeight_serreE_eq2 k p p' hadj (fun h ↦ (hbd h).left)
              (fun h ↦ ⟨(hbd' h).left, (hbd' h).right.left⟩) h2.left))).hom
      else 0) := by
  intro m
  induction m with
  | zero => intro _ _ p; exact Fin.elim0 p
  | succ m ih_m =>
    cases m with
    | zero => intro _ _ p; exact Fin.elim0 p
    | succ m =>
      intro k hk p p' hadj hbd hbd'
      rcases p with ⟨_ | i, hi⟩ <;> rcases p' with ⟨_ | j, hj⟩
      · omega
      · cases j with
        | zero =>
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          obtain ⟨ha2, hb1, hc1⟩ := hbd rfl
          exact spiderTensorLadder_serre_E_01 hq k hk ha2 hb1 hc1
        | succ _ => dsimp only at hadj; omega
      · cases i with
        | zero =>
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          obtain ⟨ha1, hb1, hc2⟩ := hbd' rfl
          exact spiderTensorLadder_serre_E_10 hq k hk ha1 hb1 hc2
        | succ _ => dsimp only at hadj; omega
      · let pi : Fin (m + 1 - 1) := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        let pj : Fin (m + 1 - 1) := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        have hadj' : pi.val + 1 = pj.val ∨ pj.val + 1 = pi.val := by dsimp [pi, pj] at hadj ⊢; omega
        have hbd_s : pi.val + 1 = pj.val →
            2 ≤ k (⟨pi.val, by omega⟩ : Fin (m + 1)).succ ∧
              k (⟨pi.val + 1, by omega⟩ : Fin (m + 1)).succ + 1 ≤ n ∧
              k (⟨pj.val + 1, by omega⟩ : Fin (m + 1)).succ + 1 ≤ n :=
          fun h ↦ hbd (by dsimp [pi, pj] at h ⊢; omega)
        have hbd'_s : pj.val + 1 = pi.val →
            1 ≤ k (⟨pj.val, by omega⟩ : Fin (m + 1)).succ ∧
              1 ≤ k (⟨pi.val, by omega⟩ : Fin (m + 1)).succ ∧
              k (⟨pi.val + 1, by omega⟩ : Fin (m + 1)).succ + 2 ≤ n :=
          fun h ↦ hbd' (by dsimp [pi, pj] at h ⊢; omega)
        have ih := ih_m (fun t ↦ k t.succ) (fun t ↦ hk t.succ) pi pj hadj' hbd_s hbd'_s
        have hcon := congrArg (Spider.strandObj K q n (k 0) .up ◁ ·) ih
        rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
          MonoidalPreadditive.whiskerLeft_add] at hcon
        refine hcon.trans ?_
        congr 1
        · by_cases h1 : 1 ≤ k ⟨j + 1, by omega⟩ ∧ k ⟨j + 1 + 1, by omega⟩ + 1 ≤ n
          · have h1' : 1 ≤ k (⟨pj.val, by omega⟩ : Fin (m + 1)).succ ∧
                k (⟨pj.val + 1, by omega⟩ : Fin (m + 1)).succ + 1 ≤ n := h1
            have heq1 := natWeight_serreE_eq1 (fun t ↦ k t.succ) pi pj hadj'
              (fun h ↦ (hbd_s h).left) (fun h ↦ ⟨(hbd'_s h).left, (hbd'_s h).right.left⟩) h1'.left
            rw [dite_eq_left_of_eq_true (eq_true h1)]
            have hstep : Spider.strandObj K q n (k 0) .up ◁
                (if h : 1 ≤ k (⟨pj.val, by omega⟩ : Fin (m + 1)).succ ∧
                    k (⟨pj.val + 1, by omega⟩ : Fin (m + 1)).succ + 1 ≤ n then
                  spiderTensorLadderE K q n (fun t ↦ k t.succ) pj 1 ≫
                    spiderTensorLadderE K q n
                      (natWeightSubR (fun t ↦ k t.succ) pj 1) pi 2 ≫
                    (eqToIso (congrArg (spiderUpTensor K q n)
                      (natWeight_serreE_eq1 (fun t ↦ k t.succ) pi pj hadj'
                        (fun h ↦ (hbd_s h).left)
                        (fun h ↦ ⟨(hbd'_s h).left, (hbd'_s h).right.left⟩) h.left))).hom
                else 0) =
                (Spider.strandObj K q n (k 0) .up ◁
                  spiderTensorLadderE K q n (fun t ↦ k t.succ) pj 1) ≫
                (Spider.strandObj K q n (k 0) .up ◁
                  spiderTensorLadderE K q n
                    (natWeightSubR (fun t ↦ k t.succ) pj 1) pi 2) ≫
                (eqToIso (show Spider.strandObj K q n (k 0) .up ⊗
                    spiderUpTensor K q n
                      (natWeightSubR (natWeightSubR (fun t ↦ k t.succ) pj 1) pi 2) =
                  Spider.strandObj K q n (k 0) .up ⊗
                    spiderUpTensor K q n
                      (natWeightSubR (natWeightSubR (natWeightSubR (fun t ↦ k t.succ)
                        pi 1) pj 1) pi 1) by rw [heq1])).hom := by
              rw [dite_eq_left_of_eq_true (eq_true h1'), MonoidalCategory.whiskerLeft_comp,
                MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToIso_cons (k 0) heq1]
            exact hstep
          · have h1' : ¬ (1 ≤ k (⟨pj.val, by omega⟩ : Fin (m + 1)).succ ∧
                k (⟨pj.val + 1, by omega⟩ : Fin (m + 1)).succ + 1 ≤ n) := h1
            rw [dite_eq_right_of_eq_false (eq_false h1'), dite_eq_right_of_eq_false (eq_false h1),
              MonoidalPreadditive.whiskerLeft_zero]; rfl
        · by_cases h2 : 2 ≤ k ⟨i + 1, by omega⟩ ∧ k ⟨i + 1 + 1, by omega⟩ + 2 ≤ n
          · have h2' : 2 ≤ k (⟨pi.val, by omega⟩ : Fin (m + 1)).succ ∧
                k (⟨pi.val + 1, by omega⟩ : Fin (m + 1)).succ + 2 ≤ n := h2
            have heq2 := natWeight_serreE_eq2 (fun t ↦ k t.succ) pi pj hadj'
              (fun h ↦ (hbd_s h).left) (fun h ↦ ⟨(hbd'_s h).left, (hbd'_s h).right.left⟩) h2'.left
            rw [dite_eq_left_of_eq_true (eq_true h2)]
            have hstep : Spider.strandObj K q n (k 0) .up ◁
                (if h : 2 ≤ k (⟨pi.val, by omega⟩ : Fin (m + 1)).succ ∧
                    k (⟨pi.val + 1, by omega⟩ : Fin (m + 1)).succ + 2 ≤ n then
                  spiderTensorLadderE K q n (fun t ↦ k t.succ) pi 2 ≫
                    spiderTensorLadderE K q n
                      (natWeightSubR (fun t ↦ k t.succ) pi 2) pj 1 ≫
                    (eqToIso (congrArg (spiderUpTensor K q n)
                      (natWeight_serreE_eq2 (fun t ↦ k t.succ) pi pj hadj'
                        (fun h ↦ (hbd_s h).left)
                        (fun h ↦ ⟨(hbd'_s h).left, (hbd'_s h).right.left⟩) h.left))).hom
                else 0) =
                (Spider.strandObj K q n (k 0) .up ◁
                  spiderTensorLadderE K q n (fun t ↦ k t.succ) pi 2) ≫
                (Spider.strandObj K q n (k 0) .up ◁
                  spiderTensorLadderE K q n
                    (natWeightSubR (fun t ↦ k t.succ) pi 2) pj 1) ≫
                (eqToIso (show Spider.strandObj K q n (k 0) .up ⊗
                    spiderUpTensor K q n
                      (natWeightSubR (natWeightSubR (fun t ↦ k t.succ) pi 2) pj 1) =
                  Spider.strandObj K q n (k 0) .up ⊗
                    spiderUpTensor K q n
                      (natWeightSubR (natWeightSubR (natWeightSubR (fun t ↦ k t.succ)
                        pi 1) pj 1) pi 1) by rw [heq2])).hom := by
              rw [dite_eq_left_of_eq_true (eq_true h2'), MonoidalCategory.whiskerLeft_comp,
                MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToIso_cons (k 0) heq2]
            exact hstep
          · have h2' : ¬ (2 ≤ k (⟨pi.val, by omega⟩ : Fin (m + 1)).succ ∧
                k (⟨pi.val + 1, by omega⟩ : Fin (m + 1)).succ + 2 ≤ n) := h2
            rw [dite_eq_right_of_eq_false (eq_false h2'), dite_eq_right_of_eq_false (eq_false h2),
              MonoidalPreadditive.whiskerLeft_zero]; rfl

/-! ### 2. $E/F$ Commutation for Distinct Rungs -/

theorem natWeight_comm_EF_eq {m : ℕ} (k : Fin m → ℕ) (p p' : Fin (m - 1))
    (hne : p ≠ p') (r s : ℕ)
    (_h1 : s ≤ k ⟨p'.val, by omega⟩) (_h3 : r ≤ k ⟨p.val + 1, by omega⟩)
    (hsum : p.val + 1 = p'.val → r + s ≤ k ⟨p.val + 1, by omega⟩) :
    natWeightSubR (natWeightAddR k p r) p' s = natWeightAddR (natWeightSubR k p' s) p r := by
  ext j; simp only [natWeightAddR_apply, natWeightSubR_apply, Fin.ext_iff]
  have hpne : p.val ≠ p'.val := fun h ↦ hne (Fin.ext h)
  by_cases hpi : p.val + 1 = p'.val
  · have := hsum hpi
    have hkeq : k ⟨p.val + 1, by omega⟩ = k ⟨p'.val, by omega⟩ := congrArg k (Fin.ext hpi)
    split_ifs <;> omega
  · by_cases hpi' : p'.val + 1 = p.val
    · have hkeq : k ⟨p'.val + 1, by omega⟩ = k ⟨p.val, by omega⟩ := congrArg k (Fin.ext hpi')
      split_ifs <;> omega
    · split_ifs <;> omega

private theorem spiderTensorLadder_comm_EF_01 {n m : ℕ} (k : Fin (m + 3) → ℕ)
    (hk : ∀ j, k j ≤ n) (r s : ℕ)
    (h1 : s ≤ k 1) (h2 : k 2 + s ≤ n) (h3 : r ≤ k 1) (h4 : k 0 + r ≤ n) (hsum : r + s ≤ k 1) :
    spiderTensorLadderE K q n k ⟨1, by omega⟩ s ≫
      spiderTensorLadderF K q n (natWeightSubR k ⟨1, by omega⟩ s) ⟨0, Nat.succ_pos _⟩ r =
    spiderTensorLadderF K q n k ⟨0, Nat.succ_pos _⟩ r ≫
      spiderTensorLadderE K q n (natWeightAddR k ⟨0, Nat.succ_pos _⟩ r) ⟨1, by omega⟩ s ≫
      (eqToIso (congrArg (spiderUpTensor K q n)
        (natWeight_comm_EF_eq k ⟨0, Nat.succ_pos _⟩ ⟨1, by omega⟩ (by simp)
          r s h1 h3 (fun _ ↦ hsum)))).hom := by
  set T := spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ)
  have heq3 : (eqToIso (congrArg (spiderUpTensor K q n)
      (natWeight_comm_EF_eq k ⟨0, Nat.succ_pos _⟩ ⟨1, by omega⟩ (by simp)
        r s h1 h3 (fun _ ↦ hsum)))).hom =
      (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) rfl)).hom ⊗ₘ
      ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
        (show k 1 - r - s = k 1 - s - r by omega))).hom ⊗ₘ
        ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) rfl)).hom ⊗ₘ 𝟙 T)) :=
    eqToIso_spiderUpTensor_cons3 rfl (show k 1 - r - s = k 1 - s - r by omega) rfl _
  rw [heq3]
  -- Unfold `spiderTensorLadderE`, `spiderTensorLadderF`, and weight updates on leading strands.
  change (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
      (Spider.ladderE K q n (k 1) (k 2) s ▷ T) ≫ (α_ _ _ T).hom)) ≫
    ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1 - s) r ▷ _) ≫ (α_ _ _ _).hom) =
    ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom) ≫
    (Spider.strandObj K q n (k 0 + r) .up ◁ ((α_ _ _ T).inv ≫
      (Spider.ladderE K q n (k 1 - r) (k 2) s ▷ T) ≫ (α_ _ _ T).hom)) ≫
    ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) rfl)).hom ⊗ₘ
      ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
        (show k 1 - r - s = k 1 - s - r by omega))).hom ⊗ₘ
        ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up) rfl)).hom ⊗ₘ 𝟙 T)))
  apply eq_of_iso_conj (isoThreeRaw (k 0) (k 1) (k 2) T)
    (isoThreeRaw (k 0 + r) (k 1 - s - r) (k 2 + s) T)
  have hL : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      ((Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderE K q n (k 1) (k 2) s ▷ T) ≫ (α_ _ _ T).hom)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1 - s) r ▷ _) ≫ (α_ _ _ _).hom)) ≫
      (isoThreeRaw (k 0 + r) (k 1 - s - r) (k 2 + s) T).hom =
      (Spider.ladderE1 K q n (k 0) (k 1) (k 2) s ≫
        Spider.ladderF0 K q n (k 0) (k 1 - s) (k 2 + s) r) ▷ T := by
    rw [iso_conj_comp2 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0) (k 1 - s) (k 2 + s) T)
        (isoThreeRaw (k 0 + r) (k 1 - s - r) (k 2 + s) T),
      isoThreeRaw_conj_1 (Spider.ladderE K q n (k 1) (k 2) s),
      isoThreeRaw_conj_0 (Spider.ladderF K q n (k 0) (k 1 - s) r),
      ← MonoidalCategory.comp_whiskerRight]; rfl
  have hR : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 + r) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderE K q n (k 1 - r) (k 2) s ▷ T) ≫ (α_ _ _ T).hom)) ≫
      ((eqToIso rfl).hom ⊗ₘ ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
        (show k 1 - r - s = k 1 - s - r by omega))).hom ⊗ₘ
        ((eqToIso rfl).hom ⊗ₘ 𝟙 T)))) ≫
      (isoThreeRaw (k 0 + r) (k 1 - s - r) (k 2 + s) T).hom =
      (Spider.ladderF0 K q n (k 0) (k 1) (k 2) r ≫
        Spider.ladderE1 K q n (k 0 + r) (k 1 - r) (k 2) s ≫
        (((eqToIso rfl).hom ⊗ₘ (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
          (show k 1 - r - s = k 1 - s - r by omega))).hom) ⊗ₘ (eqToIso rfl).hom)) ▷ T := by
    rw [iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0 + r) (k 1 - r) (k 2) T)
        (isoThreeRaw (k 0 + r) (k 1 - r - s) (k 2 + s) T)
        (isoThreeRaw (k 0 + r) (k 1 - s - r) (k 2 + s) T),
      isoThreeRaw_conj_0 (Spider.ladderF K q n (k 0) (k 1) r),
      isoThreeRaw_conj_1 (Spider.ladderE K q n (k 1 - r) (k 2) s),
      isoThreeRaw_conj_eq rfl (show k 1 - r - s = k 1 - s - r by omega) rfl T,
      ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
  rw [hL, hR]; congr 1
  have hcomm := (Spider.ladderF0_ladderE1_comm (K := K) (q := q) (n := n)
    (k 0) (k 1) (k 2) r s (hk 0) (hk 1) (hk 2) h3 h1 hsum h4 h2).symm
  have := congrArg (· ≫ (((eqToIso rfl).hom ⊗ₘ
    (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
      (show k 1 - r - s = k 1 - s - r by omega))).hom) ⊗ₘ (eqToIso rfl).hom)) hcomm
  simpa only [Category.assoc, eqToIso.hom, eqToHom_refl, tensorHom_id,
    ← MonoidalCategory.comp_whiskerRight, tensorHom_comp_tensorHom,
    eqToHom_trans, Category.comp_id, MonoidalCategory.id_whiskerRight] using this

private theorem spiderTensorLadder_comm_EF_10 {n m : ℕ} (k : Fin (m + 3) → ℕ)
    (hk : ∀ j, k j ≤ n) (r s : ℕ)
    (h1 : s ≤ k 0) (h3 : r ≤ k 2) (hsum' : k 1 + r + s ≤ n) :
    spiderTensorLadderE K q n k ⟨0, Nat.succ_pos _⟩ s ≫
      spiderTensorLadderF K q n (natWeightSubR k ⟨0, Nat.succ_pos _⟩ s) ⟨1, by omega⟩ r =
    spiderTensorLadderF K q n k ⟨1, by omega⟩ r ≫
      spiderTensorLadderE K q n (natWeightAddR k ⟨1, by omega⟩ r) ⟨0, Nat.succ_pos _⟩ s ≫
      (eqToIso (congrArg (spiderUpTensor K q n)
        (natWeight_comm_EF_eq k ⟨1, by omega⟩ ⟨0, Nat.succ_pos _⟩ (by simp)
          r s h1 h3 (fun h ↦ by dsimp only at h; omega)))).hom := by
  set T := spiderUpTensor K q n (fun j : Fin m ↦ k j.succ.succ.succ)
  -- Unfold `spiderTensorLadderE`, `spiderTensorLadderF`, and weight updates on leading strands.
  change ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) s ▷ _) ≫ (α_ _ _ _).hom) ≫
    (Spider.strandObj K q n (k 0 - s) .up ◁ ((α_ _ _ T).inv ≫
      (Spider.ladderF K q n (k 1 + s) (k 2) r ▷ T) ≫ (α_ _ _ T).hom)) =
    (Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
      (Spider.ladderF K q n (k 1) (k 2) r ▷ T) ≫ (α_ _ _ T).hom)) ≫
    ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1 + r) s ▷ _) ≫ (α_ _ _ _).hom) ≫
    (eqToIso (show Spider.strandObj K q n (k 0 - s) .up ⊗
        (Spider.strandObj K q n (k 1 + r + s) .up ⊗ (Spider.strandObj K q n (k 2 - r) .up ⊗ T)) =
      Spider.strandObj K q n (k 0 - s) .up ⊗
        (Spider.strandObj K q n (k 1 + s + r) .up ⊗ (Spider.strandObj K q n (k 2 - r) .up ⊗ T)) by
      have hb : k 1 + r + s = k 1 + s + r := by omega
      rw [hb])).hom
  rw [eqToIso_tensor3 rfl (show k 1 + r + s = k 1 + s + r by omega) rfl T]
  apply eq_of_iso_conj (isoThreeRaw (k 0) (k 1) (k 2) T)
    (isoThreeRaw (k 0 - s) (k 1 + s + r) (k 2 - r) T)
  have hL : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      (((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) s ▷ _) ≫ (α_ _ _ _).hom) ≫
      (Spider.strandObj K q n (k 0 - s) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderF K q n (k 1 + s) (k 2) r ▷ T) ≫ (α_ _ _ T).hom))) ≫
      (isoThreeRaw (k 0 - s) (k 1 + s + r) (k 2 - r) T).hom =
      (Spider.ladderE0 K q n (k 0) (k 1) (k 2) s ≫
        Spider.ladderF1 K q n (k 0 - s) (k 1 + s) (k 2) r) ▷ T := by
    rw [iso_conj_comp2 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0 - s) (k 1 + s) (k 2) T)
        (isoThreeRaw (k 0 - s) (k 1 + s + r) (k 2 - r) T),
      isoThreeRaw_conj_0 (Spider.ladderE K q n (k 0) (k 1) s),
      isoThreeRaw_conj_1 (Spider.ladderF K q n (k 1 + s) (k 2) r),
      ← MonoidalCategory.comp_whiskerRight]; rfl
  have hR : (isoThreeRaw (k 0) (k 1) (k 2) T).inv ≫
      ((Spider.strandObj K q n (k 0) .up ◁ ((α_ _ _ T).inv ≫
        (Spider.ladderF K q n (k 1) (k 2) r ▷ T) ≫ (α_ _ _ T).hom)) ≫
      ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1 + r) s ▷ _) ≫ (α_ _ _ _).hom) ≫
      ((eqToIso rfl).hom ⊗ₘ ((eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
        (show k 1 + r + s = k 1 + s + r by omega))).hom ⊗ₘ
        ((eqToIso rfl).hom ⊗ₘ 𝟙 T)))) ≫
      (isoThreeRaw (k 0 - s) (k 1 + s + r) (k 2 - r) T).hom =
      (Spider.ladderF1 K q n (k 0) (k 1) (k 2) r ≫
        Spider.ladderE0 K q n (k 0) (k 1 + r) (k 2 - r) s ≫
        (((eqToIso rfl).hom ⊗ₘ (eqToIso (congrArg (fun x ↦ Spider.strandObj K q n x .up)
          (show k 1 + r + s = k 1 + s + r by omega))).hom) ⊗ₘ (eqToIso rfl).hom)) ▷ T := by
    rw [iso_conj_comp3 (isoThreeRaw (k 0) (k 1) (k 2) T) (isoThreeRaw (k 0) (k 1 + r) (k 2 - r) T)
        (isoThreeRaw (k 0 - s) (k 1 + r + s) (k 2 - r) T)
        (isoThreeRaw (k 0 - s) (k 1 + s + r) (k 2 - r) T),
      isoThreeRaw_conj_1 (Spider.ladderF K q n (k 1) (k 2) r),
      isoThreeRaw_conj_0 (Spider.ladderE K q n (k 0) (k 1 + r) s),
      isoThreeRaw_conj_eq rfl (show k 1 + r + s = k 1 + s + r by omega) rfl T,
      ← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]; rfl
  rw [hL, hR]; congr 1
  exact Spider.ladderE0_ladderF1_comm (K := K) (q := q) (n := n)
    (k 0) (k 1) (k 2) s r (hk 0) (hk 1) (hk 2) h1 h3 (by omega)

/-- Commutativity of $E_{p'}^{(s)}$ and $F_p^{(r)}$ for all `p ≠ p'` (adjacent Eqs. (5.1)–(5.2)
and distant isotopy). -/
theorem spiderTensorLadder_comm_EF {n : ℕ} :
    ∀ {m : ℕ} (k : Fin m → ℕ) (_hk : ∀ j, k j ≤ n) (p p' : Fin (m - 1)) (hne : p ≠ p')
      (r s : ℕ)
      (h1 : s ≤ k ⟨p'.val, by omega⟩) (_h2 : k ⟨p'.val + 1, by omega⟩ + s ≤ n)
      (h3 : r ≤ k ⟨p.val + 1, by omega⟩) (_h4 : k ⟨p.val, by omega⟩ + r ≤ n)
      (hsum : p.val + 1 = p'.val → r + s ≤ k ⟨p.val + 1, by omega⟩)
      (_hsum' : p'.val + 1 = p.val → k ⟨p'.val + 1, by omega⟩ + r + s ≤ n),
      spiderTensorLadderE K q n k p' s ≫
        spiderTensorLadderF K q n (natWeightSubR k p' s) p r =
      spiderTensorLadderF K q n k p r ≫
        spiderTensorLadderE K q n (natWeightAddR k p r) p' s ≫
        (eqToIso (congrArg (spiderUpTensor K q n)
          (natWeight_comm_EF_eq k p p' hne r s h1 h3 hsum))).hom := by
  intro m
  induction m with
  | zero => intro _ _ p; exact Fin.elim0 p
  | succ m ih_m =>
    cases m with
    | zero => intro _ _ p; exact Fin.elim0 p
    | succ m =>
      intro k hk p p' hne r s h1 h2 h3 h4 hsum hsum'
      rcases p with ⟨_ | i, hi⟩ <;> rcases p' with ⟨_ | j, hj⟩
      · exact False.elim (hne rfl)
      · cases j with
        | zero =>
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          exact spiderTensorLadder_comm_EF_01 k hk r s h1 h2 h3 h4 (hsum rfl)
        | succ i' =>
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
          -- Unfold `spiderTensorLadderE`, `spiderTensorLadderF`, and `eqToIso` on distant indices.
          change (Spider.strandObj K q n (k 0) .up ◁ (Spider.strandObj K q n (k 1) .up ◁
              spiderTensorLadderE K q n (fun t : Fin (m' + 2) ↦ k t.succ.succ)
                ⟨i', by omega⟩ s)) ≫
            ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom) =
            ((α_ _ _ _).inv ≫ (Spider.ladderF K q n (k 0) (k 1) r ▷ _) ≫ (α_ _ _ _).hom) ≫
            (Spider.strandObj K q n (k 0 + r) .up ◁ (Spider.strandObj K q n (k 1 - r) .up ◁
              spiderTensorLadderE K q n (fun t : Fin (m' + 2) ↦ k t.succ.succ)
                ⟨i', by omega⟩ s)) ≫
            eqToHom (rfl : (Spider.strandObj K q n (k 0 + r) .up ⊗
              (Spider.strandObj K q n (k 1 - r) .up ⊗
                spiderUpTensor K q n (natWeightSubR (fun t : Fin (m' + 2) ↦ k t.succ.succ)
                  ⟨i', by omega⟩ s))) = _)
          rw [eqToHom_refl, Category.comp_id]
          simp only [Category.assoc]
          rw [associator_inv_naturality_right_assoc, ← associator_naturality_right,
            ← Category.assoc ((Spider.strandObj K q n (k 0) .up ⊗
              Spider.strandObj K q n (k 1) .up) ◁ _),
            MonoidalCategory.whisker_exchange]
          simp only [Category.assoc]
      · cases i with
        | zero =>
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          exact spiderTensorLadder_comm_EF_10 k hk r s h1 h3 (hsum' rfl)
        | succ i' =>
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
          -- Unfold `spiderTensorLadderE`, `spiderTensorLadderF`, and `eqToIso` on distant indices.
          change ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) s ▷ _) ≫ (α_ _ _ _).hom) ≫
            (Spider.strandObj K q n (k 0 - s) .up ◁ (Spider.strandObj K q n (k 1 + s) .up ◁
              spiderTensorLadderF K q n (fun t : Fin (m' + 2) ↦ k t.succ.succ)
                ⟨i', by omega⟩ r)) =
            (Spider.strandObj K q n (k 0) .up ◁ (Spider.strandObj K q n (k 1) .up ◁
              spiderTensorLadderF K q n (fun t : Fin (m' + 2) ↦ k t.succ.succ)
                ⟨i', by omega⟩ r)) ≫
            ((α_ _ _ _).inv ≫ (Spider.ladderE K q n (k 0) (k 1) s ▷ _) ≫ (α_ _ _ _).hom) ≫
            eqToHom (rfl : (Spider.strandObj K q n (k 0 - s) .up ⊗
              (Spider.strandObj K q n (k 1 + s) .up ⊗
                spiderUpTensor K q n (natWeightAddR (fun t : Fin (m' + 2) ↦ k t.succ.succ)
                  ⟨i', by omega⟩ r))) = _)
          rw [eqToHom_refl, Category.comp_id]
          simp only [Category.assoc]
          rw [associator_inv_naturality_right_assoc, ← associator_naturality_right,
            ← Category.assoc ((Spider.strandObj K q n (k 0) .up ⊗
              Spider.strandObj K q n (k 1) .up) ◁ _),
            MonoidalCategory.whisker_exchange]
          simp only [Category.assoc]
      · let pi : Fin (m + 1 - 1) := ⟨i, Nat.lt_of_succ_lt_succ hi⟩
        let pj : Fin (m + 1 - 1) := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
        have hne' : pi ≠ pj := fun h ↦
          hne (Fin.ext (by have := congrArg Fin.val h; dsimp [pi, pj] at this ⊢; omega))
        have hsum_rec : pi.val + 1 = pj.val → r + s ≤ k ⟨i + 1 + 1, by omega⟩ :=
          fun h ↦ hsum (by dsimp [pi, pj] at h ⊢; omega)
        have hsum'_rec : pj.val + 1 = pi.val → k ⟨j + 1 + 1, by omega⟩ + r + s ≤ n :=
          fun h ↦ hsum' (by dsimp [pi, pj] at h ⊢; omega)
        have ih := ih_m (fun t ↦ k t.succ) (fun t ↦ hk t.succ)
          pi pj hne' r s h1 h2 h3 h4 hsum_rec hsum'_rec
        have hcon := congrArg (Spider.strandObj K q n (k 0) .up ◁ ·) ih
        have heq := natWeight_comm_EF_eq (fun t ↦ k t.succ) pi pj hne' r s h1 h3 hsum_rec
        rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
          MonoidalCategory.whiskerLeft_comp, whiskerLeft_eqToIso_cons (k 0) heq] at hcon
        exact hcon

end SpiderTensorSerre

end Papers.arxiv_1210_6437

/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaSwitch

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square Switch Relation (2.10) and Theorem 3.2.1 (`thm:gamma`)

Completes the mirror square-switch identity (`repLadder_switch_EF`), lifts both directions of
Eq. (2.10) to `gammaFree` (`gammaFree_square_switch_FE`, `gammaFree_square_switch_EF`), verifies
that `gammaFree` vanishes on all spider relations (`gammaFree_vanishes_on_spiderRelPred`), and
constructs the $K$-linear strong monoidal pivotal functor
`gammaFunctor : Spider K q n ⥤ RepSLn hq.sub_inv_ne_zero n` (**Theorem 3.2.1 `thm:gamma`**).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory ExactPairing Finset TauCeti
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section SquareSwitch

variable {K : Type u} [Field K] {q : K}

attribute [local instance] repSLnRigidCategory repSLnPivotalCategory

/-- Mirror base case `(r = 1, s = 1)` of Eq. (2.10) (`hl : 1 ≤ l`). -/
private theorem repLadder_switch_one_one_EF (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) (hl : 1 ≤ l) :
    repLadderF hq n k l 1 ≫ repLadderE hq n (k + 1) (l - 1) 1 ≫
      ((eqToIso (congrArg (fundObj hq n) (show k + 1 - 1 = k by omega))).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq n) (show l - 1 + 1 = l by omega))).hom) =
    (if hk : 1 ≤ k then
      repLadderE hq n k l 1 ≫ repLadderF hq n (k - 1) (l + 1) 1 ≫
        ((eqToIso (congrArg (fundObj hq n) (show k - 1 + 1 = k by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq n) (show l + 1 - 1 = l by omega))).hom)
    else 0) + quantumInteger q ((l : ℤ) - k) • 𝟙 (fundObj hq n k ⊗ fundObj hq n l) := by
  by_cases hk : 1 ≤ k
  · have h1 := repLadder_switch_one_one hq n k l hk
    simp only [hl, hk, ↓reduceDIte] at h1 ⊢
    have hneg : quantumInteger q ((l : ℤ) - k) = -quantumInteger q ((k : ℤ) - l) := by
      rw [show (l : ℤ) - k = -((k : ℤ) - l) by ring, quantumInteger_neg]
    rw [h1, hneg, neg_smul, add_assoc, add_neg_cancel, add_zero]
  · -- `k = 0`, `1 ≤ l`: direct evaluation on `fundVec ∅ ⊗ fundVec T` using `commutator_subset_sum`
    have hk0 : k = 0 := by omega
    subst hk0
    have h0 : ¬ (1 ≤ 0) := by omega
    simp only [h0, ↓reduceDIte, zero_add]
    have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
    have hnq : (-q : K) ≠ 0 := neg_ne_zero.mpr hq0
    apply fundObj_tensor_ext; intro S T
    have hSe : S.val = ∅ := card_eq_zero.mp S.property
    simp only [hom_hom_comp_apply]
    rw [repLadderF_one_fundVec hq hl, hom_hom_tensor_smul, hom_hom_tensor_smul',
      map_sum, map_sum]
    have hterm : ∀ r ∈ (T.val \ S.val).attach,
        ((eqToIso (congrArg (fundObj hq n) (show 0 + 1 - 1 = 0 by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq n) (show l - 1 + 1 = l by omega))).hom).hom.hom
          ((repLadderE hq n (0 + 1) (l - 1) 1).hom.hom
            ((-q) ^ (-(invCount (T.val.erase r.val) {r.val} : ℤ) + (invCount S.val {r.val} : ℤ)) •
              BialgebraModule.tmul K (UqSl K q n)
                (fundVec (hq := hq) ⟨insert r.val S.val, by
                  rw [card_insert_of_notMem (mem_sdiff.mp r.property).right, S.property]⟩)
                (fundVec (hq := hq) ⟨T.val.erase r.val, by
                  rw [card_erase_of_mem (mem_sdiff.mp r.property).left, T.property]⟩))) =
        ((-1 : K) ^ (l - 1) * q ^ (-(1 : ℤ) - l) *
          q ^ (2 * (invCount {r.val} (T.val.erase r.val) : ℤ) + 2)) •
            BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T) := by
      intro r _
      have hr := mem_sdiff.mp r.property
      rw [hom_hom_tensor_smul, hom_hom_tensor_smul', repLadderE_one_fundVec hq (by omega)]
      simp only [Nat.sub_self, pow_zero, one_smul]
      have hsdiff_eq : insert r.val S.val \ T.val.erase r.val = {r.val} := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_singleton, mem_erase, hSe, notMem_empty, or_false]
        exact ⟨fun h ↦ h.left, fun h ↦ ⟨h, fun h' ↦ h'.left h⟩⟩
      have hmem : (⟨r.val, by rw [hsdiff_eq]; exact mem_singleton_self r.val⟩ :
          {x // x ∈ insert r.val S.val \ T.val.erase r.val}) ∈
          (insert r.val S.val \ T.val.erase r.val).attach := mem_attach _ _
      rw [sum_eq_single_of_mem ⟨r.val, by rw [hsdiff_eq]; exact mem_singleton_self r.val⟩ hmem]
      · rw [hom_hom_tensor_smul]
        have hcast : ∀ (a b : ℕ) (ha : a = 0) (hb : b = l)
            (X : SubsetCard n a) (Y : SubsetCard n b),
            ((eqToIso (congrArg (fundObj hq n) ha)).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq n) hb)).hom).hom.hom
              (BialgebraModule.tmul K (UqSl K q n) (fundVec X) (fundVec Y)) =
            BialgebraModule.tmul K (UqSl K q n)
              (fundVec (hq := hq) ⟨X.val, X.property.trans ha⟩)
              (fundVec (hq := hq) ⟨Y.val, Y.property.trans hb⟩) := by
          intro a b ha hb X Y; subst ha hb
          simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id, hom_hom_id_apply]
        rw [hcast _ _ (by omega) (by omega), smul_smul, ← zpow_add₀ hnq]
        have hS1 : (⟨(insert r.val S.val).erase r.val, by
            rw [erase_insert hr.right]; exact S.property⟩ : SubsetCard n 0) = S :=
          Subtype.ext (erase_insert hr.right)
        have hT1 : (⟨insert r.val (T.val.erase r.val), by
            rw [insert_erase hr.left]; exact T.property⟩ : SubsetCard n l) = T :=
          Subtype.ext (insert_erase hr.left)
        have hinv1 : ∀ x : Fin n, invCount S.val {x} = 0 := fun x ↦ by
          rw [hSe]; exact invCount_empty_left _
        have hinv2 : ∀ x : Fin n, invCount {x} S.val = 0 := fun x ↦ by
          rw [hSe]; exact invCount_empty_right _
        rw [hS1, hT1, erase_insert hr.right, hinv1, hinv2]
        congr 1
        have hsw : invCount {r.val} (T.val.erase r.val) +
            invCount (T.val.erase r.val) {r.val} = l - 1 := by
          have h := invCount_add_swap (disjoint_singleton_left.mpr (notMem_erase r.val T.val))
          rw [card_singleton, one_mul, card_erase_of_mem hr.left, T.property] at h; exact h
        have hswZ : (invCount {r.val} (T.val.erase r.val) : ℤ) +
            invCount (T.val.erase r.val) {r.val} =
            (l : ℤ) - 1 := by
          have : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
          rw [← this]; exact_mod_cast hsw
        rw [show (-q : K) = (-1 : K) * q by ring, mul_zpow]
        have hexp :
            -(invCount (T.val.erase r.val) {r.val} : ℤ) + (0 : ℕ) +
              (-(0 : ℕ) + (invCount {r.val} (T.val.erase r.val) : ℤ)) =
            (-(1 : ℤ) - l) + (2 * (invCount {r.val} (T.val.erase r.val) : ℤ) + 2) := by
          push_cast; linarith
        rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ hq0]
        have heven : (-1 : K) ^ (2 * (invCount {r.val} (T.val.erase r.val) : ℤ) + 2) = 1 := by
          rw [show 2 * (invCount {r.val} (T.val.erase r.val) : ℤ) + 2 =
            2 * ((invCount {r.val} (T.val.erase r.val) : ℤ) + 1) by ring,
            zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
        have hneg : (-1 : K) ^ (-(1 : ℤ) - l) = (-1 : K) ^ (l - 1) := by
          rw [← zpow_natCast (-1 : K)]
          have : -(1 : ℤ) - l = ((l - 1 : ℕ) : ℤ) - 2 * (l : ℤ) := by omega
          rw [this, zpow_sub₀ (by norm_num), zpow_mul, zpow_two, neg_one_mul, neg_neg,
            one_zpow, div_one]
        rw [heven, mul_one, hneg]; ring
      · intro x _ hne
        exfalso; apply hne; apply Subtype.ext
        have hx : x.val ∈ ({r.val} : Finset (Fin n)) := hsdiff_eq ▸ x.property
        exact mem_singleton.mp hx
    rw [sum_congr rfl hterm]
    erw [← sum_smul, smul_smul]
    have hid : (quantumInteger q ((l : ℤ) - (0 : ℕ)) • 𝟙 (fundObj hq n 0 ⊗ fundObj hq n l)).hom.hom
        (BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T)) =
        quantumInteger q (l : ℤ) • BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T) := by
      simp only [Nat.cast_zero, sub_zero]; rfl
    rw [hid]
    congr 1
    have hcomm := commutator_subset_sum hq S.val T.val
    rw [hSe, T.property, card_empty, empty_sdiff, sdiff_empty, sum_empty, zero_sub] at hcomm
    simp only [invCount_empty_right, Nat.cast_zero, neg_zero, zero_add] at hcomm
    have hsum :
        (-1 : K) ^ (l - 1) *
          ∑ r ∈ (T.val \ S.val).attach,
            (-1 : K) ^ (l - 1) * q ^ (-(1 : ℤ) - l) *
              q ^ (2 * (invCount {r.val} (T.val.erase r.val) : ℤ) + 2) =
        q ^ (-(1 : ℤ) - l) *
          ∑ r ∈ T.val, q ^ (2 * ((invCount {r} (T.val.erase r) : ℤ) + 1)) := by
      rw [hSe, sdiff_empty, ← sum_attach T.val
        (fun r ↦ q ^ (2 * ((invCount {r} (T.val.erase r) : ℤ) + 1))), mul_sum, mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      have hsq : (-1 : K) ^ (l - 1) * (-1 : K) ^ (l - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have h2 : 2 * ((invCount {r.val} (T.val.erase r.val) : ℤ) + 1) =
          2 * (invCount {r.val} (T.val.erase r.val) : ℤ) + 2 := by ring
      rw [h2]
      calc (-1 : K) ^ (l - 1) *
            ((-1 : K) ^ (l - 1) * q ^ (-(1 : ℤ) - l) *
              q ^ (2 * (invCount {r.val} (T.val.erase r.val) : ℤ) + 2))
          = ((-1 : K) ^ (l - 1) * (-1 : K) ^ (l - 1)) *
            (q ^ (-(1 : ℤ) - l) *
              q ^ (2 * (invCount {r.val} (T.val.erase r.val) : ℤ) + 2)) := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [hsum]
    have h1 := congrArg (fun x ↦ -(q ^ (-(1 : ℤ) - l) * x)) hcomm
    simp only [mul_neg, neg_neg] at h1
    rw [h1, ← mul_assoc, ← zpow_add₀ hq0, show -(1 : ℤ) - l + ((l : ℤ) - 0 + 1) = 0 by ring,
      zpow_zero, one_mul, show (0 : ℤ) - l = -(l : ℤ) by ring, quantumInteger_neg, neg_neg]

/-- Mirror `s = 1` case of Eq. (2.10) on `fundObj`, by induction on `r`. -/
private theorem repLadder_switch_r_one (hq : IsGenericQuantumParameter q) (n k l : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ l) (hkr : 1 ≤ k + r),
    repLadderF hq.sub_inv_ne_zero n k l r ≫ repLadderE hq.sub_inv_ne_zero n (k + r) (l - r) 1 =
      (if hk : 1 ≤ k then
        repLadderE hq.sub_inv_ne_zero n k l 1 ≫
          repLadderF hq.sub_inv_ne_zero n (k - 1) (l + 1) r ≫
          ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
              (by omega : k - 1 + r = k + r - 1))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
              (by omega : l + 1 - r = l - r + 1))).hom)
      else 0) +
      (if hr1 : 1 ≤ r then
        quantumInteger q ((l : ℤ) - k + 1 - r) •
          (repLadderF hq.sub_inv_ne_zero n k l (r - 1) ≫
            ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                (by omega : k + (r - 1) = k + r - 1))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                (by omega : l - (r - 1) = l - r + 1))).hom))
      else 0) := by
  intro r
  induction r with
  | zero =>
    intro _ hk1
    have hk : 1 ≤ k := by omega
    have h0 : ¬ (1 ≤ 0) := by omega
    simp only [hk, h0, ↓reduceDIte, repLadderF_zero, Category.id_comp]
    simp [eqToIso_refl]
  | succ r ih =>
    intro hr1 _
    let hq' := hq.sub_inv_ne_zero
    by_cases hr0 : r = 0
    · subst hr0
      simp only [Nat.zero_add, le_refl, ↓reduceDIte]
      have h11 := repLadder_switch_one_one_EF hq' n k l hr1
      have h2 := congrArg (· ≫
        ((eqToIso (congrArg (fundObj hq' n) (show k = k + 1 - 1 by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq' n) (show l = l - 1 + 1 by omega))).hom)) h11
      simp only [Category.assoc, Preadditive.add_comp, Linear.smul_comp, Category.id_comp] at h2
      have hL : ((eqToIso (congrArg (fundObj hq' n) (show k + 1 - 1 = k by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n) (show l - 1 + 1 = l by omega))).hom) ≫
          ((eqToIso (congrArg (fundObj hq' n) (show k = k + 1 - 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n) (show l = l - 1 + 1 by omega))).hom) = 𝟙 _ := by
        rw [eqToIso_tensor_comp]
        simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id]
      rw [hL, Category.comp_id] at h2
      rw [h2]
      congr 1
      · split_ifs with hk
        · simp only [Category.assoc, eqToIso_tensor_comp]
        · exact Limits.zero_comp
      · erw [repLadderF_zero, Category.id_comp]
        congr 1
        · congr 1; push_cast; ring
    · have hr_pos : 1 ≤ r := by omega
      have hqi_ne : quantumInteger q ((r + 1 : ℕ) : ℤ) ≠ 0 :=
        quantumInteger_ne_zero hq (by omega)
      apply smul_right_injective _ hqi_ne
      dsimp only
      have hFr := (repLadderF_comp_one hq n k l r).symm
      rw [← Linear.smul_comp, hFr, Category.assoc, Category.assoc,
        repLadderE_eqToIso hq' (a := k + r + 1) (b := k + (r + 1))
          (c := l - r - 1) (d := l - (r + 1)) (by omega) (by omega)]
      have h11 := repLadder_switch_one_one_EF hq' n (k + r) (l - r) (by omega)
      have h11' :
          repLadderF hq' n (k + r) (l - r) 1 ≫ repLadderE hq' n (k + r + 1) (l - r - 1) 1 =
          (repLadderE hq' n (k + r) (l - r) 1 ≫ repLadderF hq' n (k + r - 1) (l - r + 1) 1 ≫
            ((eqToIso (congrArg (fundObj hq' n)
                (show k + r - 1 + 1 = k + r + 1 - 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l - r + 1 - 1 = l - r - 1 + 1 by omega))).hom)) +
          quantumInteger q (((l - r : ℕ) : ℤ) - ((k + r : ℕ) : ℤ)) •
            ((eqToIso (congrArg (fundObj hq' n) (show k + r = k + r + 1 - 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n) (show l - r = l - r - 1 + 1 by omega))).hom) := by
        have h := congrArg (· ≫
          ((eqToIso (congrArg (fundObj hq' n) (show k + r = k + r + 1 - 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n) (show l - r = l - r - 1 + 1 by omega))).hom)) h11
        have hkr1 : 1 ≤ k + r := by omega
        simp only [hkr1, ↓reduceDIte, Category.assoc, eqToIso_tensor_comp, Preadditive.add_comp,
          Linear.smul_comp, Category.id_comp] at h
        have hL : ((eqToIso (congrArg (fundObj hq' n)
              (show k + r + 1 - 1 = k + r + 1 - 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n)
              (show l - r - 1 + 1 = l - r - 1 + 1 by omega))).hom) = 𝟙 _ := by
          simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id]
        rw [hL, Category.comp_id] at h
        exact h
      rw [← Category.assoc (repLadderF hq' n (k + r) (l - r) 1), h11', Preadditive.add_comp,
        Preadditive.comp_add]
      rw [← Category.assoc (repLadderF hq' n k l r), ← Category.assoc (repLadderF hq' n k l r),
        ih (by omega) (by omega)]
      simp only [hr_pos, ↓reduceDIte, Preadditive.add_comp, Linear.smul_comp, Linear.comp_smul,
        Category.assoc, eqToIso_tensor_comp]
      rw [smul_add]
      have hterm1 :
          (if hk : 1 ≤ k then
            repLadderE hq' n k l 1 ≫
              repLadderF hq' n (k - 1) (l + 1) r ≫
              ((eqToIso (congrArg (fundObj hq' n) (show k - 1 + r = k + r - 1 by omega))).hom ⊗ₘ
                (eqToIso (congrArg (fundObj hq' n) (show l + 1 - r = l - r + 1 by omega))).hom)
          else 0) ≫
          repLadderF hq' n (k + r - 1) (l - r + 1) 1 ≫
          ((eqToIso (congrArg (fundObj hq' n)
              (show k + r - 1 + 1 = k + (r + 1) - 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n)
              (show l - r + 1 - 1 = l - (r + 1) + 1 by omega))).hom) =
          quantumInteger q ((r + 1 : ℕ) : ℤ) •
            (if hk : 1 ≤ k then
              repLadderE hq' n k l 1 ≫
                repLadderF hq' n (k - 1) (l + 1) (r + 1) ≫
                ((eqToIso (congrArg (fundObj hq' n)
                    (show k - 1 + (r + 1) = k + (r + 1) - 1 by omega))).hom ⊗ₘ
                  (eqToIso (congrArg (fundObj hq' n)
                    (show l + 1 - (r + 1) = l - (r + 1) + 1 by omega))).hom)
            else 0) := by
        by_cases hk : 1 ≤ k
        · simp only [hk, ↓reduceDIte, Category.assoc]
          rw [reassoc_of% (repLadderF_eqToIso hq' (a := k - 1 + r) (b := k + r - 1)
            (c := l + 1 - r) (d := l - r + 1) (by omega) (by omega)), eqToIso_tensor_comp]
          have hstep := congrArg (repLadderE hq' n k l 1 ≫ · ≫
            ((eqToIso (congrArg (fundObj hq' n)
                (show k - 1 + (r + 1) = k + (r + 1) - 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l + 1 - (r + 1) = l - (r + 1) + 1 by omega))).hom))
            (repLadderF_comp_one hq n (k - 1) (l + 1) r)
          simp only [Category.assoc, eqToIso_tensor_comp, Linear.smul_comp,
            Linear.comp_smul] at hstep
          exact hstep
        · simp only [hk, ↓reduceDIte, Limits.zero_comp, smul_zero]
      have hterm2 :
          repLadderF hq' n k l (r - 1) ≫
            ((eqToIso (congrArg (fundObj hq' n) (show k + (r - 1) = k + r - 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n) (show l - (r - 1) = l - r + 1 by omega))).hom) ≫
            repLadderF hq' n (k + r - 1) (l - r + 1) 1 ≫
            ((eqToIso (congrArg (fundObj hq' n)
                (show k + r - 1 + 1 = k + (r + 1) - 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l - r + 1 - 1 = l - (r + 1) + 1 by omega))).hom) =
          quantumInteger q (r : ℤ) •
            (repLadderF hq' n k l r ≫
              ((eqToIso (congrArg (fundObj hq' n) (show k + r = k + (r + 1) - 1 by omega))).hom ⊗ₘ
                (eqToIso (congrArg (fundObj hq' n)
                  (show l - r = l - (r + 1) + 1 by omega))).hom)) := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        -- Simplify `(r' + 1) - 1` definitionally to `r'` in `repLadderF` and casts.
        change repLadderF hq' n k l r' ≫
            ((eqToIso (congrArg (fundObj hq' n)
                (show k + r' = k + (r' + 1) - 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l - r' = l - (r' + 1) + 1 by omega))).hom) ≫
            repLadderF hq' n (k + (r' + 1) - 1) (l - (r' + 1) + 1) 1 ≫
            ((eqToIso (congrArg (fundObj hq' n)
                (show k + (r' + 1) - 1 + 1 = k + (r' + 1 + 1) - 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l - (r' + 1) + 1 - 1 = l - (r' + 1 + 1) + 1 by omega))).hom) = _
        rw [← Category.assoc ((eqToIso _).hom ⊗ₘ _),
          repLadderF_eqToIso hq' (a := k + r') (b := k + (r' + 1) - 1)
            (c := l - r') (d := l - (r' + 1) + 1) (by omega) (by omega),
          Category.assoc, eqToIso_tensor_comp]
        have hstep := congrArg (· ≫
          ((eqToIso (congrArg (fundObj hq' n)
              (show k + (r' + 1) = k + (r' + 1 + 1) - 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n)
              (show l - (r' + 1) = l - (r' + 1 + 1) + 1 by omega))).hom))
          (repLadderF_comp_one hq n k l r')
        simp only [Category.assoc, eqToIso_tensor_comp, Linear.smul_comp] at hstep
        exact hstep
      rw [hterm1, hterm2, smul_smul, add_assoc]
      congr 1
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceDIte]
      -- Simplify `(r + 1) - 1` definitionally to `r` in the RHS `repLadderF` and casts.
      change _ = quantumInteger q ((r + 1 : ℕ) : ℤ) •
        (quantumInteger q ((l : ℤ) - k + 1 - ((r + 1 : ℕ) : ℤ)) •
          (repLadderF hq' n k l r ≫
            ((eqToIso (congrArg (fundObj hq' n)
                (show k + r = k + (r + 1) - 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l - r = l - (r + 1) + 1 by omega))).hom)))
      rw [← add_smul, smul_smul]
      congr 1
      have hqi := quantumInteger_switch_step hq' ((l : ℤ) - k) r
      have hsub1 : ((l - r : ℕ) : ℤ) - ((k + r : ℕ) : ℤ) = ((l : ℤ) - k) - 2 * r := by omega
      have hsub2 : (l : ℤ) - k + 1 - ((r + 1 : ℕ) : ℤ) = ((l : ℤ) - k) - r := by push_cast; ring
      rw [hsub1, hsub2, hqi]

/-- Mirror of **Square switch Eq. (2.10) (`eq:commutation`)** directly on `fundObj`, by induction
on `s`. -/
theorem repLadder_switch_EF (hq : IsGenericQuantumParameter q) (n k l : ℕ) :
    ∀ (s r : ℕ) (hr : r ≤ l) (hs : s ≤ k + r),
    repLadderF hq.sub_inv_ne_zero n k l r ≫ repLadderE hq.sub_inv_ne_zero n (k + r) (l - r) s =
      ∑ t ∈ range (min r s + 1),
        if ht : t ≤ min r s ∧ s - t ≤ k then
          qBinom q ((l : ℤ) - k + s - r) t •
            (repLadderE hq.sub_inv_ne_zero n k l (s - t) ≫
              repLadderF hq.sub_inv_ne_zero n (k - (s - t)) (l + (s - t)) (r - t) ≫
              ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                  (by omega : k - (s - t) + (r - t) = k + r - s))).hom ⊗ₘ
                (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                  (by omega : l + (s - t) - (r - t) = l - r + s))).hom))
        else 0 := by
  intro s
  induction s with
  | zero =>
    intro r hr _
    simp only [Nat.min_zero, Nat.zero_add, range_one, sum_singleton, le_refl, Nat.sub_zero,
      Nat.zero_le, and_self, ↓reduceDIte, qBinom_zero_right, one_smul, repLadderE_zero,
      Category.id_comp, Category.comp_id]
    simp
  | succ s ih =>
    intro r hr hs1
    let hq' := hq.sub_inv_ne_zero
    have hqi_ne : quantumInteger q ((s + 1 : ℕ) : ℤ) ≠ 0 :=
      quantumInteger_ne_zero hq (by omega)
    apply smul_right_injective _ hqi_ne
    dsimp only
    have hEs := (repLadderE_comp_one hq n (k + r) (l - r) s).symm
    rw [← Linear.comp_smul, hEs, ← Category.assoc (repLadderF hq' n k l r),
      ih r hr (by omega), Preadditive.sum_comp]
    let term : ℕ → (fundObj hq' n k ⊗ fundObj hq' n l ⟶
        fundObj hq' n (k + r - (s + 1)) ⊗ fundObj hq' n (l - r + (s + 1))) := fun t ↦
      if ht : t ≤ min r (s + 1) ∧ s + 1 - t ≤ k then
        repLadderE hq' n k l (s + 1 - t) ≫
          repLadderF hq' n (k - (s + 1 - t)) (l + (s + 1 - t)) (r - t) ≫
          ((eqToIso (congrArg (fundObj hq' n)
              (by omega : k - (s + 1 - t) + (r - t) = k + r - (s + 1)))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n)
              (by omega : l + (s + 1 - t) - (r - t) = l - r + (s + 1)))).hom)
      else 0
    have hsplit : ∀ t ∈ range (min r s + 1),
        (if ht : t ≤ min r s ∧ s - t ≤ k then
          qBinom q ((l : ℤ) - k + s - r) t •
            (repLadderE hq' n k l (s - t) ≫
              repLadderF hq' n (k - (s - t)) (l + (s - t)) (r - t) ≫
              ((eqToIso (congrArg (fundObj hq' n)
                  (by omega : k - (s - t) + (r - t) = k + r - s))).hom ⊗ₘ
                (eqToIso (congrArg (fundObj hq' n)
                  (by omega : l + (s - t) - (r - t) = l - r + s))).hom))
        else 0) ≫
          repLadderE hq' n (k + r - s) (l - r + s) 1 ≫
          ((eqToIso (congrArg (fundObj hq' n)
              (show k + r - s - 1 = k + r - (s + 1) by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n)
              (show l - r + s + 1 = l - r + (s + 1) by omega))).hom) =
        (qBinom q ((l : ℤ) - k + s - r) t * quantumInteger q ((s + 1 : ℕ) - (t : ℤ))) • term t +
        (qBinom q ((l : ℤ) - k + s - r) t *
            quantumInteger q (((l : ℤ) - k + s - r) + s + 1 - t)) • term (t + 1) := by
      intro t ht_mem
      have ht_le : t ≤ min r s := Nat.lt_succ_iff.mp (mem_range.mp ht_mem)
      by_cases hsk : s - t ≤ k
      · have ht : t ≤ min r s ∧ s - t ≤ k := ⟨ht_le, hsk⟩
        simp only [ht.left, ht.right, and_self, ↓reduceDIte, Linear.smul_comp, Category.assoc]
        rw [reassoc_of% (repLadderE_eqToIso hq' (a := k - (s - t) + (r - t)) (b := k + r - s)
          (c := l + (s - t) - (r - t)) (d := l - r + s) (by omega) (by omega)),
          eqToIso_tensor_comp]
        rw [← Category.assoc (repLadderF hq' n (k - (s - t)) (l + (s - t)) (r - t)),
          repLadder_switch_r_one hq n (k - (s - t)) (l + (s - t)) (r - t) (by omega) (by omega),
          Preadditive.add_comp, Preadditive.comp_add, smul_add]
        congr 1
        · by_cases hk1 : 1 ≤ k - (s - t)
          · have ht' : t ≤ min r (s + 1) ∧ s + 1 - t ≤ k := by omega
            simp only [hk1, ↓reduceDIte, term, ht'.left, ht'.right, and_self, Category.assoc,
              eqToIso_tensor_comp]
            have hEcomp' :
                repLadderE hq' n k l (s - t) ≫ repLadderE hq' n (k - (s - t)) (l + (s - t)) 1 ≫
                  ((eqToIso (congrArg (fundObj hq' n)
                      (show k - (s - t) - 1 = k - (s + 1 - t) by omega))).hom ⊗ₘ
                    (eqToIso (congrArg (fundObj hq' n)
                      (show l + (s - t) + 1 = l + (s + 1 - t) by omega))).hom) =
                quantumInteger q ((s + 1 - t : ℕ) : ℤ) • repLadderE hq' n k l (s + 1 - t) := by
              have hnat : ∀ (a b : ℕ) (hab : a = b)
                  (h1 : k - (s - t) - 1 = k - a) (h2 : l + (s - t) + 1 = l + a),
                  repLadderE hq' n k l (s - t) ≫ repLadderE hq' n (k - (s - t)) (l + (s - t)) 1 ≫
                    ((eqToIso (congrArg (fundObj hq' n) h1)).hom ⊗ₘ
                      (eqToIso (congrArg (fundObj hq' n) h2)).hom) =
                  quantumInteger q (a : ℤ) • repLadderE hq' n k l a →
                  repLadderE hq' n k l (s - t) ≫ repLadderE hq' n (k - (s - t)) (l + (s - t)) 1 ≫
                    ((eqToIso (congrArg (fundObj hq' n) (hab ▸ h1))).hom ⊗ₘ
                      (eqToIso (congrArg (fundObj hq' n) (hab ▸ h2))).hom) =
                  quantumInteger q (b : ℤ) • repLadderE hq' n k l b := by
                intro a b hab h1 h2; subst hab; exact id
              exact hnat (s - t + 1) (s + 1 - t) (by omega) (by omega) (by omega)
                (repLadderE_comp_one hq n k l (s - t))
            have hstep := congrArg (· ≫
              repLadderF hq' n (k - (s + 1 - t)) (l + (s + 1 - t)) (r - t) ≫
              ((eqToIso (congrArg (fundObj hq' n)
                  (show k - (s + 1 - t) + (r - t) = k + r - (s + 1) by omega))).hom ⊗ₘ
                (eqToIso (congrArg (fundObj hq' n)
                  (show l + (s + 1 - t) - (r - t) = l - r + (s + 1) by omega))).hom)) hEcomp'
            simp only [Category.assoc, Linear.smul_comp] at hstep
            rw [reassoc_of% (repLadderF_eqToIso hq' (a := k - (s - t) - 1) (b := k - (s + 1 - t))
              (c := l + (s - t) + 1) (d := l + (s + 1 - t)) (by omega) (by omega)),
              eqToIso_tensor_comp] at hstep
            rw [hstep, smul_smul]
            congr 1; congr 1; congr 1; omega
          · have hnot : ¬ (t ≤ min r (s + 1) ∧ s + 1 - t ≤ k) := by omega
            simp only [hk1, ↓reduceDIte, term, hnot, Limits.zero_comp, Limits.comp_zero, smul_zero]
        · by_cases hr1 : 1 ≤ r - t
          · have ht' : t + 1 ≤ min r (s + 1) ∧ s + 1 - (t + 1) ≤ k := by omega
            simp only [hr1, ↓reduceDIte, term, ht'.left, ht'.right, and_self, Linear.smul_comp,
              Linear.comp_smul, Category.assoc, eqToIso_tensor_comp, smul_smul]
            have he1 : s + 1 - (t + 1) = s - t := by omega
            have he2 : r - (t + 1) = r - t - 1 := by omega
            congr 1
            · congr 1; congr 1; omega
            · have hnat : ∀ (a b c d : ℕ) (hab : a = b) (hcd : c = d)
                  (h1 : k - a + c = k + r - (s + 1)) (h2 : l + a - c = l - r + (s + 1)),
                  repLadderE hq' n k l a ≫ repLadderF hq' n (k - a) (l + a) c ≫
                    ((eqToIso (congrArg (fundObj hq' n) h1)).hom ⊗ₘ
                      (eqToIso (congrArg (fundObj hq' n) h2)).hom) =
                  repLadderE hq' n k l b ≫ repLadderF hq' n (k - b) (l + b) d ≫
                    ((eqToIso (congrArg (fundObj hq' n) (hab ▸ hcd ▸ h1))).hom ⊗ₘ
                      (eqToIso (congrArg (fundObj hq' n) (hab ▸ hcd ▸ h2))).hom) := by
                intro a b c d hab hcd h1 h2; subst hab hcd; rfl
              exact hnat (s - t) (s + 1 - (t + 1)) (r - t - 1) (r - (t + 1)) he1.symm he2.symm
                (by omega) (by omega)
          · have hnot : ¬ (t + 1 ≤ min r (s + 1) ∧ s + 1 - (t + 1) ≤ k) := by omega
            simp only [hr1, ↓reduceDIte, term, hnot, Limits.zero_comp, Limits.comp_zero, smul_zero]
      · have hnot1 : ¬ (t ≤ min r s ∧ s - t ≤ k) := fun h ↦ hsk h.right
        have hnot2 : ¬ (t ≤ min r (s + 1) ∧ s + 1 - t ≤ k) := by omega
        have hnot3 : ¬ (t + 1 ≤ min r (s + 1) ∧ s + 1 - (t + 1) ≤ k) := by omega
        simp only [hnot1, ↓reduceDIte, term, hnot2, hnot3, Limits.zero_comp, smul_zero, add_zero]
    rw [sum_congr rfl hsplit, sum_add_distrib]
    have hRHS_eq :
        quantumInteger q ((s + 1 : ℕ) : ℤ) •
          ∑ j ∈ range (min r (s + 1) + 1),
            (if hj : j ≤ min r (s + 1) ∧ s + 1 - j ≤ k then
              qBinom q ((l : ℤ) - k + (s + 1 : ℕ) - r) j •
                (repLadderE hq' n k l (s + 1 - j) ≫
                  repLadderF hq' n (k - (s + 1 - j)) (l + (s + 1 - j)) (r - j) ≫
                  ((eqToIso (congrArg (fundObj hq' n)
                      (by omega : k - (s + 1 - j) + (r - j) = k + r - (s + 1)))).hom ⊗ₘ
                    (eqToIso (congrArg (fundObj hq' n)
                      (by omega : l + (s + 1 - j) - (r - j) = l - r + (s + 1)))).hom))
            else 0) =
        ∑ j ∈ range (min r (s + 1) + 1),
          (quantumInteger q ((s + 1 : ℕ) : ℤ) *
            qBinom q (((l : ℤ) - k + s - r) + 1) j) • term j := by
      rw [smul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      dsimp only [term]
      split_ifs with hj
      · rw [smul_smul]; congr 1; congr 1; congr 1; push_cast; ring
      · simp
    rw [hRHS_eq]
    set M : ℤ := (l : ℤ) - k + s - r
    have hsum1 :
        (∑ t ∈ range (min r s + 1),
          (qBinom q M t * quantumInteger q ((s + 1 : ℕ) - (t : ℤ))) • term t) =
        ∑ j ∈ range (min r (s + 1) + 1),
          (qBinom q M j * quantumInteger q ((s + 1 : ℕ) - (j : ℤ))) • term j := by
      by_cases hle : s + 1 ≤ r
      · have hm1 : min r s = s := Nat.min_eq_right (by omega)
        have hm2 : min r (s + 1) = s + 1 := Nat.min_eq_right hle
        rw [hm1, hm2]
        symm
        rw [sum_range_succ, sub_self, quantumInteger_zero, mul_zero, zero_smul, add_zero]
      · have hm : min r (s + 1) = min r s := by omega
        rw [hm]
    have hsum2 :
        (∑ t ∈ range (min r s + 1),
          (qBinom q M t * quantumInteger q (M + s + 1 - t)) • term (t + 1)) =
        ∑ j ∈ range (min r (s + 1) + 1),
          if 1 ≤ j then
            (qBinom q M (j - 1) * quantumInteger q (M + s + 2 - j)) • term j
          else 0 := by
      have h0 : ¬ (1 ≤ 0) := by omega
      symm
      rw [sum_range_succ']
      simp only [h0, ↓reduceIte, add_zero, Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel]
      symm
      by_cases hle : s + 1 ≤ r
      · have hm1 : min r s = s := Nat.min_eq_right (by omega)
        have hm2 : min r (s + 1) = s + 1 := Nat.min_eq_right hle
        rw [hm1, hm2]
        refine sum_congr rfl fun t _ ↦ ?_
        congr 1; congr 1; congr 1; push_cast; ring
      · have hm1 : min r s = r := Nat.min_eq_left (by omega)
        have hm2 : min r (s + 1) = r := Nat.min_eq_left (by omega)
        rw [hm1, hm2, sum_range_succ]
        have hterm0 : term (r + 1) = 0 := by
          dsimp only [term]
          have hnot : ¬ (r + 1 ≤ min r (s + 1) ∧ s + 1 - (r + 1) ≤ k) := by omega
          simp only [hnot, ↓reduceDIte]
        rw [hterm0, smul_zero, add_zero]
        refine sum_congr rfl fun t _ ↦ ?_
        congr 1; congr 1; congr 1; push_cast; ring
    rw [hsum1, hsum2, ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 1 ≤ j
    · simp only [hj, ↓reduceIte, ← add_smul, qBinom_switch_step hq M s j hj]
    · have hj0 : j = 0 := by omega
      subst hj0
      have h0 : ¬ (1 ≤ 0) := by omega
      simp only [h0, ↓reduceIte, add_zero, qBinom_zero_right, one_mul,
        Nat.cast_zero, sub_zero, mul_one]

/-- **Relation (2.10) (`eq:commutation`)** holds under `gammaFree`. -/
theorem gammaFree_square_switch_FE (hq : IsGenericQuantumParameter q) {n k l r s : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hs : s ≤ k) (hls : l + s ≤ n) (hr : r ≤ l + s)
    (hkr : k - s + r ≤ n) :
    (gammaFree hq.sub_inv_ne_zero n).map
      (FreeSpider.ladderE K n k l s ≫ FreeSpider.ladderF K n (k - s) (l + s) r -
        ∑ t ∈ Finset.range (min r s + 1),
          if ht : t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n then
            qBinom q ((k : ℤ) - l + r - s) t •
              (FreeSpider.ladderF K n k l (r - t) ≫
                FreeSpider.ladderE K n (k + (r - t)) (l - (r - t)) (s - t) ≫
                ((eqToIso (by congr 1; omega)).hom ⊗ₘ
                  (eqToIso (by congr 1; omega)).hom))
          else 0) = 0 := by
  let hq' := hq.sub_inv_ne_zero
  let F := gammaFree hq' n
  rw [Functor.map_sub, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi (((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫
    (μ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom)).mp
  apply (cancel_mono ((δ F (FreeSpider.strandObj K n (k - s + r) .up)
      (FreeSpider.strandObj K n (l + s - r) .up)).hom ≫
    ((strandIso hq' n (k - s + r) hkr).hom ⊗ₘ
      (strandIso hq' n (l + s - r) (by omega)).hom))).mp
  simp only [Category.assoc]
  -- Evaluate LHS
  have hLHS :
      ((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫ (μ F _ _).hom ≫
      (F.map (FreeSpider.ladderE K n k l s ≫ FreeSpider.ladderF K n (k - s) (l + s) r)).hom ≫
      (δ F _ _).hom ≫
      ((strandIso hq' n (k - s + r) hkr).hom ⊗ₘ (strandIso hq' n (l + s - r) (by omega)).hom) =
      repLadderE hq' n k l s ≫ repLadderF hq' n (k - s) (l + s) r := by
    rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    have hδμ : (δ F (FreeSpider.strandObj K n (k - s) .up)
        (FreeSpider.strandObj K n (l + s) .up)).hom ≫
        (μ F (FreeSpider.strandObj K n (k - s) .up)
          (FreeSpider.strandObj K n (l + s) .up)).hom = 𝟙 _ :=
      congrArg (fun f ↦ f.hom)
        (δ_μ F (FreeSpider.strandObj K n (k - s) .up) (FreeSpider.strandObj K n (l + s) .up))
    have hmid :
        ((strandIso hq' n (k - s) (by omega)).hom ⊗ₘ (strandIso hq' n (l + s) hls).hom) ≫
        ((strandIso hq' n (k - s) (by omega)).inv ⊗ₘ (strandIso hq' n (l + s) hls).inv) = 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
        MonoidalCategory.id_tensorHom_id]
    calc _ = (((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫ (μ F _ _).hom ≫
              (F.map (FreeSpider.ladderE K n k l s)).hom ≫ (δ F _ _).hom ≫
              ((strandIso hq' n (k - s) (by omega)).hom ⊗ₘ (strandIso hq' n (l + s) hls).hom)) ≫
            (((strandIso hq' n (k - s) (by omega)).inv ⊗ₘ (strandIso hq' n (l + s) hls).inv) ≫
              (μ F _ _).hom ≫ (F.map (FreeSpider.ladderF K n (k - s) (l + s) r)).hom ≫
              (δ F _ _).hom ≫
              ((strandIso hq' n (k - s + r) hkr).hom ⊗ₘ
                (strandIso hq' n (l + s - r) (by omega)).hom)) := by
              simp only [Category.assoc, reassoc_of% hmid, reassoc_of% hδμ]
      _ = repLadderE hq' n k l s ≫ repLadderF hq' n (k - s) (l + s) r := by
            rw [gammaFree_map_ladderE hq' hk hl hs hls,
              gammaFree_map_ladderF hq' (by omega) hls hr hkr]
  have hhom_sum : ∀ {X Y : RepSLn hq.sub_inv_ne_zero n} (S : Finset ℕ)
      (f : ℕ → (X ⟶ Y)), (∑ i ∈ S, f i).hom = ∑ i ∈ S, (f i).hom := fun S f ↦ by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a S ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact congrArg ((f a).hom + ·) ih
  rw [hLHS, repLadder_switch_FE hq n k l r s hs hr, Functor.map_sum, hhom_sum]
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases ht1 : t ≤ min r s ∧ r - t ≤ l
  · by_cases hkn : k + (r - t) ≤ n
    · simp only [ht1.left, ht1.right, hkn, and_self, ↓reduceDIte, Functor.map_smul,
        Functor.map_comp]
      -- Unfold `.hom` on full-subcategory scalar multiplication and composition.
      change qBinom q ((k : ℤ) - l + r - s) t • _ =
        ((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫ (μ F _ _).hom ≫
        (qBinom q ((k : ℤ) - l + r - s) t •
          ((F.map (FreeSpider.ladderF K n k l (r - t))).hom ≫
            (F.map (FreeSpider.ladderE K n (k + (r - t)) (l - (r - t)) (s - t))).hom ≫
            (F.map ((eqToIso (by congr 1; omega)).hom ⊗ₘ (eqToIso (by congr 1; omega)).hom)).hom)) ≫
        (δ F _ _).hom ≫
        ((strandIso hq' n (k - s + r) hkr).hom ⊗ₘ (strandIso hq' n (l + s - r) (by omega)).hom)
      rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
      congr 1
      have hδμ : (δ F (FreeSpider.strandObj K n (k + (r - t)) .up)
          (FreeSpider.strandObj K n (l - (r - t)) .up)).hom ≫
          (μ F (FreeSpider.strandObj K n (k + (r - t)) .up)
            (FreeSpider.strandObj K n (l - (r - t)) .up)).hom = 𝟙 _ :=
        congrArg (fun f ↦ f.hom)
          (δ_μ F (FreeSpider.strandObj K n (k + (r - t)) .up)
            (FreeSpider.strandObj K n (l - (r - t)) .up))
      have hδnat : (δ F (FreeSpider.strandObj K n (k + (r - t) - (s - t)) .up)
          (FreeSpider.strandObj K n (l - (r - t) + (s - t)) .up)).hom ≫
          ((F.map (eqToIso (by congr 1; omega)).hom).hom ⊗ₘ
            (F.map (eqToIso (by congr 1; omega)).hom).hom) =
          (F.map ((eqToIso (by congr 1; omega)).hom ⊗ₘ
            (eqToIso (by congr 1; omega)).hom)).hom ≫
          (δ F (FreeSpider.strandObj K n (k - s + r) .up)
            (FreeSpider.strandObj K n (l + s - r) .up)).hom :=
        congrArg (fun f ↦ f.hom) (Functor.OplaxMonoidal.δ_natural F
          (eqToIso (congrArg (fun m ↦ FreeSpider.strandObj K n m .up)
            (show k + (r - t) - (s - t) = k - s + r by omega))).hom
          (eqToIso (congrArg (fun m ↦ FreeSpider.strandObj K n m .up)
            (show l - (r - t) + (s - t) = l + s - r by omega))).hom)
      have hmid1 :
          ((strandIso hq' n (k + (r - t)) hkn).hom ⊗ₘ
            (strandIso hq' n (l - (r - t)) (by omega)).hom) ≫
          ((strandIso hq' n (k + (r - t)) hkn).inv ⊗ₘ
            (strandIso hq' n (l - (r - t)) (by omega)).inv) = 𝟙 _ := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
          MonoidalCategory.id_tensorHom_id]
      have hmid2 :
          ((strandIso hq' n (k + (r - t) - (s - t)) (by omega)).hom ⊗ₘ
            (strandIso hq' n (l - (r - t) + (s - t)) (by omega)).hom) ≫
          ((strandIso hq' n (k + (r - t) - (s - t)) (by omega)).inv ⊗ₘ
            (strandIso hq' n (l - (r - t) + (s - t)) (by omega)).inv) = 𝟙 _ := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
          MonoidalCategory.id_tensorHom_id]
      have heq_t :
          ((strandIso hq' n (k + (r - t) - (s - t)) (by omega)).inv ⊗ₘ
            (strandIso hq' n (l - (r - t) + (s - t)) (by omega)).inv) ≫
          ((F.map (eqToIso (by congr 1; omega)).hom).hom ⊗ₘ
            (F.map (eqToIso (by congr 1; omega)).hom).hom) ≫
          ((strandIso hq' n (k - s + r) hkr).hom ⊗ₘ
            (strandIso hq' n (l + s - r) (by omega)).hom) =
          ((eqToIso (congrArg (fundObj hq' n)
              (by omega : k + (r - t) - (s - t) = k - s + r))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n)
              (by omega : l - (r - t) + (s - t) = l + s - r))).hom) := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          strandIso_eqToIso (hab := by omega), strandIso_eqToIso (hab := by omega)]
      symm
      simp only [Category.assoc]
      rw [← reassoc_of% hδnat]
      calc _ = (((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫ (μ F _ _).hom ≫
                (F.map (FreeSpider.ladderF K n k l (r - t))).hom ≫ (δ F _ _).hom ≫
                ((strandIso hq' n (k + (r - t)) hkn).hom ⊗ₘ
                  (strandIso hq' n (l - (r - t)) (by omega)).hom)) ≫
              (((strandIso hq' n (k + (r - t)) hkn).inv ⊗ₘ
                  (strandIso hq' n (l - (r - t)) (by omega)).inv) ≫
                (μ F _ _).hom ≫
                (F.map (FreeSpider.ladderE K n (k + (r - t)) (l - (r - t)) (s - t))).hom ≫
                (δ F _ _).hom ≫
                ((strandIso hq' n (k + (r - t) - (s - t)) (by omega)).hom ⊗ₘ
                  (strandIso hq' n (l - (r - t) + (s - t)) (by omega)).hom)) ≫
              (((strandIso hq' n (k + (r - t) - (s - t)) (by omega)).inv ⊗ₘ
                  (strandIso hq' n (l - (r - t) + (s - t)) (by omega)).inv) ≫
                ((F.map (eqToIso _).hom).hom ⊗ₘ (F.map (eqToIso _).hom).hom) ≫
                ((strandIso hq' n (k - s + r) hkr).hom ⊗ₘ
                  (strandIso hq' n (l + s - r) (by omega)).hom)) := by
                simp only [Category.assoc, reassoc_of% hmid1, reassoc_of% hmid2, reassoc_of% hδμ]
        _ = _ := by
              rw [heq_t, gammaFree_map_ladderF hq' hk hl ht1.right hkn,
                gammaFree_map_ladderE hq' hkn (by omega) (by omega) (by omega)]
    · have h0 : ∀ {X Y : RepSLn hq.sub_inv_ne_zero n}, (0 : X ⟶ Y).hom = 0 := rfl
      simp only [ht1.left, ht1.right, hkn, and_self, and_false, ↓reduceDIte,
        repLadderF_eq_zero_of_gt hq' (n := n) (k := k) (l := l) (r := r - t) (by omega),
        Limits.zero_comp, smul_zero, Functor.map_zero, h0, Limits.comp_zero]
  · have hnot2 : ¬ (t ≤ min r s ∧ r - t ≤ l ∧ k + (r - t) ≤ n) := fun h ↦ ht1 ⟨h.left, h.right.left⟩
    have h0 : ∀ {X Y : RepSLn hq.sub_inv_ne_zero n}, (0 : X ⟶ Y).hom = 0 := rfl
    simp only [ht1, hnot2, ↓reduceDIte, Functor.map_zero, h0, Limits.zero_comp, Limits.comp_zero]

/-- Mirror of **Relation (2.10) (`eq:commutation`)** holds under `gammaFree`. -/
theorem gammaFree_square_switch_EF (hq : IsGenericQuantumParameter q) {n k l r s : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) (hr : r ≤ l) (hkr : k + r ≤ n) (hs : s ≤ k + r)
    (hls : l - r + s ≤ n) :
    (gammaFree hq.sub_inv_ne_zero n).map
      (FreeSpider.ladderF K n k l r ≫ FreeSpider.ladderE K n (k + r) (l - r) s -
        ∑ t ∈ Finset.range (min r s + 1),
          if ht : t ≤ min r s ∧ s - t ≤ k ∧ l + (s - t) ≤ n then
            qBinom q ((l : ℤ) - k + s - r) t •
              (FreeSpider.ladderE K n k l (s - t) ≫
                FreeSpider.ladderF K n (k - (s - t)) (l + (s - t)) (r - t) ≫
                ((eqToIso (by congr 1; omega)).hom ⊗ₘ
                  (eqToIso (by congr 1; omega)).hom))
          else 0) = 0 := by
  let hq' := hq.sub_inv_ne_zero
  let F := gammaFree hq' n
  rw [Functor.map_sub, sub_eq_zero]
  apply ObjectProperty.hom_ext
  apply (cancel_epi (((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫
    (μ F (FreeSpider.strandObj K n k .up) (FreeSpider.strandObj K n l .up)).hom)).mp
  apply (cancel_mono ((δ F (FreeSpider.strandObj K n (k + r - s) .up)
      (FreeSpider.strandObj K n (l - r + s) .up)).hom ≫
    ((strandIso hq' n (k + r - s) (by omega)).hom ⊗ₘ
      (strandIso hq' n (l - r + s) hls).hom))).mp
  simp only [Category.assoc]
  have hLHS :
      ((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫ (μ F _ _).hom ≫
      (F.map (FreeSpider.ladderF K n k l r ≫ FreeSpider.ladderE K n (k + r) (l - r) s)).hom ≫
      (δ F _ _).hom ≫
      ((strandIso hq' n (k + r - s) (by omega)).hom ⊗ₘ (strandIso hq' n (l - r + s) hls).hom) =
      repLadderF hq' n k l r ≫ repLadderE hq' n (k + r) (l - r) s := by
    rw [F.map_comp, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    have hδμ : (δ F (FreeSpider.strandObj K n (k + r) .up)
        (FreeSpider.strandObj K n (l - r) .up)).hom ≫
        (μ F (FreeSpider.strandObj K n (k + r) .up)
          (FreeSpider.strandObj K n (l - r) .up)).hom = 𝟙 _ :=
      congrArg (fun f ↦ f.hom)
        (δ_μ F (FreeSpider.strandObj K n (k + r) .up) (FreeSpider.strandObj K n (l - r) .up))
    have hmid :
        ((strandIso hq' n (k + r) hkr).hom ⊗ₘ (strandIso hq' n (l - r) (by omega)).hom) ≫
        ((strandIso hq' n (k + r) hkr).inv ⊗ₘ (strandIso hq' n (l - r) (by omega)).inv) = 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
        MonoidalCategory.id_tensorHom_id]
    calc _ = (((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫ (μ F _ _).hom ≫
              (F.map (FreeSpider.ladderF K n k l r)).hom ≫ (δ F _ _).hom ≫
              ((strandIso hq' n (k + r) hkr).hom ⊗ₘ (strandIso hq' n (l - r) (by omega)).hom)) ≫
            (((strandIso hq' n (k + r) hkr).inv ⊗ₘ (strandIso hq' n (l - r) (by omega)).inv) ≫
              (μ F _ _).hom ≫ (F.map (FreeSpider.ladderE K n (k + r) (l - r) s)).hom ≫
              (δ F _ _).hom ≫
              ((strandIso hq' n (k + r - s) (by omega)).hom ⊗ₘ
                (strandIso hq' n (l - r + s) hls).hom)) := by
              simp only [Category.assoc, reassoc_of% hmid, reassoc_of% hδμ]
      _ = repLadderF hq' n k l r ≫ repLadderE hq' n (k + r) (l - r) s := by
            rw [gammaFree_map_ladderF hq' hk hl hr hkr,
              gammaFree_map_ladderE hq' hkr (by omega) hs hls]
  have hhom_sum : ∀ {X Y : RepSLn hq.sub_inv_ne_zero n} (S : Finset ℕ)
      (f : ℕ → (X ⟶ Y)), (∑ i ∈ S, f i).hom = ∑ i ∈ S, (f i).hom := fun S f ↦ by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert a S ha ih =>
      rw [sum_insert ha, sum_insert ha]
      exact congrArg ((f a).hom + ·) ih
  rw [hLHS, repLadder_switch_EF hq n k l s r hr hs, Functor.map_sum, hhom_sum]
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  by_cases ht1 : t ≤ min r s ∧ s - t ≤ k
  · by_cases hln : l + (s - t) ≤ n
    · simp only [ht1.left, ht1.right, hln, and_self, ↓reduceDIte, Functor.map_smul,
        Functor.map_comp]
      -- Unfold `.hom` on full-subcategory scalar multiplication and composition.
      change qBinom q ((l : ℤ) - k + s - r) t • _ =
        ((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫ (μ F _ _).hom ≫
        (qBinom q ((l : ℤ) - k + s - r) t •
          ((F.map (FreeSpider.ladderE K n k l (s - t))).hom ≫
            (F.map (FreeSpider.ladderF K n (k - (s - t)) (l + (s - t)) (r - t))).hom ≫
            (F.map ((eqToIso (by congr 1; omega)).hom ⊗ₘ (eqToIso (by congr 1; omega)).hom)).hom)) ≫
        (δ F _ _).hom ≫
        ((strandIso hq' n (k + r - s) (by omega)).hom ⊗ₘ (strandIso hq' n (l - r + s) hls).hom)
      rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]
      congr 1
      have hδμ : (δ F (FreeSpider.strandObj K n (k - (s - t)) .up)
          (FreeSpider.strandObj K n (l + (s - t)) .up)).hom ≫
          (μ F (FreeSpider.strandObj K n (k - (s - t)) .up)
            (FreeSpider.strandObj K n (l + (s - t)) .up)).hom = 𝟙 _ :=
        congrArg (fun f ↦ f.hom)
          (δ_μ F (FreeSpider.strandObj K n (k - (s - t)) .up)
            (FreeSpider.strandObj K n (l + (s - t)) .up))
      have hδnat : (δ F (FreeSpider.strandObj K n (k - (s - t) + (r - t)) .up)
          (FreeSpider.strandObj K n (l + (s - t) - (r - t)) .up)).hom ≫
          ((F.map (eqToIso (by congr 1; omega)).hom).hom ⊗ₘ
            (F.map (eqToIso (by congr 1; omega)).hom).hom) =
          (F.map ((eqToIso (by congr 1; omega)).hom ⊗ₘ
            (eqToIso (by congr 1; omega)).hom)).hom ≫
          (δ F (FreeSpider.strandObj K n (k + r - s) .up)
            (FreeSpider.strandObj K n (l - r + s) .up)).hom :=
        congrArg (fun f ↦ f.hom) (Functor.OplaxMonoidal.δ_natural F
          (eqToIso (congrArg (fun m ↦ FreeSpider.strandObj K n m .up)
            (show k - (s - t) + (r - t) = k + r - s by omega))).hom
          (eqToIso (congrArg (fun m ↦ FreeSpider.strandObj K n m .up)
            (show l + (s - t) - (r - t) = l - r + s by omega))).hom)
      have hmid1 :
          ((strandIso hq' n (k - (s - t)) (by omega)).hom ⊗ₘ
            (strandIso hq' n (l + (s - t)) hln).hom) ≫
          ((strandIso hq' n (k - (s - t)) (by omega)).inv ⊗ₘ
            (strandIso hq' n (l + (s - t)) hln).inv) = 𝟙 _ := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
          MonoidalCategory.id_tensorHom_id]
      have hmid2 :
          ((strandIso hq' n (k - (s - t) + (r - t)) (by omega)).hom ⊗ₘ
            (strandIso hq' n (l + (s - t) - (r - t)) (by omega)).hom) ≫
          ((strandIso hq' n (k - (s - t) + (r - t)) (by omega)).inv ⊗ₘ
            (strandIso hq' n (l + (s - t) - (r - t)) (by omega)).inv) = 𝟙 _ := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
          MonoidalCategory.id_tensorHom_id]
      have heq_t :
          ((strandIso hq' n (k - (s - t) + (r - t)) (by omega)).inv ⊗ₘ
            (strandIso hq' n (l + (s - t) - (r - t)) (by omega)).inv) ≫
          ((F.map (eqToIso (by congr 1; omega)).hom).hom ⊗ₘ
            (F.map (eqToIso (by congr 1; omega)).hom).hom) ≫
          ((strandIso hq' n (k + r - s) (by omega)).hom ⊗ₘ
            (strandIso hq' n (l - r + s) hls).hom) =
          ((eqToIso (congrArg (fundObj hq' n)
              (by omega : k - (s - t) + (r - t) = k + r - s))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n)
              (by omega : l + (s - t) - (r - t) = l - r + s))).hom) := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
          strandIso_eqToIso (hab := by omega), strandIso_eqToIso (hab := by omega)]
      symm
      simp only [Category.assoc]
      rw [← reassoc_of% hδnat]
      calc _ = (((strandIso hq' n k hk).inv ⊗ₘ (strandIso hq' n l hl).inv) ≫ (μ F _ _).hom ≫
                (F.map (FreeSpider.ladderE K n k l (s - t))).hom ≫ (δ F _ _).hom ≫
                ((strandIso hq' n (k - (s - t)) (by omega)).hom ⊗ₘ
                  (strandIso hq' n (l + (s - t)) hln).hom)) ≫
              (((strandIso hq' n (k - (s - t)) (by omega)).inv ⊗ₘ
                  (strandIso hq' n (l + (s - t)) hln).inv) ≫
                (μ F _ _).hom ≫
                (F.map (FreeSpider.ladderF K n (k - (s - t)) (l + (s - t)) (r - t))).hom ≫
                (δ F _ _).hom ≫
                ((strandIso hq' n (k - (s - t) + (r - t)) (by omega)).hom ⊗ₘ
                  (strandIso hq' n (l + (s - t) - (r - t)) (by omega)).hom)) ≫
              (((strandIso hq' n (k - (s - t) + (r - t)) (by omega)).inv ⊗ₘ
                  (strandIso hq' n (l + (s - t) - (r - t)) (by omega)).inv) ≫
                ((F.map (eqToIso _).hom).hom ⊗ₘ (F.map (eqToIso _).hom).hom) ≫
                ((strandIso hq' n (k + r - s) (by omega)).hom ⊗ₘ
                  (strandIso hq' n (l - r + s) hls).hom)) := by
                simp only [Category.assoc, reassoc_of% hmid1, reassoc_of% hmid2, reassoc_of% hδμ]
        _ = _ := by
              rw [heq_t, gammaFree_map_ladderE hq' hk hl ht1.right hln,
                gammaFree_map_ladderF hq' (by omega) hln (by omega) (by omega)]
    · have h0 : ∀ {X Y : RepSLn hq.sub_inv_ne_zero n}, (0 : X ⟶ Y).hom = 0 := rfl
      simp only [ht1.left, ht1.right, hln, and_self, and_false, ↓reduceDIte,
        repLadderE_eq_zero_of_gt hq' (n := n) (k := k) (l := l) (s := s - t) (by omega),
        Limits.zero_comp, smul_zero, Functor.map_zero, h0, Limits.comp_zero]
  · have hnot2 : ¬ (t ≤ min r s ∧ s - t ≤ k ∧ l + (s - t) ≤ n) := fun h ↦ ht1 ⟨h.left, h.right.left⟩
    have h0 : ∀ {X Y : RepSLn hq.sub_inv_ne_zero n}, (0 : X ⟶ Y).hom = 0 := rfl
    simp only [ht1, hnot2, ↓reduceDIte, Functor.map_zero, h0, Limits.zero_comp, Limits.comp_zero]

end SquareSwitch

section GammaTheorem

variable {K : Type u} [Field K] {q : K}

attribute [local instance] repSLnRigidCategory repSLnPivotalCategory

/-- `gammaFree` vanishes on every generating spider relation in `SpiderRelPred K q n`. -/
theorem gammaFree_vanishes_on_spiderRelPred (hq : IsGenericQuantumParameter q) (n : ℕ)
    {X Y : FreeSpider K n} {g : X ⟶ Y} (hrel : SpiderRelPred K q n g) :
    (gammaFree hq.sub_inv_ne_zero n).map g = 0 := by
  let hq' := hq.sub_inv_ne_zero
  cases hrel with
  | switch_up k hk hkn => exact gammaFree_switch_up hq' hk hkn
  | switch_down k hk hkn => exact gammaFree_switch_down hq' hk hkn
  | bigon1 k l hkl => exact gammaFree_bigon1 hq hkl
  | bigon2_left k l hkl => exact gammaFree_bigon2_left hq hkl
  | bigon2_right k l hkl => exact gammaFree_bigon2_right hq hkl
  | assoc_merge k l m hklm => exact gammaFree_assoc_merge hq' hklm
  | coassoc_split k l m hklm => exact gammaFree_coassoc_split hq' hklm
  | tag_migration1 k l hk hl hkl => exact gammaFree_tag_migration1 hq' hk hl hkl
  | tag_migration1_mirror k l hk hl hkl => exact gammaFree_tag_migration1_mirror hq' hk hl hkl
  | tag_migration2 k l hk hl hkl => exact gammaFree_tag_migration2 hq' hk hl hkl
  | tag_migration2_mirror k l hk hl hkl => exact gammaFree_tag_migration2_mirror hq' hk hl hkl
  | square_removal_E k l r s hk hl hrs hlrs =>
      exact gammaFree_square_removal_E hq hk hl hrs hlrs
  | square_removal_F k l r s hk hl hrs hkrs =>
      exact gammaFree_square_removal_F hq hk hl hrs hkrs
  | square_switch_FE k l r s hk hl hs hls hr hkr =>
      exact gammaFree_square_switch_FE hq hk hl hs hls hr hkr
  | square_switch_EF k l r s hk hl hr hkr hs hls =>
      exact gammaFree_square_switch_EF hq hk hl hr hkr hs hls

/-- **Theorem 3.2.1 (`thm:gamma`)** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`):
there is a well-defined $K$-linear strong monoidal pivotal functor
$$\Gamma_n : \mathcal{S}p(\mathrm{SL}_n) \to \mathcal{R}ep(\mathrm{SL}_n)$$
sending $k^+$ to $\bigwedge_q^k \mathbb{C}_q^n$ and the merge, split, and tag generators to the
quantum exterior multiplication, comultiplication, and duality maps. -/
@[expose]
def gammaFunctor (hq : IsGenericQuantumParameter q) (n : ℕ) :
    Spider K q n ⥤ RepSLn hq.sub_inv_ne_zero n :=
  Spider.lift (gammaData hq.sub_inv_ne_zero n) (gammaFree_vanishes_on_spiderRelPred hq n)

instance gammaFunctor_additive (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (gammaFunctor hq n).Additive :=
  Spider.lift_additive _ _

instance gammaFunctor_linear (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (gammaFunctor hq n).Linear K :=
  Spider.lift_linear _ _

instance gammaFunctorMonoidal (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (gammaFunctor hq n).Monoidal :=
  Spider.liftMonoidal _ _

instance gammaFunctor_isPivotal (hq : IsGenericQuantumParameter q) (n : ℕ) :
    (gammaFunctor hq n).IsPivotal :=
  Spider.lift_isPivotal _ _

/-- `gammaFunctor` agrees with `gammaFree` on morphisms in the image of `toSpider`. -/
theorem gammaFunctor_map_toSpider (hq : IsGenericQuantumParameter q) (n : ℕ)
    {X Y : FreeSpider K n} (f : X ⟶ Y) :
    (gammaFunctor hq n).map ((toSpider K q n).map f) =
      (gammaFree hq.sub_inv_ne_zero n).map f :=
  Spider.lift_comp_toSpider _ _ f

end GammaTheorem

end Papers.arxiv_1210_6437


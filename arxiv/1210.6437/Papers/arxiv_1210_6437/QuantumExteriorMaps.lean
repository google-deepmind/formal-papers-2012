/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumExteriorMul

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Comultiplication $M'_{k,l}$ and Duality Isomorphism $D_k$ (Lemma 3.1.1)

Formalizes the comultiplication morphism `qExtComul` ($M'_{k,l}$) and the duality morphism and
isomorphism `qExtDual` / `qExtDualIso` ($D_k$) from **Lemma 3.1.1 (`lem:slnmaps`)** of
Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`, §3.1). Multiplication `qExtMul` ($M_{k,l}$) is
defined in `QuantumExteriorMul.lean`, and the pivotal subcategory `RepSLn` lives in `RepSLn.lean`.
-/

public noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory MonoidalCategory Finset TauCeti
open PaperLib.DrinfeldJimbo PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

section GeneratingMapsEquiv

variable {K : Type*} [Field K] {q : K}

/-! ### 3. Lemma 3.1.1 (`lem:slnmaps`), part 1: Comultiplication morphism $M'_{k,l}$ -/

/-- Helper bijection between `k`-subsets of `swapElem S a b` containing `b` and `k`-subsets of `S`
containing `a` (when `a ∈ S, b ∉ S`). -/
private theorem sum_powersetCard_swap_mem {α : Type*} [AddCommMonoid α] {n k : ℕ}
    {S : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∉ S)
    (f : {T' // T' ∈ powersetCard k (swapElem S a b)} → α)
    (g : {T // T ∈ powersetCard k S} → α)
    (hfg : ∀ (T' : {T' // T' ∈ powersetCard k (swapElem S a b)}) (_hbT' : b ∈ T'.val)
      (hmem : swapElem T'.val b a ∈ powersetCard k S),
      f T' = g ⟨swapElem T'.val b a, hmem⟩) :
    ∑ T' ∈ (powersetCard k (swapElem S a b)).attach.filter (fun T' ↦ b ∈ T'.val), f T' =
      ∑ T ∈ (powersetCard k S).attach.filter (fun T ↦ a ∈ T.val), g T := by
  have ha_not : ∀ {T' : Finset (Fin n)}, T' ⊆ swapElem S a b → a ∉ T' := fun hsub ha ↦ by
    rcases swapElem_mem_iff.mp (hsub ha) with heq | ⟨hne, _⟩
    · exact hab heq
    · exact hne rfl
  refine sum_bij'
    (fun T' hT' ↦ ⟨swapElem T'.val b a, by
      rw [mem_filter] at hT'; have h := mem_powersetCard.mp T'.property
      rw [mem_powersetCard]; refine ⟨?_, (card_swapElem hT'.right (ha_not h.left)).trans h.right⟩
      intro x hx; rcases swapElem_mem_iff.mp hx with rfl | ⟨hxb, hxT'⟩
      · exact haS
      · rcases swapElem_mem_iff.mp (h.left hxT') with rfl | ⟨_, hxS⟩
        · exact absurd rfl hxb
        · exact hxS⟩)
    (fun T hT ↦ ⟨swapElem T.val a b, by
      rw [mem_filter] at hT; have h := mem_powersetCard.mp T.property
      have hbT : b ∉ T.val := fun hb ↦ hbS (h.left hb)
      rw [mem_powersetCard]; refine ⟨?_, (card_swapElem hT.right hbT).trans h.right⟩
      intro x hx; rcases swapElem_mem_iff.mp hx with rfl | ⟨hxa, hxT⟩
      · exact swapElem_mem_iff.mpr (Or.inl rfl)
      · exact swapElem_mem_iff.mpr (Or.inr ⟨hxa, h.left hxT⟩)⟩)
    (fun T' _ ↦ mem_filter.mpr ⟨mem_attach _ _, swapElem_mem_iff.mpr (Or.inl rfl)⟩)
    (fun T _ ↦ mem_filter.mpr ⟨mem_attach _ _, swapElem_mem_iff.mpr (Or.inl rfl)⟩)
    (fun T' hT' ↦ Subtype.ext (swapElem_swapElem (mem_filter.mp hT').right
      (ha_not (mem_powersetCard.mp T'.property).left)))
    (fun T hT ↦ Subtype.ext (swapElem_swapElem (mem_filter.mp hT).right
      (fun hb ↦ hbS ((mem_powersetCard.mp T.property).left hb))))
    (fun T' hT' ↦ hfg T' (mem_filter.mp hT').right _)

/-- Helper bijection between `k`-subsets of `swapElem S a b` not containing `b` and `k`-subsets of
`S` not containing `a` (when `a ∈ S, b ∉ S`). -/
private theorem sum_powersetCard_swap_notMem {α : Type*} [AddCommMonoid α] {n k : ℕ}
    {S : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) (hbS : b ∉ S)
    (f : {T' // T' ∈ powersetCard k (swapElem S a b)} → α)
    (g : {T // T ∈ powersetCard k S} → α)
    (hfg : ∀ (T' : {T' // T' ∈ powersetCard k (swapElem S a b)}) (_hbT' : b ∉ T'.val)
      (hmem : T'.val ∈ powersetCard k S), f T' = g ⟨T'.val, hmem⟩) :
    ∑ T' ∈ (powersetCard k (swapElem S a b)).attach.filter (fun T' ↦ b ∉ T'.val), f T' =
      ∑ T ∈ (powersetCard k S).attach.filter (fun T ↦ a ∉ T.val), g T := by
  refine sum_bij'
    (fun T' hT' ↦ ⟨T'.val, by
      rw [mem_filter] at hT'; have h := mem_powersetCard.mp T'.property
      rw [mem_powersetCard]; refine ⟨fun x hx ↦ ?_, h.right⟩
      rcases swapElem_mem_iff.mp (h.left hx) with rfl | ⟨_, hxS⟩
      · exact absurd hx hT'.right
      · exact hxS⟩)
    (fun T hT ↦ ⟨T.val, by
      rw [mem_filter] at hT; have h := mem_powersetCard.mp T.property
      rw [mem_powersetCard]
      exact ⟨fun x hx ↦ swapElem_mem_iff.mpr (Or.inr ⟨fun heq ↦ hT.right (heq ▸ hx), h.left hx⟩),
        h.right⟩⟩)
    (fun T' _ ↦ mem_filter.mpr ⟨mem_attach _ _, fun ha ↦ by
      rcases swapElem_mem_iff.mp ((mem_powersetCard.mp T'.property).left ha) with heq | ⟨hne, _⟩
      · exact hab heq
      · exact hne rfl⟩)
    (fun T _ ↦ mem_filter.mpr
      ⟨mem_attach _ _, fun hb ↦ hbS ((mem_powersetCard.mp T.property).left hb)⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun T' hT' ↦ hfg T' (mem_filter.mp hT').right _)

/-- Helper bijection pairing `a ∈ T, b ∉ T` with `b ∈ T', a ∉ T'` inside `powersetCard k S`
when both `a, b ∈ S`. -/
private theorem sum_powersetCard_cancel {α : Type*} [AddCommGroup α] {n k : ℕ}
    {S : Finset (Fin n)} {a b : Fin n} (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∈ S)
    (f g : {T // T ∈ powersetCard k S} → α)
    (hfg : ∀ (T : {T // T ∈ powersetCard k S}) (_haT : a ∈ T.val) (_hbT : b ∉ T.val)
      (hmem : swapElem T.val a b ∈ powersetCard k S),
      f T + g ⟨swapElem T.val a b, hmem⟩ = 0) :
    (∑ T ∈ (powersetCard k S).attach.filter (fun T ↦ a ∈ T.val ∧ b ∉ T.val), f T) +
      (∑ T' ∈ (powersetCard k S).attach.filter (fun T' ↦ b ∈ T'.val ∧ a ∉ T'.val), g T') = 0 := by
  rw [add_eq_zero_iff_eq_neg, ← sum_neg_distrib]
  refine sum_bij'
    (fun T hT ↦ ⟨swapElem T.val a b, by
      rw [mem_filter] at hT; have h := mem_powersetCard.mp T.property
      rw [mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, (card_swapElem hT.right.left hT.right.right).trans h.right⟩
      rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT⟩
      · exact hbS
      · exact h.left hxT⟩)
    (fun T' hT' ↦ ⟨swapElem T'.val b a, by
      rw [mem_filter] at hT'; have h := mem_powersetCard.mp T'.property
      rw [mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, (card_swapElem hT'.right.left hT'.right.right).trans h.right⟩
      rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT'⟩
      · exact haS
      · exact h.left hxT'⟩)
    (fun T _ ↦ mem_filter.mpr ⟨mem_attach _ _, swapElem_mem_iff.mpr (Or.inl rfl), by
      rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩⟩)
    (fun T' _ ↦ mem_filter.mpr ⟨mem_attach _ _, swapElem_mem_iff.mpr (Or.inl rfl), by
      rw [swapElem_mem_iff]; push Not; exact ⟨hab.symm, fun h ↦ absurd rfl h⟩⟩)
    (fun T hT ↦ Subtype.ext
      (swapElem_swapElem (mem_filter.mp hT).right.left (mem_filter.mp hT).right.right))
    (fun T' hT' ↦ Subtype.ext
      (swapElem_swapElem (mem_filter.mp hT').right.left (mem_filter.mp hT').right.right))
    (fun T hT ↦ eq_neg_of_add_eq_zero_left
      (hfg T (mem_filter.mp hT).right.left (mem_filter.mp hT).right.right _))

private theorem sdiff_swapElem_self {n : ℕ} {S T' : Finset (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (haS : a ∈ S) (hbS : b ∉ S) (hbT' : b ∈ T') :
    swapElem S a b \ T' = S \ swapElem T' b a := by
  ext x; simp only [mem_sdiff, swapElem_mem_iff]
  by_cases hxa : x = a <;> by_cases hxb : x = b
  · exact absurd (hxa.symm.trans hxb) hab
  · subst hxa; simp [hab, haS]
  · subst hxb; simp [hbT', hbS]
  · simp [hxa, hxb]

private theorem sdiff_swapElem_notMem {n : ℕ} {S T' : Finset (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (hbT' : b ∉ T') :
    swapElem S a b \ T' = swapElem (S \ T') a b := by
  ext x; simp only [mem_sdiff, swapElem_mem_iff]
  by_cases hxa : x = a <;> by_cases hxb : x = b
  · exact absurd (hxa.symm.trans hxb) hab
  · subst hxa; simp [hab]
  · subst hxb; simp [hbT']
  · simp [hxa, hxb]

private theorem swapElem_sdiff_swapElem {n : ℕ} {S T : Finset (Fin n)} {a b : Fin n}
    (hab : a ≠ b) (hbS : b ∈ S) (haT : a ∈ T) (hbT : b ∉ T) :
    swapElem (S \ swapElem T a b) a b = S \ T := by
  ext x; simp only [mem_sdiff, swapElem_mem_iff]
  by_cases hxa : x = a <;> by_cases hxb : x = b
  · exact absurd (hxa.symm.trans hxb) hab
  · subst hxa; simp [hab, haT]
  · subst hxb; simp [hbS, hbT]
  · simp [hxa, hxb]

private def qExtComulKLinear (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    QExtMod hq n (k + l) →ₗ[K]
      BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l) :=
  (BialgebraModule.tensorEquiv K (UqSl K q n) _ _).symm.toLinearMap ∘ₗ
    TensorProduct.map QExtMod.toFinsuppEquiv.symm.toLinearMap
      QExtMod.toFinsuppEquiv.symm.toLinearMap ∘ₗ
    qExtComulLinear q n k l ∘ₗ QExtMod.toFinsuppEquiv.toLinearMap

private theorem qExtComulKLinear_basis (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (S : SubsetCard n (k + l)) :
    qExtComulKLinear hq n k l (QExtMod.basisVec S) =
      ((-1 : K) ^ (k * l)) •
        ∑ T ∈ (powersetCard k S.val).attach,
          ((-q) ^ (-(invCount (S.val \ T.val) T.val : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (QExtMod.basisVec ⟨T.val, (mem_powersetCard.mp T.property).right⟩)
              (QExtMod.basisVec ⟨S.val \ T.val, by
                have h := mem_powersetCard.mp T.property
                rw [card_sdiff_of_subset h.left, S.property, h.right]; omega⟩) := by
  simp only [qExtComulKLinear, LinearMap.comp_apply, LinearEquiv.coe_coe,
    QExtMod.toFinsuppEquiv_basisVec, qExtComulLinear_basis, map_smul, map_sum,
    TensorProduct.map_tmul]
  congr 1; refine sum_congr rfl fun T _ ↦ ?_
  rw [BialgebraModule.tensorEquiv_symm_tmul]; rfl

private theorem qExtComulKLinear_smul_ckmE (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (i : Fin (n - 1)) (S : SubsetCard n (k + l)) :
    qExtComulKLinear hq n k l (ckmE q i • QExtMod.basisVec S) =
      ckmE q i • qExtComulKLinear hq n k l (QExtMod.basisVec S) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  set a : Fin n := ⟨i.val + 1, by omega⟩; set b : Fin n := ⟨i.val, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  rw [QExtMod.ckmE_smul_basisVec, qExtComulKLinear_basis, smul_comm, smul_sum]
  have hterm : ∀ T ∈ (powersetCard k S.val).attach,
      ckmE q i • (((-q) ^ (-(invCount (S.val \ T.val) T.val : ℤ))) •
        BialgebraModule.tmul K (UqSl K q n)
          (QExtMod.basisVec (hq := hq) ⟨T.val, (mem_powersetCard.mp T.property).right⟩)
          (QExtMod.basisVec (hq := hq) ⟨S.val \ T.val, by
            have h := mem_powersetCard.mp T.property
            rw [card_sdiff_of_subset h.left, S.property, h.right, Nat.add_sub_cancel_left]⟩)) =
      ((-q) ^ (-(invCount (S.val \ T.val) T.val : ℤ))) •
        (BialgebraModule.tmul K (UqSl K q n)
          (ckmE q i • QExtMod.basisVec ⟨T.val, (mem_powersetCard.mp T.property).right⟩)
          (ckmK q i • QExtMod.basisVec ⟨S.val \ T.val, by
            have h := mem_powersetCard.mp T.property
            rw [card_sdiff_of_subset h.left, S.property, h.right, Nat.add_sub_cancel_left]⟩) +
        BialgebraModule.tmul K (UqSl K q n)
          (QExtMod.basisVec ⟨T.val, (mem_powersetCard.mp T.property).right⟩)
          (ckmE q i • QExtMod.basisVec ⟨S.val \ T.val, by
            have h := mem_powersetCard.mp T.property
            rw [card_sdiff_of_subset h.left, S.property, h.right, Nat.add_sub_cancel_left]⟩)) :=
    fun T _ ↦ by rw [smul_comm, smul_tmul_of_comul_add (comul_ckmE q i), one_smul]
  rw [sum_congr rfl hterm]
  simp_rw [smul_add, sum_add_distrib]
  by_cases hS : a ∈ S.val ∧ b ∉ S.val
  · rw [dite_eq_left (by simpa [a, b] using hS), qExtComulKLinear_basis]
    congr 1
    set S' : SubsetCard n (k + l) :=
      ⟨swapElem S.val a b, (card_swapElem hS.left hS.right).trans S.property⟩
    rw [← sum_filter_add_sum_filter_not (powersetCard k S'.val).attach (fun T' ↦ b ∈ T'.val)]
    congr 1
    · rw [show ∑ T ∈ (powersetCard k S.val).attach, _ =
          ∑ T ∈ (powersetCard k S.val).attach.filter (fun T ↦ a ∈ T.val), _ from
          (sum_subset (filter_subset _ _) fun T _ hn ↦ by
            have haT : a ∉ T.val := fun h ↦ hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
            simp [QExtMod.ckmE_smul_basisVec, a, haT]).symm]
      refine sum_powersetCard_swap_mem hab hS.left hS.right _ _ fun T' hbT' hmem ↦ ?_
      have hsub := (mem_powersetCard.mp T'.property).left
      have haT' : a ∉ T'.val := fun ha ↦ by
        rcases swapElem_mem_iff.mp (hsub ha) with heq | ⟨hne, _⟩
        · exact hab heq
        · exact hne rfl
      set T := swapElem T'.val b a
      have haT : a ∈ T := swapElem_mem_iff.mpr (Or.inl rfl)
      have hbT : b ∉ T := by
        rw [swapElem_mem_iff]; push Not; exact ⟨hab.symm, fun h ↦ absurd rfl h⟩
      have hT_back : swapElem T a b = T'.val := swapElem_swapElem hbT' haT'
      have hdiff : S'.val \ T'.val = S.val \ T := sdiff_swapElem_self hab hS.left hS.right hbT'
      have hnb : b ∉ S.val \ T := fun h ↦ hS.right (mem_sdiff.mp h).left
      have hna : a ∉ S.val \ T := fun h ↦ (mem_sdiff.mp h).right haT
      have hkw : qExtKWeight q i (S.val \ T) = 1 := by simp [qExtKWeight, a, b, hna, hnb]
      dsimp only [T] at hkw
      have hinv : invCount (S'.val \ T'.val) T'.val = invCount (S.val \ T) T := by
        rw [hdiff, ← hT_back]
        have h1 := invCount_swapElem_adj_right i (S := S.val \ T) haT hbT
        dsimp only [a, b] at hnb h1 ⊢; simp only [hnb, ↓reduceIte] at h1; omega
      simp only [QExtMod.ckmE_smul_basisVec, QExtMod.ckmK_smul_basisVec, hkw, one_smul, hinv]
      rw [dite_eq_left (by simpa [a, b] using ⟨haT, hbT⟩)]
      congr 1
      rw [show (⟨T'.val, (mem_powersetCard.mp T'.property).right⟩ : SubsetCard n k) =
            ⟨swapElem T ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩,
              (card_swapElem haT hbT).trans
                (by rw [card_swapElem hbT' haT']
                    exact (mem_powersetCard.mp T'.property).right)⟩
          from Subtype.ext hT_back.symm]
      rw [show (⟨S'.val \ T'.val, by
            have h := mem_powersetCard.mp T'.property
            rw [card_sdiff_of_subset h.left, S'.property, h.right, Nat.add_sub_cancel_left]⟩ :
              SubsetCard n l) =
          ⟨S.val \ T, by
            have h := mem_powersetCard.mp hmem
            rw [card_sdiff_of_subset h.left, S.property, h.right, Nat.add_sub_cancel_left]⟩
          from Subtype.ext hdiff]
    · rw [show ∑ T ∈ (powersetCard k S.val).attach, _ =
          ∑ T ∈ (powersetCard k S.val).attach.filter (fun T ↦ a ∉ T.val), _ from
          (sum_subset (filter_subset _ _) fun T _ hn ↦ by
            have haT : a ∈ T.val := by
              by_contra h; exact hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
            have hna : a ∉ S.val \ T.val := fun h ↦ (mem_sdiff.mp h).right haT
            simp [QExtMod.ckmE_smul_basisVec, a, hna]).symm]
      refine sum_powersetCard_swap_notMem hab hS.right _ _ fun T' hbT' _ ↦ ?_
      have haT' : a ∉ T'.val := fun ha ↦ by
        rcases swapElem_mem_iff.mp ((mem_powersetCard.mp T'.property).left ha) with
          heq | ⟨hne, _⟩
        · exact hab heq
        · exact hne rfl
      have haD : a ∈ S.val \ T'.val := mem_sdiff.mpr ⟨hS.left, haT'⟩
      have hbD : b ∉ S.val \ T'.val := fun h ↦ hS.right (mem_sdiff.mp h).left
      have hdiff : S'.val \ T'.val = swapElem (S.val \ T'.val) a b :=
        sdiff_swapElem_notMem hab hbT'
      have hinv : invCount (S'.val \ T'.val) T'.val = invCount (S.val \ T'.val) T'.val := by
        rw [hdiff]; have h1 := invCount_swapElem_adj_left i (T := T'.val) haD hbD
        dsimp only [a, b] at haT' h1 ⊢; simp only [haT', ↓reduceIte] at h1; omega
      simp only [QExtMod.ckmE_smul_basisVec, hinv]
      rw [dite_eq_left ⟨by dsimp [a] at haD; exact haD, by dsimp [b] at hbD; exact hbD⟩]
      congr 1
      exact congrArg (BialgebraModule.tmul K (UqSl K q n) _)
        (congrArg QExtMod.basisVec (Subtype.ext hdiff))
  · rw [dite_eq_right (by simpa [a, b] using hS), map_zero, ← smul_zero ((-1 : K) ^ (k * l))]
    congr 1
    by_cases haS : a ∈ S.val
    · have hbS : b ∈ S.val := by by_contra h; exact hS ⟨haS, h⟩
      rw [show ∑ T ∈ (powersetCard k S.val).attach, _ =
          ∑ T ∈ (powersetCard k S.val).attach.filter (fun T ↦ a ∈ T.val ∧ b ∉ T.val), _ from
          (sum_subset (filter_subset _ _) fun T _ hn ↦ by
            have hc : ¬ (a ∈ T.val ∧ b ∉ T.val) :=
              fun h ↦ hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
            rw [QExtMod.ckmE_smul_basisVec, dite_eq_right (by simpa [a, b] using hc),
              BialgebraModule.zero_tmul, smul_zero]).symm]
      rw [show ∑ T ∈ (powersetCard k S.val).attach, _ =
          ∑ T ∈ (powersetCard k S.val).attach.filter (fun T ↦ b ∈ T.val ∧ a ∉ T.val), _ from
          (sum_subset (filter_subset _ _) fun T _ hn ↦ by
            have hc : ¬ (a ∈ S.val \ T.val ∧ b ∉ S.val \ T.val) := by
              rintro ⟨haD, hbD⟩; rw [mem_sdiff] at haD hbD
              have hbT : b ∈ T.val := by by_contra h; exact hbD ⟨hbS, h⟩
              exact hn (mem_filter.mpr ⟨mem_attach _ T, hbT, haD.right⟩)
            rw [QExtMod.ckmE_smul_basisVec, dite_eq_right (by simpa [a, b] using hc),
              BialgebraModule.tmul_zero, smul_zero]).symm]
      symm; refine sum_powersetCard_cancel hab haS hbS _ _ fun T haT hbT _ ↦ ?_
      set T' := swapElem T.val a b
      have haT' : a ∉ T' := by
        rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩
      have hbT' : b ∈ T' := swapElem_mem_iff.mpr (Or.inl rfl)
      have haD : a ∉ S.val \ T.val := fun h ↦ (mem_sdiff.mp h).right haT
      have hbD : b ∈ S.val \ T.val := mem_sdiff.mpr ⟨hbS, hbT⟩
      have haD' : a ∈ S.val \ T' := mem_sdiff.mpr ⟨haS, haT'⟩
      have hbD' : b ∉ S.val \ T' := fun h ↦ (mem_sdiff.mp h).right hbT'
      have hkw : qExtKWeight q i (S.val \ T.val) = q := by simp [qExtKWeight, a, b, haD, hbD]
      have hD_eq : swapElem (S.val \ T') a b = S.val \ T.val :=
        swapElem_sdiff_swapElem hab hbS haT hbT
      have hinv : (invCount (S.val \ T.val) T.val : ℤ) =
          (invCount (S.val \ T') T' : ℤ) + 1 := by
        have h1 := invCount_swapElem_adj_left i (T := T') haD' hbD'
        have h2 := invCount_swapElem_adj_right i (S := S.val \ T.val) haT hbT
        dsimp only [T', a, b] at hD_eq haT' hbD h1 h2 ⊢
        rw [hD_eq] at h1; simp only [haT', hbD, ↓reduceIte] at h1 h2; omega
      simp only [QExtMod.ckmE_smul_basisVec, QExtMod.ckmK_smul_basisVec, hkw,
        BialgebraModule.tmul_smul, smul_smul]
      rw [dite_eq_left (by simpa [a, b] using ⟨haT, hbT⟩),
        dite_eq_left ⟨by dsimp [T', a, b] at haD'; exact haD',
          by dsimp [T', a, b] at hbD'; exact hbD'⟩]
      have hD_sub : (⟨swapElem (S.val \ swapElem T.val ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩)
            ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩, by
          have hcard := card_swapElem haD' hbD'
          have h := mem_powersetCard.mp T.property
          have hT' : T' ⊆ S.val := fun x hx ↦ by
            rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT⟩
            · exact hbS
            · exact h.left hxT
          dsimp only [T', a, b] at hcard hT'
          rw [hcard, card_sdiff_of_subset hT', S.property, card_swapElem haT hbT, h.right,
            Nat.add_sub_cancel_left]⟩ : SubsetCard n l) =
        ⟨S.val \ T.val, by
          have h := mem_powersetCard.mp T.property
          rw [card_sdiff_of_subset h.left, S.property, h.right, Nat.add_sub_cancel_left]⟩ :=
        Subtype.ext hD_eq
      rw [hD_sub, ← add_smul, hinv, neg_add, zpow_add₀ hnq, zpow_neg_one]
      have hz : (-q) ^ (-(invCount (S.val \ T') T' : ℤ)) * (-q)⁻¹ * q +
          (-q) ^ (-(invCount (S.val \ T') T' : ℤ)) = 0 := by field_simp [hq0]; ring
      rw [hz, zero_smul]
    · rw [sum_eq_zero fun T _ ↦ by
          have haT : a ∉ T.val := fun h ↦ haS ((mem_powersetCard.mp T.property).left h)
          simp [QExtMod.ckmE_smul_basisVec, a, haT],
        sum_eq_zero fun T _ ↦ by
          have haD : a ∉ S.val \ T.val := fun h ↦ haS (mem_sdiff.mp h).left
          simp [QExtMod.ckmE_smul_basisVec, a, haD], add_zero]

private theorem qExtComulKLinear_smul_ckmF (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (i : Fin (n - 1)) (S : SubsetCard n (k + l)) :
    qExtComulKLinear hq n k l (ckmF q i • QExtMod.basisVec S) =
      ckmF q i • qExtComulKLinear hq n k l (QExtMod.basisVec S) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  set a : Fin n := ⟨i.val, by omega⟩; set b : Fin n := ⟨i.val + 1, by omega⟩
  have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  rw [QExtMod.ckmF_smul_basisVec, qExtComulKLinear_basis, smul_comm, smul_sum]
  have hterm : ∀ T ∈ (powersetCard k S.val).attach,
      ckmF q i • (((-q) ^ (-(invCount (S.val \ T.val) T.val : ℤ))) •
        BialgebraModule.tmul K (UqSl K q n)
          (QExtMod.basisVec (hq := hq) ⟨T.val, (mem_powersetCard.mp T.property).right⟩)
          (QExtMod.basisVec (hq := hq) ⟨S.val \ T.val, by
            have h := mem_powersetCard.mp T.property
            rw [card_sdiff_of_subset h.left, S.property, h.right, Nat.add_sub_cancel_left]⟩)) =
      ((-q) ^ (-(invCount (S.val \ T.val) T.val : ℤ))) •
        (BialgebraModule.tmul K (UqSl K q n)
          (ckmF q i • QExtMod.basisVec ⟨T.val, (mem_powersetCard.mp T.property).right⟩)
          (QExtMod.basisVec ⟨S.val \ T.val, by
            have h := mem_powersetCard.mp T.property
            rw [card_sdiff_of_subset h.left, S.property, h.right, Nat.add_sub_cancel_left]⟩) +
        BialgebraModule.tmul K (UqSl K q n)
          (ckmKInv q i • QExtMod.basisVec ⟨T.val, (mem_powersetCard.mp T.property).right⟩)
          (ckmF q i • QExtMod.basisVec ⟨S.val \ T.val, by
            have h := mem_powersetCard.mp T.property
            rw [card_sdiff_of_subset h.left, S.property, h.right, Nat.add_sub_cancel_left]⟩)) :=
    fun T _ ↦ by rw [smul_comm, smul_tmul_of_comul_add (comul_ckmF q i), one_smul]
  rw [sum_congr rfl hterm]
  simp_rw [smul_add, sum_add_distrib]
  by_cases hS : a ∈ S.val ∧ b ∉ S.val
  · rw [dite_eq_left (by simpa [a, b] using hS), qExtComulKLinear_basis]
    congr 1
    set S' : SubsetCard n (k + l) :=
      ⟨swapElem S.val a b, (card_swapElem hS.left hS.right).trans S.property⟩
    rw [← sum_filter_add_sum_filter_not (powersetCard k S'.val).attach (fun T' ↦ b ∈ T'.val)]
    congr 1
    · rw [show ∑ T ∈ (powersetCard k S.val).attach, _ =
          ∑ T ∈ (powersetCard k S.val).attach.filter (fun T ↦ a ∈ T.val), _ from
          (sum_subset (filter_subset _ _) fun T _ hn ↦ by
            have haT : a ∉ T.val := fun h ↦ hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
            simp [QExtMod.ckmF_smul_basisVec, a, haT]).symm]
      refine sum_powersetCard_swap_mem hab hS.left hS.right _ _ fun T' hbT' hmem ↦ ?_
      have haT' : a ∉ T'.val := fun ha ↦ by
        rcases swapElem_mem_iff.mp ((mem_powersetCard.mp T'.property).left ha) with
          heq | ⟨hne, _⟩
        · exact hab heq
        · exact hne rfl
      set T := swapElem T'.val b a
      have haT : a ∈ T := swapElem_mem_iff.mpr (Or.inl rfl)
      have hbT : b ∉ T := by
        rw [swapElem_mem_iff]; push Not; exact ⟨hab.symm, fun h ↦ absurd rfl h⟩
      have hT_back : swapElem T a b = T'.val := swapElem_swapElem hbT' haT'
      have hdiff : S'.val \ T'.val = S.val \ T := sdiff_swapElem_self hab hS.left hS.right hbT'
      have hna : a ∉ S.val \ T := fun h ↦ (mem_sdiff.mp h).right haT
      have hinv : invCount (S'.val \ T'.val) T'.val = invCount (S.val \ T) T := by
        rw [hdiff, ← hT_back]
        have h1 := invCount_swapElem_adj_F_right i (S := S.val \ T) haT hbT
        dsimp only [a, b] at hna h1 ⊢; simp only [hna, ↓reduceIte] at h1; omega
      simp only [QExtMod.ckmF_smul_basisVec, hinv]
      rw [dite_eq_left (by simpa [a, b] using ⟨haT, hbT⟩)]
      congr 1
      rw [show (⟨T'.val, (mem_powersetCard.mp T'.property).right⟩ : SubsetCard n k) =
            ⟨swapElem T ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩,
              (card_swapElem haT hbT).trans
                (by rw [card_swapElem hbT' haT']
                    exact (mem_powersetCard.mp T'.property).right)⟩
          from Subtype.ext hT_back.symm]
      rw [show (⟨S'.val \ T'.val, by
            have h := mem_powersetCard.mp T'.property
            rw [card_sdiff_of_subset h.left, S'.property, h.right, Nat.add_sub_cancel_left]⟩ :
              SubsetCard n l) =
          ⟨S.val \ T, by
            have h := mem_powersetCard.mp hmem
            rw [card_sdiff_of_subset h.left, S.property, h.right, Nat.add_sub_cancel_left]⟩
          from Subtype.ext hdiff]
    · rw [show ∑ T ∈ (powersetCard k S.val).attach, _ =
          ∑ T ∈ (powersetCard k S.val).attach.filter (fun T ↦ a ∉ T.val), _ from
          (sum_subset (filter_subset _ _) fun T _ hn ↦ by
            have haT : a ∈ T.val := by
              by_contra h; exact hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
            have hna : a ∉ S.val \ T.val := fun h ↦ (mem_sdiff.mp h).right haT
            simp [QExtMod.ckmF_smul_basisVec, a, hna]).symm]
      refine sum_powersetCard_swap_notMem hab hS.right _ _ fun T' hbT' _ ↦ ?_
      have haT' : a ∉ T'.val := fun ha ↦ by
        rcases swapElem_mem_iff.mp ((mem_powersetCard.mp T'.property).left ha) with
          heq | ⟨hne, _⟩
        · exact hab heq
        · exact hne rfl
      have haD : a ∈ S.val \ T'.val := mem_sdiff.mpr ⟨hS.left, haT'⟩
      have hbD : b ∉ S.val \ T'.val := fun h ↦ hS.right (mem_sdiff.mp h).left
      have hdiff : S'.val \ T'.val = swapElem (S.val \ T'.val) a b :=
        sdiff_swapElem_notMem hab hbT'
      have hkw : qExtKWeight q⁻¹ i T'.val = 1 := by simp [qExtKWeight, a, b, haT', hbT']
      have hinv : invCount (S'.val \ T'.val) T'.val = invCount (S.val \ T'.val) T'.val := by
        rw [hdiff]; have h1 := invCount_swapElem_adj_F_left i (T := T'.val) haD hbD
        dsimp only [a, b] at hbT' h1 ⊢; simp only [hbT', ↓reduceIte] at h1; omega
      simp only [QExtMod.ckmF_smul_basisVec, QExtMod.ckmKInv_smul_basisVec, hkw, one_smul, hinv]
      rw [dite_eq_left ⟨by dsimp [a] at haD; exact haD, by dsimp [b] at hbD; exact hbD⟩]
      congr 1
      exact congrArg (BialgebraModule.tmul K (UqSl K q n) _)
        (congrArg QExtMod.basisVec (Subtype.ext hdiff))
  · rw [dite_eq_right (by simpa [a, b] using hS), map_zero, ← smul_zero ((-1 : K) ^ (k * l))]
    congr 1
    by_cases haS : a ∈ S.val
    · have hbS : b ∈ S.val := by by_contra h; exact hS ⟨haS, h⟩
      rw [show ∑ T ∈ (powersetCard k S.val).attach, _ =
          ∑ T ∈ (powersetCard k S.val).attach.filter (fun T ↦ a ∈ T.val ∧ b ∉ T.val), _ from
          (sum_subset (filter_subset _ _) fun T _ hn ↦ by
            have hc : ¬ (a ∈ T.val ∧ b ∉ T.val) :=
              fun h ↦ hn (mem_filter.mpr ⟨mem_attach _ T, h⟩)
            rw [QExtMod.ckmF_smul_basisVec, dite_eq_right (by simpa [a, b] using hc),
              BialgebraModule.zero_tmul, smul_zero]).symm]
      rw [show ∑ T ∈ (powersetCard k S.val).attach, _ =
          ∑ T ∈ (powersetCard k S.val).attach.filter (fun T ↦ b ∈ T.val ∧ a ∉ T.val), _ from
          (sum_subset (filter_subset _ _) fun T _ hn ↦ by
            have hc : ¬ (a ∈ S.val \ T.val ∧ b ∉ S.val \ T.val) := by
              rintro ⟨haD, hbD⟩; rw [mem_sdiff] at haD hbD
              have hbT : b ∈ T.val := by by_contra h; exact hbD ⟨hbS, h⟩
              exact hn (mem_filter.mpr ⟨mem_attach _ T, hbT, haD.right⟩)
            rw [QExtMod.ckmF_smul_basisVec, dite_eq_right (by simpa [a, b] using hc),
              BialgebraModule.tmul_zero, smul_zero]).symm]
      symm; refine sum_powersetCard_cancel hab haS hbS _ _ fun T haT hbT _ ↦ ?_
      set T' := swapElem T.val a b
      have haT' : a ∉ T' := by
        rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩
      have hbT' : b ∈ T' := swapElem_mem_iff.mpr (Or.inl rfl)
      have haD' : a ∈ S.val \ T' := mem_sdiff.mpr ⟨haS, haT'⟩
      have hbD' : b ∉ S.val \ T' := fun h ↦ (mem_sdiff.mp h).right hbT'
      have hkw : qExtKWeight q⁻¹ i T' = q := by simp [qExtKWeight, a, b, haT', hbT', inv_inv]
      dsimp only [T'] at hkw
      have hD_eq : swapElem (S.val \ T') a b = S.val \ T.val :=
        swapElem_sdiff_swapElem hab hbS haT hbT
      have hinv : (invCount (S.val \ T') T' : ℤ) =
          (invCount (S.val \ T.val) T.val : ℤ) + 1 := by
        have h1 := invCount_swapElem_adj_F_left i (T := T') haD' hbD'
        have h2 := invCount_swapElem_adj_F_right i (S := S.val \ T.val) haT hbT
        have haD : a ∉ S.val \ T.val := fun h ↦ (mem_sdiff.mp h).right haT
        dsimp only [T', a, b] at hD_eq hbT' haD h1 h2 ⊢
        rw [hD_eq] at h1; simp only [hbT', haD, ↓reduceIte] at h1 h2; omega
      simp only [QExtMod.ckmF_smul_basisVec, QExtMod.ckmKInv_smul_basisVec, hkw,
        ← BialgebraModule.smul_tmul', smul_smul]
      rw [dite_eq_left (by simpa [a, b] using ⟨haT, hbT⟩),
        dite_eq_left ⟨by dsimp [T', a, b] at haD'; exact haD',
          by dsimp [T', a, b] at hbD'; exact hbD'⟩]
      have hD_sub : (⟨swapElem (S.val \ swapElem T.val ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩)
            ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩, by
          have hcard := card_swapElem haD' hbD'
          have h := mem_powersetCard.mp T.property
          have hT' : T' ⊆ S.val := fun x hx ↦ by
            rcases swapElem_mem_iff.mp hx with rfl | ⟨_, hxT⟩
            · exact hbS
            · exact h.left hxT
          dsimp only [T', a, b] at hcard hT'
          rw [hcard, card_sdiff_of_subset hT', S.property, card_swapElem haT hbT, h.right,
            Nat.add_sub_cancel_left]⟩ : SubsetCard n l) =
        ⟨S.val \ T.val, by
          have h := mem_powersetCard.mp T.property
          rw [card_sdiff_of_subset h.left, S.property, h.right, Nat.add_sub_cancel_left]⟩ :=
        Subtype.ext hD_eq
      rw [hD_sub, ← add_smul, hinv, neg_add, zpow_add₀ hnq, zpow_neg_one]
      have hz : (-q) ^ (-(invCount (S.val \ T.val) T.val : ℤ)) +
          (-q) ^ (-(invCount (S.val \ T.val) T.val : ℤ)) * (-q)⁻¹ * q = 0 := by
        field_simp [hq0]; ring
      rw [hz, zero_smul]
    · rw [sum_eq_zero fun T _ ↦ by
          have haT : a ∉ T.val := fun h ↦ haS ((mem_powersetCard.mp T.property).left h)
          simp [QExtMod.ckmF_smul_basisVec, a, haT],
        sum_eq_zero fun T _ ↦ by
          have haD : a ∉ S.val \ T.val := fun h ↦ haS (mem_sdiff.mp h).left
          simp [QExtMod.ckmF_smul_basisVec, a, haD], add_zero]

private theorem qExtComulKLinear_smul_ckmK (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (i : Fin (n - 1)) (S : SubsetCard n (k + l)) :
    qExtComulKLinear hq n k l (ckmK q i • QExtMod.basisVec S) =
      ckmK q i • qExtComulKLinear hq n k l (QExtMod.basisVec S) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [QExtMod.ckmK_smul_basisVec, map_smul, qExtComulKLinear_basis,
    smul_comm (qExtKWeight q i S.val), smul_comm (ckmK q i)]
  congr 1; rw [smul_sum, smul_sum]; refine sum_congr rfl fun T _ ↦ ?_
  rw [smul_comm (ckmK q i), smul_tmul_of_comul_single (comul_ckmK q i),
    QExtMod.ckmK_smul_basisVec, QExtMod.ckmK_smul_basisVec,
    ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hkw := qExtKWeight_union hq0 i
    (disjoint_sdiff_self_right : Disjoint T.val (S.val \ T.val))
  rw [union_sdiff_of_subset (mem_powersetCard.mp T.property).left] at hkw
  dsimp only; rw [← hkw]; ring

private theorem qExtComulKLinear_smul_ckmKInv (hq : q - q⁻¹ ≠ 0) {n k l : ℕ}
    (i : Fin (n - 1)) (S : SubsetCard n (k + l)) :
    qExtComulKLinear hq n k l (ckmKInv q i • QExtMod.basisVec S) =
      ckmKInv q i • qExtComulKLinear hq n k l (QExtMod.basisVec S) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [QExtMod.ckmKInv_smul_basisVec, map_smul, qExtComulKLinear_basis,
    smul_comm (qExtKWeight q⁻¹ i S.val), smul_comm (ckmKInv q i)]
  congr 1; rw [smul_sum, smul_sum]; refine sum_congr rfl fun T _ ↦ ?_
  rw [smul_comm (ckmKInv q i), smul_tmul_of_comul_single (comul_ckmKInv q i),
    QExtMod.ckmKInv_smul_basisVec, QExtMod.ckmKInv_smul_basisVec,
    ← BialgebraModule.smul_tmul', BialgebraModule.tmul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  have hkw := qExtKWeight_union (inv_ne_zero hq0) i
    (disjoint_sdiff_self_right : Disjoint T.val (S.val \ T.val))
  rw [union_sdiff_of_subset (mem_powersetCard.mp T.property).left] at hkw
  dsimp only; rw [← hkw]; ring

/-- **Lemma 3.1.1 (`lem:slnmaps`)**, part 1: the comultiplication map
$M'_{k,l} : \bigwedge_q^{k+l} \mathbb{C}_q^n \to \bigwedge_q^k \mathbb{C}_q^n \otimes
\bigwedge_q^l \mathbb{C}_q^n$ is a morphism of $U_q(\mathfrak{sl}_n)$-modules. -/
def qExtComul (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) :
    fundObj hq n (k + l) ⟶ fundObj hq n k ⊗ fundObj hq n l :=
  let φ := qExtComulKLinear hq n k l
  let hsmul : ∀ (a : UqSl K q n) v, φ (a • v) = a • φ v :=
    uqSl_linear_of_generators φ
      (fun i ↦ uqSl_eq_on_qExtMod φ (ckmE q i) (qExtComulKLinear_smul_ckmE hq i))
      (fun i ↦ uqSl_eq_on_qExtMod φ (ckmF q i) (qExtComulKLinear_smul_ckmF hq i))
      (fun i ↦ uqSl_eq_on_qExtMod φ (ckmK q i) (qExtComulKLinear_smul_ckmK hq i))
      (fun i ↦ uqSl_eq_on_qExtMod φ (ckmKInv q i) (qExtComulKLinear_smul_ckmKInv hq i))
  let fH : QExtMod hq n (k + l) →ₗ[UqSl K q n]
      BialgebraModule.Tensor K (UqSl K q n) (QExtMod hq n k) (QExtMod hq n l) :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := hsmul }
  ObjectProperty.homMk (HopfModuleCat.ofHom
    ((fundObjTensorEquiv hq n k l).symm.toLinearMap ∘ₗ fH ∘ₗ
      (fundObjEquiv hq n (k + l)).toLinearMap))

theorem qExtComul_basis (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (S : SubsetCard n (k + l)) :
    fundObjTensorEquiv hq n k l
      ((qExtComul hq n k l).hom.hom ((fundObjEquiv hq n (k + l)).symm (QExtMod.basisVec S))) =
      ((-1 : K) ^ (k * l)) •
        ∑ T ∈ (powersetCard k S.val).attach,
          ((-q) ^ (-(invCount (S.val \ T.val) T.val : ℤ))) •
            BialgebraModule.tmul K (UqSl K q n)
              (QExtMod.basisVec ⟨T.val, (mem_powersetCard.mp T.property).right⟩)
              (QExtMod.basisVec ⟨S.val \ T.val, by
                have h := mem_powersetCard.mp T.property
                rw [card_sdiff_of_subset h.left, S.property, h.right]; omega⟩) := by
  unfold qExtComul
  simp only [ObjectProperty.homMk, HopfModuleCat.ofHom, ModuleCat.hom_ofHom,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.apply_symm_apply, qExtComulKLinear_basis]

/-! ### 4. Lemma 3.1.1 (`lem:slnmaps`), part 2: Duality isomorphism $D_k$ -/

private theorem subsetCard_disjoint_iff_compl {n k : ℕ} (_hkn : k ≤ n)
    (S : SubsetCard n k) (T : SubsetCard n (n - k)) :
    Disjoint S.val T.val ↔ T.val = univ \ S.val := by
  constructor
  · intro hd
    apply Finset.eq_of_subset_of_card_le
    · intro x hxT; exact mem_sdiff.mpr ⟨mem_univ x, fun hxS ↦ Finset.disjoint_left.mp hd hxS hxT⟩
    · rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, S.property, T.property]
  · intro h; rw [h]; exact disjoint_sdiff_self_right

/-- **Lemma 3.1.1 (`lem:slnmaps`)**, part 2: the duality map
$D_k : \bigwedge_q^k \mathbb{C}_q^n \to (\bigwedge_q^{n-k} \mathbb{C}_q^n)^*$ given by
$D_k(x_S)(x_T) = (-q)^{\ell(S, T)}$ if $S \cap T = \emptyset$ and $0$ otherwise is a morphism
of $U_q(\mathfrak{sl}_n)$-modules. -/
def qExtDual (hq : q - q⁻¹ ≠ 0) (n k : ℕ) (hkn : k ≤ n) :
    fundObj hq n k ⟶ FiniteHopfModuleCat.dual (fundObj hq n (n - k)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  let pairing : QExtMod hq n k →ₗ[K] Module.Dual K (QExtMod hq n (n - k)) :=
    (Finsupp.lsum K fun S : SubsetCard n k ↦
      LinearMap.smulRight (LinearMap.id (R := K)) <|
        (Finsupp.lsum K fun T : SubsetCard n (n - k) ↦
          if Disjoint S.val T.val then
            ((-q) ^ invCount S.val T.val) • LinearMap.id (R := K)
          else 0) ∘ₗ
          QExtMod.toFinsuppEquiv.toLinearMap) ∘ₗ QExtMod.toFinsuppEquiv.toLinearMap
  let φ : QExtMod hq n k →ₗ[K] BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)) :=
    (BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n (n - k))).symm.toLinearMap ∘ₗ pairing
  have hφ_apply : ∀ (S : SubsetCard n k) (T : SubsetCard n (n - k)),
      BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n (n - k)) (φ (QExtMod.basisVec S))
          (QExtMod.basisVec T) =
        if Disjoint S.val T.val then (-q) ^ invCount S.val T.val else 0 := by
    intro S T
    simp only [φ, pairing, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      QExtMod.toFinsuppEquiv_basisVec]
    have hS : qExtBasis K S = Finsupp.single S (1 : K) := QExtMod.basisVec_eq_single (hq := hq) S
    have hT : qExtBasis K T = Finsupp.single T (1 : K) := QExtMod.basisVec_eq_single (hq := hq) T
    rw [hS, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
      LinearMap.comp_apply, LinearEquiv.coe_coe, QExtMod.toFinsuppEquiv_basisVec,
      hT, Finsupp.lsum_single]
    split_ifs <;> simp
  have hsmul : ∀ (a : UqSl K q n) v, φ (a • v) = a • φ v := by
    apply uqSl_linear_of_generators φ
    · intro i; refine uqSl_eq_on_qExtMod φ (ckmE q i) fun S ↦ qExtMod_dual_ext fun T ↦ ?_
      rw [QExtMod.ckmE_smul_basisVec, BialgebraModule.dualEquiv_smul_apply, antipode_ckmE,
        neg_smul, map_neg, mul_smul, QExtMod.ckmKInv_smul_basisVec, smul_comm (ckmE q i),
        QExtMod.ckmE_smul_basisVec, map_smul]
      set a : Fin n := ⟨i.val + 1, by omega⟩; set b : Fin n := ⟨i.val, by omega⟩
      have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      by_cases hS : a ∈ S.val ∧ b ∉ S.val <;> by_cases hT : a ∈ T.val ∧ b ∉ T.val
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_left hS, dite_eq_left hT, hφ_apply, hφ_apply]
        have hkw : qExtKWeight q⁻¹ i T.val = q := by simp [qExtKWeight, hT.left, hT.right, inv_inv]
        rw [hkw]
        have hiff := swapElem_disjoint_iff (a := a) hS.right hT.right
        by_cases hd : Disjoint (swapElem S.val a b) T.val
        · have hd' : Disjoint S.val (swapElem T.val a b) := hiff.mp hd
          simp only [hd, hd', ↓reduceIte, a, b]
          have hinv : invCount (swapElem S.val a b) T.val =
              invCount S.val (swapElem T.val a b) + 1 := by
            have h1 := invCount_swapElem_adj_left i (T := T.val) hS.left hS.right
            have h2 := invCount_swapElem_adj_right i (S := S.val) hT.left hT.right
            dsimp only [a, b] at h1 h2 ⊢; simp only [hS.right, hT.left, ↓reduceIte] at h1 h2; omega
          dsimp only [a, b] at hinv; rw [hinv, pow_succ']; ring
        · simp [hd, mt hiff.mpr hd, a, b]
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_left hS, dite_eq_right hT, hφ_apply, map_zero, smul_zero, neg_zero]
        have hnd : ¬ Disjoint (swapElem S.val a b) T.val := fun hd ↦ by
          have hc := (subsetCard_disjoint_iff_compl hkn
            ⟨swapElem S.val a b, (card_swapElem hS.left hS.right).trans S.property⟩ T).mp hd
          refine hT ⟨?_, ?_⟩
          · rw [hc, mem_sdiff]; refine ⟨mem_univ _, ?_⟩
            rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩
          · rw [hc, mem_sdiff]; intro h; exact h.right (swapElem_mem_iff.mpr (Or.inl rfl))
        simp [hnd, a, b]
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_right hS, dite_eq_left hT, map_zero, map_zero,
          LinearMap.zero_apply, hφ_apply]
        have hnd : ¬ Disjoint S.val (swapElem T.val a b) := fun hd ↦ by
          have hc := (subsetCard_disjoint_iff_compl hkn S
            ⟨swapElem T.val a b, (card_swapElem hT.left hT.right).trans T.property⟩).mp hd
          dsimp only at hc
          refine hS ⟨by by_contra hna
                        have ha' : a ∈ swapElem T.val a b := by
                          rw [hc, mem_sdiff]; exact ⟨mem_univ _, hna⟩
                        rcases swapElem_mem_iff.mp ha' with heq | ⟨hne, _⟩
                        · exact hab heq
                        · exact hne rfl,
                     fun hbS ↦ by
                       have hb' : b ∈ swapElem T.val a b := swapElem_mem_iff.mpr (Or.inl rfl)
                       rw [hc, mem_sdiff] at hb'; exact hb'.right hbS⟩
        simp [hnd, a, b]
      · dsimp only [a, b] at hS hT ⊢; simp [hS, hT]
    · intro i; refine uqSl_eq_on_qExtMod φ (ckmF q i) fun S ↦ qExtMod_dual_ext fun T ↦ ?_
      rw [QExtMod.ckmF_smul_basisVec, BialgebraModule.dualEquiv_smul_apply, antipode_ckmF,
        neg_smul, map_neg, mul_smul, QExtMod.ckmF_smul_basisVec]
      set a : Fin n := ⟨i.val, by omega⟩; set b : Fin n := ⟨i.val + 1, by omega⟩
      have hab : a ≠ b := fun h ↦ by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      by_cases hS : a ∈ S.val ∧ b ∉ S.val <;> by_cases hT : a ∈ T.val ∧ b ∉ T.val
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_left hS, dite_eq_left hT, QExtMod.ckmK_smul_basisVec,
          map_smul, hφ_apply, hφ_apply]
        have hkw : qExtKWeight q i (swapElem T.val a b) = q⁻¹ := by
          have hbT' : b ∈ swapElem T.val a b := swapElem_mem_iff.mpr (Or.inl rfl)
          have haT' : a ∉ swapElem T.val a b := by
            rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩
          simp [qExtKWeight, a, b, haT', hbT']
        rw [hkw]
        have hiff := swapElem_disjoint_iff (a := a) hS.right hT.right
        by_cases hd : Disjoint (swapElem S.val a b) T.val
        · have hd' : Disjoint S.val (swapElem T.val a b) := hiff.mp hd
          simp only [hd, hd', ↓reduceIte, a, b]
          have hinv : invCount S.val (swapElem T.val a b) =
              invCount (swapElem S.val a b) T.val + 1 := by
            have h1 := invCount_swapElem_adj_F_left i (T := T.val) hS.left hS.right
            have h2 := invCount_swapElem_adj_F_right i (S := S.val) hT.left hT.right
            dsimp only [a, b] at h1 h2 ⊢; simp only [hS.left, hT.right, ↓reduceIte] at h1 h2; omega
          dsimp only [a, b] at hinv; rw [hinv, pow_succ']; simp only [smul_eq_mul]; field_simp [hq0]
        · simp [hd, mt hiff.mpr hd, a, b]
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_left hS, dite_eq_right hT, smul_zero, map_zero, neg_zero, hφ_apply]
        have hnd : ¬ Disjoint (swapElem S.val a b) T.val := fun hd ↦ by
          have hc := (subsetCard_disjoint_iff_compl hkn
            ⟨swapElem S.val a b, (card_swapElem hS.left hS.right).trans S.property⟩ T).mp hd
          refine hT ⟨?_, ?_⟩
          · rw [hc, mem_sdiff]; refine ⟨mem_univ _, ?_⟩
            rw [swapElem_mem_iff]; push Not; exact ⟨hab, fun h ↦ absurd rfl h⟩
          · rw [hc, mem_sdiff]; intro h; exact h.right (swapElem_mem_iff.mpr (Or.inl rfl))
        simp [hnd, a, b]
      · dsimp only [a, b] at hS hT ⊢
        rw [dite_eq_right hS, dite_eq_left hT, map_zero, map_zero, LinearMap.zero_apply,
          QExtMod.ckmK_smul_basisVec, map_smul, hφ_apply]
        have hnd : ¬ Disjoint S.val (swapElem T.val a b) := fun hd ↦ by
          have hc := (subsetCard_disjoint_iff_compl hkn S
            ⟨swapElem T.val a b, (card_swapElem hT.left hT.right).trans T.property⟩).mp hd
          dsimp only at hc
          refine hS ⟨by by_contra hna
                        have ha' : a ∈ swapElem T.val a b := by
                          rw [hc, mem_sdiff]; exact ⟨mem_univ _, hna⟩
                        rcases swapElem_mem_iff.mp ha' with heq | ⟨hne, _⟩
                        · exact hab heq
                        · exact hne rfl,
                     fun hbS ↦ by
                       have hb' : b ∈ swapElem T.val a b := swapElem_mem_iff.mpr (Or.inl rfl)
                       rw [hc, mem_sdiff] at hb'; exact hb'.right hbS⟩
        simp [hnd, a, b]
      · dsimp only [a, b] at hS hT ⊢; simp [hS, hT]
    · intro i; refine uqSl_eq_on_qExtMod φ (ckmK q i) fun S ↦ qExtMod_dual_ext fun T ↦ ?_
      rw [QExtMod.ckmK_smul_basisVec, map_smul, map_smul, LinearMap.smul_apply,
        BialgebraModule.dualEquiv_smul_apply, antipode_ckmK, QExtMod.ckmKInv_smul_basisVec,
        map_smul, hφ_apply, smul_eq_mul, smul_eq_mul]
      split_ifs with hd
      · congr 1
        rw [(subsetCard_disjoint_iff_compl hkn S T).mp hd]; unfold qExtKWeight
        set a : Fin n := ⟨i.val, by omega⟩; set b : Fin n := ⟨i.val + 1, by omega⟩
        by_cases ha : a ∈ S.val <;> by_cases hb : b ∈ S.val <;> simp [ha, hb, inv_inv]
      · simp
    · intro i; refine uqSl_eq_on_qExtMod φ (ckmKInv q i) fun S ↦ qExtMod_dual_ext fun T ↦ ?_
      rw [QExtMod.ckmKInv_smul_basisVec, map_smul, map_smul, LinearMap.smul_apply,
        BialgebraModule.dualEquiv_smul_apply, antipode_ckmKInv, QExtMod.ckmK_smul_basisVec,
        map_smul, hφ_apply, smul_eq_mul, smul_eq_mul]
      split_ifs with hd
      · congr 1
        rw [(subsetCard_disjoint_iff_compl hkn S T).mp hd]; unfold qExtKWeight
        set a : Fin n := ⟨i.val, by omega⟩; set b : Fin n := ⟨i.val + 1, by omega⟩
        by_cases ha : a ∈ S.val <;> by_cases hb : b ∈ S.val <;> simp [ha, hb, inv_inv]
      · simp
  let fH : QExtMod hq n k →ₗ[UqSl K q n]
      BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)) :=
    { toFun := φ, map_add' := φ.map_add, map_smul' := hsmul }
  exact ObjectProperty.homMk (HopfModuleCat.ofHom
    ((fundObjDualEquiv hq n (n - k)).symm.toLinearMap ∘ₗ fH ∘ₗ (fundObjEquiv hq n k).toLinearMap))

theorem qExtDual_basis (hq : q - q⁻¹ ≠ 0) {n k : ℕ} (hkn : k ≤ n)
    (S : SubsetCard n k) (T : SubsetCard n (n - k)) :
    BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n (n - k))
        (fundObjDualEquiv hq n (n - k)
          ((qExtDual hq n k hkn).hom.hom ((fundObjEquiv hq n k).symm (QExtMod.basisVec S))))
        (QExtMod.basisVec T) =
      if Disjoint S.val T.val then (-q) ^ invCount S.val T.val else 0 := by
  -- Unfold `qExtDual` through `ObjectProperty.homMk`, `HopfModuleCat.ofHom`, and `pairing`
  change BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n (n - k))
    (fundObjDualEquiv hq n (n - k) ((fundObjDualEquiv hq n (n - k)).symm
      (((BialgebraModule.dualEquiv K (UqSl K q n) (QExtMod hq n (n - k))).symm.toLinearMap ∘ₗ
        ((Finsupp.lsum K fun S : SubsetCard n k ↦
          LinearMap.smulRight (LinearMap.id (R := K)) <|
            (Finsupp.lsum K fun T : SubsetCard n (n - k) ↦
              if Disjoint S.val T.val then
                ((-q) ^ invCount S.val T.val) • LinearMap.id (R := K)
              else 0) ∘ₗ
              QExtMod.toFinsuppEquiv.toLinearMap) ∘ₗ QExtMod.toFinsuppEquiv.toLinearMap))
        (fundObjEquiv hq n k ((fundObjEquiv hq n k).symm (QExtMod.basisVec S))))))
      (QExtMod.basisVec T) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    QExtMod.toFinsuppEquiv_basisVec]
  have hS : qExtBasis K S = Finsupp.single S (1 : K) := QExtMod.basisVec_eq_single (hq := hq) S
  have hT : qExtBasis K T = Finsupp.single T (1 : K) := QExtMod.basisVec_eq_single (hq := hq) T
  rw [hS, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul,
    LinearMap.comp_apply, LinearEquiv.coe_coe, QExtMod.toFinsuppEquiv_basisVec,
    hT, Finsupp.lsum_single]
  split_ifs <;> simp

/-- Explicit inverse of $D_k$: sends $\alpha \in (\bigwedge_q^{n-k} \mathbb{C}_q^n)^*$ to
$\sum_{|S|=k} (-q)^{-\ell(S, S^c)} \alpha(x_{S^c}) x_S$, proving $D_k$ is an isomorphism. -/
def qExtDualIso (hq : q - q⁻¹ ≠ 0) (n k : ℕ) (hkn : k ≤ n) :
    fundObj hq n k ≅ FiniteHopfModuleCat.dual (fundObj hq n (n - k)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hnq : -q ≠ 0 := neg_ne_zero.mpr hq0
  let complCard : SubsetCard n k → SubsetCard n (n - k) := fun S ↦
    ⟨univ \ S.val, by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, S.property]⟩
  let invFun : BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)) →ₗ[K] QExtMod hq n k :=
    { toFun := fun α ↦ ∑ S : SubsetCard n k,
        ((-q) ^ (-(invCount S.val (complCard S).val : ℤ)) *
          BialgebraModule.dualEquiv K (UqSl K q n) _ α (QExtMod.basisVec (complCard S))) •
            QExtMod.basisVec S
      map_add' := fun α β ↦ by
        simp only [map_add, LinearMap.add_apply, mul_add, add_smul, sum_add_distrib]
      map_smul' := fun c α ↦ by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum,
          smul_smul]
        refine sum_congr rfl fun S _ ↦ by congr 1; ring }
  let dHom : QExtMod hq n k →ₗ[UqSl K q n]
      BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)) :=
    (fundObjDualEquiv hq n (n - k)).toLinearMap ∘ₗ (qExtDual hq n k hkn).hom.hom ∘ₗ
      (fundObjEquiv hq n k).symm.toLinearMap
  have hsc : ∀ (c : K) (v : QExtMod hq n k), dHom (c • v) = c • dHom v := fun c v ↦ by
    rw [← IsScalarTower.algebraMap_smul (UqSl K q n), map_smul, IsScalarTower.algebraMap_smul]
  have hleft : ∀ v : QExtMod hq n k, invFun (dHom v) = v :=
    qExtMod_induction (by simp) (fun _ _ hx hy ↦ by simp [hx, hy])
      (fun c x hx ↦ by rw [hsc, map_smul, hx]) fun S ↦ by
      dsimp only [invFun, LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_eq_single S]
      · have hdb : BialgebraModule.dualEquiv K (UqSl K q n) _ (dHom (QExtMod.basisVec S))
            (QExtMod.basisVec (complCard S)) =
            if Disjoint S.val (complCard S).val then
              (-q) ^ invCount S.val (complCard S).val
            else 0 :=
          qExtDual_basis hq hkn S (complCard S)
        rw [hdb]
        have hd : Disjoint S.val (complCard S).val := disjoint_sdiff_self_right
        simp only [hd, ↓reduceIte]
        rw [← zpow_natCast, ← zpow_add₀ hnq, neg_add_cancel, zpow_zero, one_smul]
      · intro T _ hTS
        have hdb : BialgebraModule.dualEquiv K (UqSl K q n) _ (dHom (QExtMod.basisVec S))
            (QExtMod.basisVec (complCard T)) =
            if Disjoint S.val (complCard T).val then
              (-q) ^ invCount S.val (complCard T).val
            else 0 :=
          qExtDual_basis hq hkn S (complCard T)
        rw [hdb]
        have hnd : ¬ Disjoint S.val (complCard T).val := fun hd ↦ by
          have hc := (subsetCard_disjoint_iff_compl hkn S (complCard T)).mp hd
          apply hTS; apply Subtype.ext; ext x
          have hx := Finset.ext_iff.mp hc x
          simp only [complCard, mem_sdiff, mem_univ, true_and] at hx; tauto
        simp [hnd]
      · intro h; exact absurd (mem_univ S) h
  have hright : ∀ α : BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)),
      dHom (invFun α) = α := fun α ↦ by
    apply qExtMod_dual_ext; intro T
    dsimp only [invFun, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sum, map_sum, LinearMap.sum_apply]
    let S₀ : SubsetCard n k := ⟨univ \ T.val, by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, T.property]; omega⟩
    have hcompS₀ : complCard S₀ = T := by
      apply Subtype.ext; ext x; simp [complCard, S₀]
    rw [sum_eq_single S₀]
    · rw [hsc, map_smul, LinearMap.smul_apply]
      have hdb : BialgebraModule.dualEquiv K (UqSl K q n) _ (dHom (QExtMod.basisVec S₀))
          (QExtMod.basisVec T) =
            if Disjoint S₀.val T.val then (-q) ^ invCount S₀.val T.val else 0 :=
        qExtDual_basis hq hkn S₀ T
      rw [hdb]
      have hd : Disjoint S₀.val T.val := disjoint_sdiff_self_left
      simp only [hd, ↓reduceIte, hcompS₀, smul_eq_mul]
      rw [mul_assoc, mul_comm _ ((-q) ^ invCount S₀.val T.val), ← mul_assoc,
        ← zpow_natCast, ← zpow_add₀ hnq, neg_add_cancel, zpow_zero, one_mul]
    · intro S _ hS
      rw [hsc, map_smul, LinearMap.smul_apply]
      have hdb : BialgebraModule.dualEquiv K (UqSl K q n) _ (dHom (QExtMod.basisVec S))
          (QExtMod.basisVec T) = if Disjoint S.val T.val then (-q) ^ invCount S.val T.val else 0 :=
        qExtDual_basis hq hkn S T
      rw [hdb]
      have hnd : ¬ Disjoint S.val T.val := fun hd ↦ by
        have hc := (subsetCard_disjoint_iff_compl hkn S T).mp hd
        apply hS; apply Subtype.ext; ext x
        have hx := Finset.ext_iff.mp hc x
        simp only [S₀, mem_sdiff, mem_univ, true_and] at hx ⊢; tauto
      simp [hnd]
    · intro h; exact absurd (mem_univ S₀) h
  have hinv_smul : ∀ (a : UqSl K q n) α, invFun (a • α) = a • invFun α := fun a α ↦ by
    have h1 := hleft (a • invFun α)
    rw [map_smul, hright] at h1
    exact h1
  let invH : BialgebraModule.Dual K (UqSl K q n) (QExtMod hq n (n - k)) →ₗ[UqSl K q n]
      QExtMod hq n k := { toFun := invFun, map_add' := invFun.map_add, map_smul' := hinv_smul }
  let invHom : FiniteHopfModuleCat.dual (fundObj hq n (n - k)) ⟶ fundObj hq n k :=
    ObjectProperty.homMk (HopfModuleCat.ofHom
      ((fundObjEquiv hq n k).symm.toLinearMap ∘ₗ invH ∘ₗ
        (fundObjDualEquiv hq n (n - k)).toLinearMap))
  exact { hom := qExtDual hq n k hkn
          inv := invHom
          hom_inv_id := FiniteHopfModuleCat.hom_ext <| LinearMap.ext fun v ↦ by
            apply (fundObjEquiv hq n k).injective
            -- Unfold `Category.comp` and `invHom` via `ObjectProperty.homMk`/`HopfModuleCat.ofHom`
            change fundObjEquiv hq n k ((fundObjEquiv hq n k).symm
              (invFun (fundObjDualEquiv hq n (n - k) ((qExtDual hq n k hkn).hom.hom v)))) =
                fundObjEquiv hq n k v
            rw [LinearEquiv.apply_symm_apply]
            have h := hleft (fundObjEquiv hq n k v)
            simpa [dHom] using h
          inv_hom_id := FiniteHopfModuleCat.hom_ext <| LinearMap.ext fun α ↦ by
            apply (fundObjDualEquiv hq n (n - k)).injective
            -- Unfold `Category.comp` and `invHom` via `ObjectProperty.homMk`/`HopfModuleCat.ofHom`
            change fundObjDualEquiv hq n (n - k) ((qExtDual hq n k hkn).hom.hom
              ((fundObjEquiv hq n k).symm (invFun (fundObjDualEquiv hq n (n - k) α)))) =
                fundObjDualEquiv hq n (n - k) α
            exact hright (fundObjDualEquiv hq n (n - k) α) }

@[simp]
theorem qExtDualIso_hom (hq : q - q⁻¹ ≠ 0) (n k : ℕ) (hkn : k ≤ n) :
    (qExtDualIso hq n k hkn).hom = qExtDual hq n k hkn := by
  rfl

end GeneratingMapsEquiv

end Papers.arxiv_1210_6437

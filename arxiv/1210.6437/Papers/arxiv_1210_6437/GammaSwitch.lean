/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.GammaLadder

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Square Switch FE Relation in `RepSLn`

Proves the square-switch commutation identity `repLadder_switch_FE` (the representation-side
core of Relation (2.10)) via Eq. (3.7) (`commutator_subset_sum`) and Lusztig induction.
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

theorem hom_hom_tensor_smul' {n : ℕ} {A B Y : FiniteHopfModuleCat K (UqSl K q n)}
    (f : A ⊗ B ⟶ Y) (c : K) (v : (A ⊗ B : FiniteHopfModuleCat K (UqSl K q n))) :
    f.hom.hom (c • v) = c • f.hom.hom v :=
  hom_hom_tensor_smul f c v

/-- Explicit basis action of `repLadderE` with `s = 1` (`1 ≤ k`). -/
theorem repLadderE_one_fundVec (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (hk : 1 ≤ k)
    (S : SubsetCard n k) (T : SubsetCard n l) :
    (repLadderE hq n k l 1).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T)) =
    (-1 : K) ^ (k - 1) • ∑ r ∈ (S.val \ T.val).attach,
      (-q) ^ (-(invCount {r.val} (S.val.erase r.val) : ℤ) + (invCount {r.val} T.val : ℤ)) •
        BialgebraModule.tmul K (UqSl K q n)
          (fundVec (hq := hq) ⟨S.val.erase r.val, by
            rw [card_erase_of_mem (mem_sdiff.mp r.property).left, S.property]⟩)
          (fundVec (hq := hq) ⟨insert r.val T.val, by
            rw [card_insert_of_notMem (mem_sdiff.mp r.property).right, T.property]⟩) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hnq : (-q : K) ≠ 0 := neg_ne_zero.mpr hq0
  rw [repLadderE_of_le hq hk]
  simp only [hom_hom_comp_apply]
  erw [FiniteHopfModuleCat.whiskerRight_tmul]
  have hcast1 : (eqToIso (congrArg (fundObj hq n) (Nat.sub_add_cancel hk).symm)).hom.hom.hom
      (fundVec (hq := hq) S) =
      fundVec (hq := hq) ⟨S.val, S.property.trans (Nat.sub_add_cancel hk).symm⟩ := by
    have hc : ∀ (a : ℕ) (ha : a = k - 1 + 1) (X : SubsetCard n a),
        (eqToIso (congrArg (fundObj hq n) ha)).hom.hom.hom (fundVec (hq := hq) X) =
          fundVec (hq := hq) ⟨X.val, X.property.trans ha⟩ := by intro a ha X; subst ha; rfl
    exact hc k (Nat.sub_add_cancel hk).symm S
  have hcast2 : ∀ (X : SubsetCard n (1 + l)),
      (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 l))).hom.hom.hom (fundVec (hq := hq) X) =
        fundVec (hq := hq) ⟨X.val, X.property.trans (Nat.add_comm 1 l)⟩ := by
    have hc : ∀ (a : ℕ) (ha : a = l + 1) (X : SubsetCard n a),
        (eqToIso (congrArg (fundObj hq n) ha)).hom.hom.hom (fundVec (hq := hq) X) =
          fundVec (hq := hq) ⟨X.val, X.property.trans ha⟩ := by intro a ha X; subst ha; rfl
    exact hc (1 + l) (Nat.add_comm 1 l)
  rw [hom_hom_comp_apply, hcast1, qExtComul_fundVec]
  dsimp only
  erw [← BialgebraModule.smul_tmul', BialgebraModule.sum_tmul, hom_hom_tensor_smul,
    hom_hom_tensor_smul, map_sum, map_sum]
  rw [mul_one]
  congr 1
  -- Biject `A ∈ powersetCard (k - 1) S.1` with `r ∈ S.1` via `r ↦ S.1.erase r`, then restrict
  have hbij :
      (∑ A ∈ (powersetCard (k - 1) S.val).attach,
        (fundObj hq n (k - 1) ◁
            (qExtMul hq n 1 l ≫
              (eqToIso (congrArg (fundObj hq n) (Nat.add_comm 1 l))).hom)).hom.hom
          ((α_ (fundObj hq n (k - 1)) (fundObj hq n 1) (fundObj hq n l)).hom.hom.hom
            (BialgebraModule.tmul K (UqSl K q n)
              ((-q) ^ (-(invCount (S.val \ A.val) A.val : ℤ)) •
                BialgebraModule.tmul K (UqSl K q n)
                  (fundVec (hq := hq) ⟨A.val, (mem_powersetCard.mp A.property).right⟩)
                  (fundVec (hq := hq) ⟨S.val \ A.val, by
                    have h := mem_powersetCard.mp A.property
                    rw [card_sdiff_of_subset h.left, S.property, h.right]; omega⟩))
              (fundVec T)))) =
      ∑ r ∈ S.val.attach,
        if hrT : r.val ∉ T.val then
          (-q) ^ (-(invCount {r.val} (S.val.erase r.val) : ℤ) + (invCount {r.val} T.val : ℤ)) •
            BialgebraModule.tmul K (UqSl K q n)
              (fundVec (hq := hq)
                ⟨S.val.erase r.val, by rw [card_erase_of_mem r.property, S.property]⟩)
              (fundVec (hq := hq)
                ⟨insert r.val T.val, by rw [card_insert_of_notMem hrT, T.property]⟩)
        else 0 := by
    symm
    refine Finset.sum_nbij
      (fun r : {x // x ∈ S.val} ↦ (⟨S.val.erase r.val,
        mem_powersetCard.mpr ⟨erase_subset _ _, by rw [card_erase_of_mem r.property, S.property]⟩⟩ :
        ↥(powersetCard (k - 1) S.val))) ?_ ?_ ?_ ?_
    · intro r _; exact mem_attach _ _
    · intro r₁ _ r₂ _ h
      have h1 : S.val.erase r₁.val = S.val.erase r₂.val := congrArg Subtype.val h
      by_contra hne
      have hmem : r₁.val ∈ S.val.erase r₂.val :=
        mem_erase.mpr ⟨fun he ↦ hne (Subtype.ext he), r₁.property⟩
      rw [← h1] at hmem
      exact (mem_erase.mp hmem).left rfl
    · intro A _
      have hA := mem_powersetCard.mp A.property
      have hcard1 : (S.val \ A.val).card = 1 := by
        rw [card_sdiff_of_subset hA.left, S.property, hA.right]; omega
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard1
      have hrS : r ∈ S.val := (mem_sdiff.mp (hr ▸ mem_singleton_self r)).left
      refine ⟨⟨r, hrS⟩, mem_attach _ _, Subtype.ext ?_⟩
      ext x
      simp only [mem_erase]
      constructor
      · rintro ⟨hne, hxS⟩
        by_contra hxA
        have hx : x ∈ S.val \ A.val := mem_sdiff.mpr ⟨hxS, hxA⟩
        rw [hr, mem_singleton] at hx
        exact hne hx
      · intro hxA
        refine ⟨?_, hA.left hxA⟩
        intro heq
        have : r ∉ A.val := (mem_sdiff.mp (hr ▸ mem_singleton_self r)).right
        exact this (heq ▸ hxA)
    · intro r _
      have hsdiff : S.val \ S.val.erase r.val = {r.val} := by
        ext x; simp only [mem_sdiff, mem_erase, mem_singleton]
        exact ⟨fun ⟨hxS, h⟩ ↦ by by_contra hne; exact h ⟨hne, hxS⟩,
          fun h ↦ ⟨h ▸ r.property, fun ⟨hne, _⟩ ↦ hne h⟩⟩
      erw [← BialgebraModule.smul_tmul', hom_hom_tensor_smul, hom_hom_tensor_smul,
        FiniteHopfModuleCat.associator_hom_tmul, FiniteHopfModuleCat.whiskerLeft_tmul]
      rw [hom_hom_comp_apply, qExtMul_fundVec]
      have hdisj_iff : Disjoint (S.val \ S.val.erase r.val) T.val ↔ r.val ∉ T.val := by
        rw [hsdiff, disjoint_singleton_left]
      by_cases hrT : r.val ∉ T.val
      · have hd : Disjoint (S.val \ S.val.erase r.val) T.val := hdisj_iff.mpr hrT
        simp only [hrT, hd, not_false_eq_true, ↓reduceDIte]
        rw [LinearMap.map_smul_of_tower, hcast2]
        erw [BialgebraModule.tmul_smul, smul_smul]
        have hun : S.val \ S.val.erase r.val ∪ T.val = insert r.val T.val := by
          rw [hsdiff, singleton_union]
        have hvec : (⟨S.val \ S.val.erase r.val ∪ T.val, by
            rw [card_union_of_disjoint hd, card_sdiff_of_subset (erase_subset _ _),
              card_erase_of_mem r.property, S.property, T.property]
            omega⟩ : SubsetCard n (l + 1)) =
            ⟨insert r.val T.val, by rw [card_insert_of_notMem hrT, T.property]⟩ := Subtype.ext hun
        rw [hvec, hsdiff, ← zpow_natCast (-q), ← zpow_add₀ hnq]
        rfl
      · have hnd : ¬ Disjoint (S.val \ S.val.erase r.val) T.val := fun h ↦ hrT (hdisj_iff.mp h)
        simp only [hrT, hnd, ↓reduceDIte, map_zero, BialgebraModule.tmul_zero, smul_zero]
  rw [hbij]
  -- Restrict `r ∈ S.1.attach` to `r ∈ (S.1 \ T.1).attach`
  rw [← sum_filter_of_ne (p := fun r : {x // x ∈ S.val} ↦ r.val ∉ T.val)
    (fun r _ hr ↦ by by_contra h; exact hr (dite_eq_right_iff.mpr fun hc ↦ absurd h hc))]
  symm
  refine Finset.sum_nbij
    (fun r : {x // x ∈ S.val \ T.val} ↦ ⟨r.val, (mem_sdiff.mp r.property).left⟩) ?_ ?_ ?_ ?_
  · intro r _; exact mem_filter.mpr ⟨mem_attach _ _, (mem_sdiff.mp r.property).right⟩
  · intro r₁ _ r₂ _ h
    exact Subtype.ext (congrArg (Subtype.val : {x // x ∈ S.val} → Fin n) h)
  · intro r hr
    have hrm := (mem_filter.mp hr).right
    exact ⟨⟨r.val, mem_sdiff.mpr ⟨r.property, hrm⟩⟩, mem_attach _ _, Subtype.ext rfl⟩
  · intro r _; simp only [(mem_sdiff.mp r.property).right, not_false_eq_true, ↓reduceDIte]

/-- Explicit basis action of `repLadderF` with `r = 1` (`1 ≤ l`). -/
theorem repLadderF_one_fundVec (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (hl : 1 ≤ l)
    (S : SubsetCard n k) (T : SubsetCard n l) :
    (repLadderF hq n k l 1).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T)) =
    (-1 : K) ^ (l - 1) • ∑ r ∈ (T.val \ S.val).attach,
      (-q) ^ (-(invCount (T.val.erase r.val) {r.val} : ℤ) + (invCount S.val {r.val} : ℤ)) •
        BialgebraModule.tmul K (UqSl K q n)
          (fundVec (hq := hq) ⟨insert r.val S.val, by
            rw [card_insert_of_notMem (mem_sdiff.mp r.property).right, S.property]⟩)
          (fundVec (hq := hq) ⟨T.val.erase r.val, by
            rw [card_erase_of_mem (mem_sdiff.mp r.property).left, T.property]⟩) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  have hnq : (-q : K) ≠ 0 := neg_ne_zero.mpr hq0
  rw [repLadderF_of_le hq hl]
  simp only [hom_hom_comp_apply]
  erw [FiniteHopfModuleCat.whiskerLeft_tmul]
  have hcast1 : (eqToIso (congrArg (fundObj hq n) (Nat.add_sub_of_le hl).symm)).hom.hom.hom
      (fundVec (hq := hq) T) =
      fundVec (hq := hq) ⟨T.val, T.property.trans (Nat.add_sub_of_le hl).symm⟩ := by
    have hc : ∀ (a : ℕ) (ha : a = 1 + (l - 1)) (X : SubsetCard n a),
        (eqToIso (congrArg (fundObj hq n) ha)).hom.hom.hom (fundVec (hq := hq) X) =
          fundVec (hq := hq) ⟨X.val, X.property.trans ha⟩ := by intro a ha X; subst ha; rfl
    exact hc l (Nat.add_sub_of_le hl).symm T
  rw [hom_hom_comp_apply, hcast1, qExtComul_fundVec]
  dsimp only
  erw [BialgebraModule.tmul_smul, BialgebraModule.tmul_sum, hom_hom_tensor_smul,
    hom_hom_tensor_smul, map_sum, map_sum]
  rw [one_mul]
  congr 1
  have hbij :
      (∑ A ∈ (powersetCard 1 T.val).attach,
        (qExtMul hq n k 1 ▷ fundObj hq n (l - 1)).hom.hom
          ((α_ (fundObj hq n k) (fundObj hq n 1) (fundObj hq n (l - 1))).inv.hom.hom
            (BialgebraModule.tmul K (UqSl K q n) (fundVec S)
              ((-q) ^ (-(invCount (T.val \ A.val) A.val : ℤ)) •
                BialgebraModule.tmul K (UqSl K q n)
                  (fundVec (hq := hq) ⟨A.val, (mem_powersetCard.mp A.property).right⟩)
                  (fundVec (hq := hq) ⟨T.val \ A.val, by
                    have h := mem_powersetCard.mp A.property
                    rw [card_sdiff_of_subset h.left, T.property, h.right]⟩))))) =
      ∑ r ∈ T.val.attach,
        if hrS : r.val ∉ S.val then
          (-q) ^ (-(invCount (T.val.erase r.val) {r.val} : ℤ) + (invCount S.val {r.val} : ℤ)) •
            BialgebraModule.tmul K (UqSl K q n)
              (fundVec (hq := hq)
                ⟨insert r.val S.val, by rw [card_insert_of_notMem hrS, S.property]⟩)
              (fundVec (hq := hq)
                ⟨T.val.erase r.val, by rw [card_erase_of_mem r.property, T.property]⟩)
        else 0 := by
    symm
    refine Finset.sum_nbij
      (fun r : {x // x ∈ T.val} ↦ (⟨{r.val},
        mem_powersetCard.mpr ⟨singleton_subset_iff.mpr r.property, card_singleton r.val⟩⟩ :
        ↥(powersetCard 1 T.val))) ?_ ?_ ?_ ?_
    · intro r _; exact mem_attach _ _
    · intro r₁ _ r₂ _ h
      exact Subtype.ext (singleton_injective (congrArg Subtype.val h))
    · intro A _
      have hA := mem_powersetCard.mp A.property
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hA.right
      have hrT : r ∈ T.val := hA.left (hr ▸ mem_singleton_self r)
      exact ⟨⟨r, hrT⟩, mem_attach _ _, Subtype.ext hr.symm⟩
    · intro r _
      have hsdiff : T.val \ {r.val} = T.val.erase r.val := sdiff_singleton_eq_erase r.val T.val
      erw [BialgebraModule.tmul_smul, hom_hom_tensor_smul, hom_hom_tensor_smul,
        FiniteHopfModuleCat.associator_inv_tmul, FiniteHopfModuleCat.whiskerRight_tmul]
      rw [qExtMul_fundVec]
      have hdisj_iff : Disjoint S.val {r.val} ↔ r.val ∉ S.val := disjoint_singleton_right
      by_cases hrS : r.val ∉ S.val
      · have hd : Disjoint S.val {r.val} := hdisj_iff.mpr hrS
        simp only [hrS, hd, not_false_eq_true, ↓reduceDIte]
        erw [← BialgebraModule.smul_tmul', smul_smul]
        have hun : S.val ∪ {r.val} = insert r.val S.val := by rw [union_comm, singleton_union]
        have hvec1 : (⟨S.val ∪ {r.val}, by
            rw [card_union_of_disjoint hd, S.property, card_singleton]⟩ : SubsetCard n (k + 1)) =
            ⟨insert r.val S.val, by rw [card_insert_of_notMem hrS, S.property]⟩ := Subtype.ext hun
        have hvec2 : (⟨T.val \ {r.val}, by
            rw [card_sdiff_of_subset (singleton_subset_iff.mpr r.property), T.property,
              card_singleton]⟩ :
            SubsetCard n (l - 1)) =
            ⟨T.val.erase r.val, by rw [card_erase_of_mem r.property, T.property]⟩ :=
          Subtype.ext hsdiff
        rw [hvec1, hvec2, hsdiff, ← zpow_natCast (-q), ← zpow_add₀ hnq]
        rfl
      · have hnd : ¬ Disjoint S.val {r.val} := fun h ↦ hrS (hdisj_iff.mp h)
        simp only [hrS, hnd, ↓reduceDIte, BialgebraModule.zero_tmul, smul_zero]
  rw [hbij]
  rw [← sum_filter_of_ne (p := fun r : {x // x ∈ T.val} ↦ r.val ∉ S.val)
    (fun r _ hr ↦ by by_contra h; exact hr (dite_eq_right_iff.mpr fun hc ↦ absurd h hc))]
  symm
  refine Finset.sum_nbij
    (fun r : {x // x ∈ T.val \ S.val} ↦ ⟨r.val, (mem_sdiff.mp r.property).left⟩) ?_ ?_ ?_ ?_
  · intro r _; exact mem_filter.mpr ⟨mem_attach _ _, (mem_sdiff.mp r.property).right⟩
  · intro r₁ _ r₂ _ h
    exact Subtype.ext (congrArg (Subtype.val : {x // x ∈ T.val} → Fin n) h)
  · intro r hr
    have hrm := (mem_filter.mp hr).right
    exact ⟨⟨r.val, mem_sdiff.mpr ⟨r.property, hrm⟩⟩, mem_attach _ _, Subtype.ext rfl⟩
  · intro r _; simp only [(mem_sdiff.mp r.property).right, not_false_eq_true, ↓reduceDIte]

/-- Helper: tensor product of two `eqToIso`s on `fundObj` acts on basis vectors by transporting
their subset cardinality proofs. -/
private theorem eqToIso_tensor_fundVec (hq : q - q⁻¹ ≠ 0) {n a b k l : ℕ}
    (ha : a = k) (hb : b = l) (X : SubsetCard n a) (Y : SubsetCard n b) :
    ((eqToIso (congrArg (fundObj hq n) ha)).hom ⊗ₘ
      (eqToIso (congrArg (fundObj hq n) hb)).hom).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundVec X) (fundVec Y)) =
    BialgebraModule.tmul K (UqSl K q n)
      (fundVec (hq := hq) ⟨X.val, X.property.trans ha⟩)
      (fundVec (hq := hq) ⟨Y.val, Y.property.trans hb⟩) := by
  subst ha hb
  simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id, hom_hom_id_apply]

/-- Helper: inversion-count identity equating the off-diagonal exponents of `F ≫ E` and `E ≫ F`
for `r₁ ∈ S \ T` and `r₂ ∈ T \ S`. -/
private theorem invCount_switch_offdiag_eq {n : ℕ} (S T : Finset (Fin n))
    {r₁ r₂ : Fin n} (hr1 : r₁ ∈ S \ T) (hr2 : r₂ ∈ T \ S) :
    -(invCount (T.erase r₂) {r₂} : ℤ) + (invCount S {r₂} : ℤ) -
      (invCount {r₁} ((insert r₂ S).erase r₁) : ℤ) + (invCount {r₁} (T.erase r₂) : ℤ) =
    -(invCount {r₁} (S.erase r₁) : ℤ) + (invCount {r₁} T : ℤ) -
      (invCount ((insert r₁ T).erase r₂) {r₂} : ℤ) + (invCount (S.erase r₁) {r₂} : ℤ) := by
  have h1m := mem_sdiff.mp hr1
  have h2m := mem_sdiff.mp hr2
  have hne : r₁ ≠ r₂ := fun h ↦ h2m.right (h ▸ h1m.left)
  have h1 : (insert r₁ T).erase r₂ = insert r₁ (T.erase r₂) := erase_insert_of_ne hne
  have h2 : (insert r₂ S).erase r₁ = insert r₂ (S.erase r₁) := erase_insert_of_ne hne.symm
  have hi1 : invCount {r₁} T = invCount {r₁} (T.erase r₂) + invCount {r₁} {r₂} := by
    rw [← invCount_union_right (disjoint_singleton_right.mpr (notMem_erase r₂ T)),
      union_comm, singleton_union, insert_erase h2m.left]
  have hi2 : invCount ((insert r₁ T).erase r₂) {r₂} =
      invCount (T.erase r₂) {r₂} + invCount {r₁} {r₂} := by
    rw [h1, ← singleton_union, union_comm,
      invCount_union_left (disjoint_singleton_right.mpr (fun h ↦ h1m.right (mem_of_mem_erase h)))]
  have hi3 : invCount S {r₂} = invCount (S.erase r₁) {r₂} + invCount {r₁} {r₂} := by
    rw [← invCount_union_left (disjoint_singleton_right.mpr (notMem_erase r₁ S)),
      union_comm, singleton_union, insert_erase h1m.left]
  have hi4 : invCount {r₁} ((insert r₂ S).erase r₁) =
      invCount {r₁} (S.erase r₁) + invCount {r₁} {r₂} := by
    rw [h2, ← singleton_union, union_comm,
      invCount_union_right (disjoint_singleton_right.mpr (fun h ↦ h2m.right (mem_of_mem_erase h)))]
  have hi1Z : (invCount {r₁} T : ℤ) = invCount {r₁} (T.erase r₂) + invCount {r₁} {r₂} := by
    exact_mod_cast hi1
  have hi2Z : (invCount ((insert r₁ T).erase r₂) {r₂} : ℤ) =
      invCount (T.erase r₂) {r₂} + invCount {r₁} {r₂} := by
    exact_mod_cast hi2
  have hi3Z : (invCount S {r₂} : ℤ) = invCount (S.erase r₁) {r₂} + invCount {r₁} {r₂} := by
    exact_mod_cast hi3
  have hi4Z : (invCount {r₁} ((insert r₂ S).erase r₁) : ℤ) =
      invCount {r₁} (S.erase r₁) + invCount {r₁} {r₂} := by
    exact_mod_cast hi4
  linarith

/-- Helper: action of `repLadderF ... 1` (followed by `eqToIso`) on a single `r₁ ∈ S \ T` summand
coming from `repLadderE ... 1`, split into the diagonal `r₂ = r₁` term and off-diagonal
`r₂ ∈ T \ S` sum. -/
private theorem repLadderEF_one_one_inner (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (hk : 1 ≤ k)
    (S : SubsetCard n k) (T : SubsetCard n l) (r₁ : {x // x ∈ S.val \ T.val}) :
    ((eqToIso (congrArg (fundObj hq n) (show k - 1 + 1 = k by omega))).hom ⊗ₘ
      (eqToIso (congrArg (fundObj hq n) (show l + 1 - 1 = l by omega))).hom).hom.hom
      ((repLadderF hq n (k - 1) (l + 1) 1).hom.hom
        ((-q) ^ (-(invCount {r₁.val} (S.val.erase r₁.val) : ℤ) +
            (invCount {r₁.val} T.val : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n)
            (fundVec (hq := hq) ⟨S.val.erase r₁.val, by
              rw [card_erase_of_mem (mem_sdiff.mp r₁.property).left, S.property]⟩)
            (fundVec (hq := hq) ⟨insert r₁.val T.val, by
              rw [card_insert_of_notMem (mem_sdiff.mp r₁.property).right, T.property]⟩))) =
    (-1 : K) ^ l •
      ((-q) ^ (-(invCount {r₁.val} (S.val.erase r₁.val) : ℤ) + (invCount {r₁.val} T.val : ℤ) -
          (invCount T.val {r₁.val} : ℤ) + (invCount (S.val.erase r₁.val) {r₁.val} : ℤ)) •
        BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T) +
      ∑ r₂ ∈ (T.val \ S.val).attach,
        (-q) ^ (-(invCount {r₁.val} (S.val.erase r₁.val) : ℤ) + (invCount {r₁.val} T.val : ℤ) -
            (invCount ((insert r₁.val T.val).erase r₂.val) {r₂.val} : ℤ) +
            (invCount (S.val.erase r₁.val) {r₂.val} : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n)
            (fundVec (hq := hq) ⟨insert r₂.val (S.val.erase r₁.val), by
              have h1 := mem_sdiff.mp r₁.property; have h2 := mem_sdiff.mp r₂.property
              rw [card_insert_of_notMem (fun h ↦ h2.right (mem_of_mem_erase h)),
                card_erase_of_mem h1.left, S.property]; omega⟩)
            (fundVec (hq := hq) ⟨(insert r₁.val T.val).erase r₂.val, by
              have h1 := mem_sdiff.mp r₁.property; have h2 := mem_sdiff.mp r₂.property
              rw [card_erase_of_mem (mem_insert_of_mem h2.left),
                card_insert_of_notMem h1.right, T.property]; omega⟩)) := by
  have hnq : (-q : K) ≠ 0 := neg_ne_zero.mpr (ne_zero_of_sub_inv_ne_zero hq)
  have hr1 := mem_sdiff.mp r₁.property
  rw [hom_hom_tensor_smul, hom_hom_tensor_smul', repLadderF_one_fundVec hq (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [hom_hom_tensor_smul, map_sum, smul_comm]
  congr 1
  have hsdiff_eq :
      insert r₁.val T.val \ S.val.erase r₁.val = insert r₁.val (T.val \ S.val) := by
    ext x; simp only [mem_sdiff, mem_insert, mem_erase, ne_eq]
    by_cases hxr : x = r₁.val
    · subst hxr
      simp only [not_true_eq_false, false_and, not_false_eq_true, and_self, true_or]
    · simp only [hxr, not_false_eq_true, true_and, false_or]
  have hnotmem : r₁.val ∉ T.val \ S.val := fun h ↦ hr1.right (mem_sdiff.mp h).left
  rw [smul_sum]
  have hmem1 : (⟨r₁.val, by rw [hsdiff_eq]; exact mem_insert_self _ _⟩ :
      {x // x ∈ insert r₁.val T.val \ S.val.erase r₁.val}) ∈
      (insert r₁.val T.val \ S.val.erase r₁.val).attach := mem_attach _ _
  rw [← Finset.add_sum_erase _ _ hmem1]
  congr 1
  · rw [hom_hom_tensor_smul, eqToIso_tensor_fundVec hq (by omega) (by omega), smul_smul,
      ← zpow_add₀ hnq]
    have hS1 : (⟨insert r₁.val (S.val.erase r₁.val), by
        rw [insert_erase hr1.left]; exact S.property⟩ : SubsetCard n k) = S :=
      Subtype.ext (insert_erase hr1.left)
    have hT1 : (⟨(insert r₁.val T.val).erase r₁.val, by
        rw [erase_insert hr1.right]; exact T.property⟩ : SubsetCard n l) = T :=
      Subtype.ext (erase_insert hr1.right)
    rw [hS1, hT1, erase_insert hr1.right]
    congr 2; ring
  · symm
    refine Finset.sum_nbij
      (fun r₂ : {x // x ∈ T.val \ S.val} ↦ (⟨r₂.val, by
        rw [hsdiff_eq]; exact mem_insert_of_mem r₂.property⟩ :
        {x // x ∈ insert r₁.val T.val \ S.val.erase r₁.val})) ?_ ?_ ?_ ?_
    · intro r₂ _
      refine mem_erase.mpr ⟨?_, mem_attach _ _⟩
      intro heq
      exact hnotmem (congrArg Subtype.val heq ▸ r₂.property)
    · intro a _ b _ h
      exact Subtype.ext
        (congrArg (Subtype.val : {x // x ∈ insert r₁.val T.val \ S.val.erase r₁.val} → Fin n) h)
    · intro r₂ hr₂
      have hne := (mem_erase.mp hr₂).left
      have hm2 : r₂.val ∈ insert r₁.val (T.val \ S.val) := hsdiff_eq ▸ r₂.property
      rcases mem_insert.mp hm2 with heq | hm2'
      · exact absurd (Subtype.ext heq) hne
      · exact ⟨⟨r₂.val, hm2'⟩, mem_attach _ _, Subtype.ext rfl⟩
    · intro r₂ _
      rw [hom_hom_tensor_smul, eqToIso_tensor_fundVec hq (by omega) (by omega), smul_smul,
        ← zpow_add₀ hnq]
      congr 2; ring

/-- Helper: explicit basis evaluation of `E^{(1)} ≫ F^{(1)}` on `fundVec S ⊗ fundVec T`, split
into diagonal and off-diagonal sums. -/
private theorem repLadderEF_one_one_fundVec (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (hk : 1 ≤ k)
    (S : SubsetCard n k) (T : SubsetCard n l) :
    (repLadderE hq n k l 1 ≫ repLadderF hq n (k - 1) (l + 1) 1 ≫
      ((eqToIso (congrArg (fundObj hq n) (show k - 1 + 1 = k by omega))).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq n) (show l + 1 - 1 = l by omega))).hom)).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T)) =
    (q ^ ((k : ℤ) - 1 - l) *
      ∑ r ∈ S.val \ T.val, q ^ (2 * ((invCount {r} T.val : ℤ) - invCount {r} (S.val.erase r)))) •
        BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T) +
    (-1 : K) ^ (k - 1 + l) • ∑ r₁ ∈ (S.val \ T.val).attach, ∑ r₂ ∈ (T.val \ S.val).attach,
      (-q) ^ (-(invCount {r₁.val} (S.val.erase r₁.val) : ℤ) + (invCount {r₁.val} T.val : ℤ) -
          (invCount ((insert r₁.val T.val).erase r₂.val) {r₂.val} : ℤ) +
          (invCount (S.val.erase r₁.val) {r₂.val} : ℤ)) •
        BialgebraModule.tmul K (UqSl K q n)
          (fundVec (hq := hq) ⟨insert r₂.val (S.val.erase r₁.val), by
            have h1 := mem_sdiff.mp r₁.property; have h2 := mem_sdiff.mp r₂.property
            rw [card_insert_of_notMem (fun h ↦ h2.right (mem_of_mem_erase h)),
              card_erase_of_mem h1.left, S.property]; omega⟩)
          (fundVec (hq := hq) ⟨(insert r₁.val T.val).erase r₂.val, by
            have h1 := mem_sdiff.mp r₁.property; have h2 := mem_sdiff.mp r₂.property
            rw [card_erase_of_mem (mem_insert_of_mem h2.left),
              card_insert_of_notMem h1.right, T.property]; omega⟩) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  simp only [hom_hom_comp_apply]
  rw [repLadderE_one_fundVec hq hk, hom_hom_tensor_smul, hom_hom_tensor_smul', map_sum, map_sum]
  rw [sum_congr rfl fun r₁ _ ↦ repLadderEF_one_one_inner hq hk S T r₁]
  erw [← smul_sum, smul_smul, ← pow_add, sum_add_distrib, smul_add]
  congr 1
  erw [← sum_smul, smul_smul, ← sum_attach (S.val \ T.val)
    (fun r ↦ q ^ (2 * ((invCount {r} T.val : ℤ) - invCount {r} (S.val.erase r)))),
    mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun r _ ↦ ?_
  have hr := mem_sdiff.mp r.property
  have hsw1 : invCount {r.val} T.val + invCount T.val {r.val} = l := by
    have h := invCount_add_swap (disjoint_singleton_left.mpr hr.right)
    rw [card_singleton, one_mul, T.property] at h; exact h
  have hsw2 : invCount {r.val} (S.val.erase r.val) +
      invCount (S.val.erase r.val) {r.val} = k - 1 := by
    have h := invCount_add_swap (disjoint_singleton_left.mpr (notMem_erase r.val S.val))
    rw [card_singleton, one_mul, card_erase_of_mem hr.left, S.property] at h; exact h
  have hsw1Z : (invCount {r.val} T.val : ℤ) + invCount T.val {r.val} = l := by exact_mod_cast hsw1
  have hsw2Z : (invCount {r.val} (S.val.erase r.val) : ℤ) + invCount (S.val.erase r.val) {r.val} =
      (k : ℤ) - 1 := by
    have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [← this]; exact_mod_cast hsw2
  rw [show (-q : K) = (-1 : K) * q by ring, mul_zpow]
  have hexp :
      -(invCount {r.val} (S.val.erase r.val) : ℤ) + (invCount {r.val} T.val : ℤ) -
        (invCount T.val {r.val} : ℤ) + (invCount (S.val.erase r.val) {r.val} : ℤ) =
      ((k : ℤ) - 1 - l) +
        2 * ((invCount {r.val} T.val : ℤ) - invCount {r.val} (S.val.erase r.val)) := by
    linarith
  rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ hq0, zpow_mul, zpow_two, neg_one_mul, neg_neg,
    one_zpow, mul_one, ← mul_assoc]
  have hneg : (-1 : K) ^ (k - 1 + l) * (-1 : K) ^ ((k : ℤ) - 1 - l) = 1 := by
    rw [← zpow_natCast (-1 : K), ← zpow_add₀ (by norm_num)]
    have he : ((k - 1 + l : ℕ) : ℤ) + ((k : ℤ) - 1 - l) = 2 * ((k : ℤ) - 1) := by omega
    rw [he, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
  rw [hneg, one_mul]

/-- Helper: action of `repLadderE ... 1` (followed by `eqToIso`) on a single `r₂ ∈ T \ S` summand
coming from `repLadderF ... 1`, split into the diagonal `r₁ = r₂` term and off-diagonal
`r₁ ∈ S \ T` sum. -/
private theorem repLadderFE_one_one_inner (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    (S : SubsetCard n k) (T : SubsetCard n l) (r₂ : {x // x ∈ T.val \ S.val}) :
    ((eqToIso (congrArg (fundObj hq n) (show k + 1 - 1 = k by omega))).hom ⊗ₘ
      (eqToIso (congrArg (fundObj hq n) (show l - 1 + 1 = l by omega))).hom).hom.hom
      ((repLadderE hq n (k + 1) (l - 1) 1).hom.hom
        ((-q) ^ (-(invCount (T.val.erase r₂.val) {r₂.val} : ℤ) +
            (invCount S.val {r₂.val} : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n)
            (fundVec (hq := hq) ⟨insert r₂.val S.val, by
              rw [card_insert_of_notMem (mem_sdiff.mp r₂.property).right, S.property]⟩)
            (fundVec (hq := hq) ⟨T.val.erase r₂.val, by
              rw [card_erase_of_mem (mem_sdiff.mp r₂.property).left, T.property]⟩))) =
    (-1 : K) ^ k •
      ((-q) ^ (-(invCount (T.val.erase r₂.val) {r₂.val} : ℤ) + (invCount S.val {r₂.val} : ℤ) -
          (invCount {r₂.val} S.val : ℤ) + (invCount {r₂.val} (T.val.erase r₂.val) : ℤ)) •
        BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T) +
      ∑ r₁ ∈ (S.val \ T.val).attach,
        (-q) ^ (-(invCount (T.val.erase r₂.val) {r₂.val} : ℤ) +
            (invCount S.val {r₂.val} : ℤ) -
            (invCount {r₁.val} ((insert r₂.val S.val).erase r₁.val) : ℤ) +
            (invCount {r₁.val} (T.val.erase r₂.val) : ℤ)) •
          BialgebraModule.tmul K (UqSl K q n)
            (fundVec (hq := hq) ⟨insert r₂.val (S.val.erase r₁.val), by
              have h1 := mem_sdiff.mp r₁.property; have h2 := mem_sdiff.mp r₂.property
              rw [card_insert_of_notMem (fun h ↦ h2.right (mem_of_mem_erase h)),
                card_erase_of_mem h1.left, S.property]; omega⟩)
            (fundVec (hq := hq) ⟨(insert r₁.val T.val).erase r₂.val, by
              have h1 := mem_sdiff.mp r₁.property; have h2 := mem_sdiff.mp r₂.property
              rw [card_erase_of_mem (mem_insert_of_mem h2.left),
                card_insert_of_notMem h1.right, T.property]; omega⟩)) := by
  have hnq : (-q : K) ≠ 0 := neg_ne_zero.mpr (ne_zero_of_sub_inv_ne_zero hq)
  have hr2 := mem_sdiff.mp r₂.property
  rw [hom_hom_tensor_smul, hom_hom_tensor_smul', repLadderE_one_fundVec hq (by omega)]
  simp only [Nat.add_sub_cancel]
  rw [hom_hom_tensor_smul, map_sum, smul_comm]
  congr 1
  have hsdiff_eq :
      insert r₂.val S.val \ T.val.erase r₂.val = insert r₂.val (S.val \ T.val) := by
    ext x; simp only [mem_sdiff, mem_insert, mem_erase, ne_eq]
    by_cases hxr : x = r₂.val
    · subst hxr
      simp only [not_true_eq_false, false_and, not_false_eq_true, and_self, true_or]
    · simp only [hxr, not_false_eq_true, true_and, false_or]
  have hnotmem : r₂.val ∉ S.val \ T.val := fun h ↦ hr2.right (mem_sdiff.mp h).left
  rw [smul_sum]
  have hmem2 : (⟨r₂.val, by rw [hsdiff_eq]; exact mem_insert_self _ _⟩ :
      {x // x ∈ insert r₂.val S.val \ T.val.erase r₂.val}) ∈
      (insert r₂.val S.val \ T.val.erase r₂.val).attach := mem_attach _ _
  rw [← Finset.add_sum_erase _ _ hmem2]
  congr 1
  · rw [hom_hom_tensor_smul, eqToIso_tensor_fundVec hq (by omega) (by omega), smul_smul,
      ← zpow_add₀ hnq]
    have hS1 : (⟨(insert r₂.val S.val).erase r₂.val, by
        rw [erase_insert hr2.right]; exact S.property⟩ : SubsetCard n k) = S :=
      Subtype.ext (erase_insert hr2.right)
    have hT1 : (⟨insert r₂.val (T.val.erase r₂.val), by
        rw [insert_erase hr2.left]; exact T.property⟩ : SubsetCard n l) = T :=
      Subtype.ext (insert_erase hr2.left)
    rw [hS1, hT1, erase_insert hr2.right]
    congr 2; ring
  · symm
    refine Finset.sum_nbij
      (fun r₁ : {x // x ∈ S.val \ T.val} ↦ (⟨r₁.val, by
        rw [hsdiff_eq]; exact mem_insert_of_mem r₁.property⟩ :
        {x // x ∈ insert r₂.val S.val \ T.val.erase r₂.val})) ?_ ?_ ?_ ?_
    · intro r₁ _
      refine mem_erase.mpr ⟨?_, mem_attach _ _⟩
      intro heq
      exact hnotmem (congrArg Subtype.val heq ▸ r₁.property)
    · intro a _ b _ h
      exact Subtype.ext
        (congrArg (Subtype.val : {x // x ∈ insert r₂.val S.val \ T.val.erase r₂.val} → Fin n) h)
    · intro r₁ hr₁
      have hne := (mem_erase.mp hr₁).left
      have hm1 : r₁.val ∈ insert r₂.val (S.val \ T.val) := hsdiff_eq ▸ r₁.property
      rcases mem_insert.mp hm1 with heq | hm1'
      · exact absurd (Subtype.ext heq) hne
      · exact ⟨⟨r₁.val, hm1'⟩, mem_attach _ _, Subtype.ext rfl⟩
    · intro r₁ _
      have hr1 := mem_sdiff.mp r₁.property
      have hne12 : r₁.val ≠ r₂.val := fun h ↦ hr2.right (h ▸ hr1.left)
      rw [hom_hom_tensor_smul, eqToIso_tensor_fundVec hq (by omega) (by omega), smul_smul,
        ← zpow_add₀ hnq]
      have hseq : (insert r₂.val S.val).erase r₁.val = insert r₂.val (S.val.erase r₁.val) :=
        erase_insert_of_ne hne12.symm
      have hteq : insert r₁.val (T.val.erase r₂.val) = (insert r₁.val T.val).erase r₂.val :=
        (erase_insert_of_ne hne12).symm
      have hv1 : (⟨(insert r₂.val S.val).erase r₁.val, by
          rw [hseq, card_insert_of_notMem (fun h ↦ hr2.right (mem_of_mem_erase h)),
            card_erase_of_mem hr1.left, S.property]; omega⟩ : SubsetCard n k) =
          ⟨insert r₂.val (S.val.erase r₁.val), by
            rw [card_insert_of_notMem (fun h ↦ hr2.right (mem_of_mem_erase h)),
              card_erase_of_mem hr1.left, S.property]; omega⟩ := Subtype.ext hseq
      have hv2 : (⟨insert r₁.val (T.val.erase r₂.val), by
          rw [hteq, card_erase_of_mem (mem_insert_of_mem hr2.left),
            card_insert_of_notMem hr1.right, T.property]; omega⟩ : SubsetCard n l) =
          ⟨(insert r₁.val T.val).erase r₂.val, by
            rw [card_erase_of_mem (mem_insert_of_mem hr2.left),
              card_insert_of_notMem hr1.right, T.property]; omega⟩ := Subtype.ext hteq
      rw [hv1, hv2]; congr 2; ring

/-- Helper: explicit basis evaluation of `F^{(1)} ≫ E^{(1)}` (for both `l = 0` and `1 ≤ l`) on
`fundVec S ⊗ fundVec T`, split into diagonal and off-diagonal sums matching `E^{(1)} ≫ F^{(1)}`. -/
private theorem repLadderFE_one_one_fundVec (hq : q - q⁻¹ ≠ 0) {n k l : ℕ} (hk : 1 ≤ k)
    (S : SubsetCard n k) (T : SubsetCard n l) :
    (if hl : 1 ≤ l then
      repLadderF hq n k l 1 ≫ repLadderE hq n (k + 1) (l - 1) 1 ≫
        ((eqToIso (congrArg (fundObj hq n) (show k + 1 - 1 = k by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq n) (show l - 1 + 1 = l by omega))).hom)
    else 0).hom.hom (BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T)) =
    (q ^ ((k : ℤ) - 1 - l) *
      ∑ r ∈ T.val \ S.val,
        q ^ (2 * (-(invCount {r} S.val : ℤ) + invCount {r} (T.val.erase r) + 1))) •
        BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T) +
    (-1 : K) ^ (k - 1 + l) • ∑ r₁ ∈ (S.val \ T.val).attach, ∑ r₂ ∈ (T.val \ S.val).attach,
      (-q) ^ (-(invCount {r₁.val} (S.val.erase r₁.val) : ℤ) + (invCount {r₁.val} T.val : ℤ) -
          (invCount ((insert r₁.val T.val).erase r₂.val) {r₂.val} : ℤ) +
          (invCount (S.val.erase r₁.val) {r₂.val} : ℤ)) •
        BialgebraModule.tmul K (UqSl K q n)
          (fundVec (hq := hq) ⟨insert r₂.val (S.val.erase r₁.val), by
            have h1 := mem_sdiff.mp r₁.property; have h2 := mem_sdiff.mp r₂.property
            rw [card_insert_of_notMem (fun h ↦ h2.right (mem_of_mem_erase h)),
              card_erase_of_mem h1.left, S.property]; omega⟩)
          (fundVec (hq := hq) ⟨(insert r₁.val T.val).erase r₂.val, by
            have h1 := mem_sdiff.mp r₁.property; have h2 := mem_sdiff.mp r₂.property
            rw [card_erase_of_mem (mem_insert_of_mem h2.left),
              card_insert_of_notMem h1.right, T.property]; omega⟩) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  by_cases hl : 1 ≤ l
  · simp only [hl, ↓reduceDIte, hom_hom_comp_apply]
    rw [repLadderF_one_fundVec hq hl, hom_hom_tensor_smul, hom_hom_tensor_smul', map_sum, map_sum]
    rw [sum_congr rfl fun r₂ _ ↦ repLadderFE_one_one_inner hq hk hl S T r₂]
    erw [← smul_sum, smul_smul, ← pow_add, sum_add_distrib, smul_add]
    congr 1
    · erw [← sum_smul, smul_smul, ← sum_attach (T.val \ S.val)
        (fun r ↦ q ^ (2 * (-(invCount {r} S.val : ℤ) + invCount {r} (T.val.erase r) + 1))),
        mul_sum, mul_sum]
      congr 1
      refine sum_congr rfl fun r _ ↦ ?_
      have hr := mem_sdiff.mp r.property
      have hsw1 : invCount {r.val} S.val + invCount S.val {r.val} = k := by
        have h := invCount_add_swap (disjoint_singleton_left.mpr hr.right)
        rw [card_singleton, one_mul, S.property] at h; exact h
      have hsw2 : invCount {r.val} (T.val.erase r.val) +
          invCount (T.val.erase r.val) {r.val} = l - 1 := by
        have h := invCount_add_swap (disjoint_singleton_left.mpr (notMem_erase r.val T.val))
        rw [card_singleton, one_mul, card_erase_of_mem hr.left, T.property] at h; exact h
      have hsw1Z : (invCount {r.val} S.val : ℤ) + invCount S.val {r.val} = k := by
        exact_mod_cast hsw1
      have hsw2Z : (invCount {r.val} (T.val.erase r.val) : ℤ) +
          invCount (T.val.erase r.val) {r.val} = (l : ℤ) - 1 := by
        have : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
        rw [← this]; exact_mod_cast hsw2
      rw [show (-q : K) = (-1 : K) * q by ring, mul_zpow]
      have hexp :
          -(invCount (T.val.erase r.val) {r.val} : ℤ) + (invCount S.val {r.val} : ℤ) -
            (invCount {r.val} S.val : ℤ) + (invCount {r.val} (T.val.erase r.val) : ℤ) =
          ((k : ℤ) - 1 - l) +
            2 * (-(invCount {r.val} S.val : ℤ) + invCount {r.val} (T.val.erase r.val) + 1) := by
        linarith
      rw [hexp, zpow_add₀ (by norm_num), zpow_add₀ hq0, zpow_mul, zpow_two, neg_one_mul, neg_neg,
        one_zpow, mul_one, ← mul_assoc]
      have hneg : (-1 : K) ^ (l - 1 + k) * (-1 : K) ^ ((k : ℤ) - 1 - l) = 1 := by
        rw [← zpow_natCast (-1 : K), ← zpow_add₀ (by norm_num)]
        have he : ((l - 1 + k : ℕ) : ℤ) + ((k : ℤ) - 1 - l) = 2 * ((k : ℤ) - 1) := by omega
        rw [he, zpow_mul, zpow_two, neg_one_mul, neg_neg, one_zpow]
      rw [hneg, one_mul]
    · rw [Finset.sum_comm]
      have hsign : (-1 : K) ^ (l - 1 + k) = (-1 : K) ^ (k - 1 + l) := by congr 1; omega
      rw [hsign]; congr 1
      refine sum_congr rfl fun r₁ _ ↦ sum_congr rfl fun r₂ _ ↦ ?_
      congr 1; congr 1
      exact invCount_switch_offdiag_eq S.val T.val r₁.property r₂.property
  · -- `l = 0`: `T.val = ∅`, so `T.val \ S.val = ∅` and both sides are `0`
    have hl0 : l = 0 := by omega
    have hTe : T.val = ∅ := card_eq_zero.mp (T.property.trans hl0)
    have hTS : T.val \ S.val = ∅ := by rw [hTe, empty_sdiff]
    simp only [hl, ↓reduceDIte]
    rw [sum_eq_zero (fun r hr ↦ by rw [hTS] at hr; exact absurd hr (notMem_empty _)),
      mul_zero, zero_smul, zero_add,
      sum_eq_zero (fun r₁ _ ↦ sum_eq_zero (fun r₂ _ ↦ by
        have hx : ∀ x : Fin n, x ∈ T.val \ S.val → False := fun x hx ↦ by
          rw [hTS] at hx; exact notMem_empty x hx
        exact False.elim (hx r₂.val r₂.property))),
      smul_zero]
    rfl

/-- Base case `(r = 1, s = 1)` of the square-switch relation Eq. (2.10), proved directly via
**Eq. (3.7) (`commutator_subset_sum`)**. -/
theorem repLadder_switch_one_one (hq : q - q⁻¹ ≠ 0) (n k l : ℕ) (hk : 1 ≤ k) :
    repLadderE hq n k l 1 ≫ repLadderF hq n (k - 1) (l + 1) 1 ≫
      ((eqToIso (congrArg (fundObj hq n) (show k - 1 + 1 = k by omega))).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq n) (show l + 1 - 1 = l by omega))).hom) =
    (if hl : 1 ≤ l then
      repLadderF hq n k l 1 ≫ repLadderE hq n (k + 1) (l - 1) 1 ≫
        ((eqToIso (congrArg (fundObj hq n) (show k + 1 - 1 = k by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq n) (show l - 1 + 1 = l by omega))).hom)
    else 0) + quantumInteger q ((k : ℤ) - l) • 𝟙 (fundObj hq n k ⊗ fundObj hq n l) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  apply fundObj_tensor_ext; intro S T
  have hadd : ∀ (f g : fundObj hq n k ⊗ fundObj hq n l ⟶ fundObj hq n k ⊗ fundObj hq n l) (x),
      (f + g).hom.hom x = f.hom.hom x + g.hom.hom x := fun _ _ _ ↦ rfl
  rw [hadd, repLadderEF_one_one_fundVec hq hk S T, repLadderFE_one_one_fundVec hq hk S T]
  have hcomm := commutator_subset_sum hq S.val T.val
  rw [S.property, T.property] at hcomm
  have hdiag :
      q ^ ((k : ℤ) - 1 - l) *
          ∑ r ∈ S.val \ T.val, q ^ (2 * ((invCount {r} T.val : ℤ) - invCount {r} (S.val.erase r))) =
      q ^ ((k : ℤ) - 1 - l) *
          ∑ r ∈ T.val \ S.val,
            q ^ (2 * (-(invCount {r} S.val : ℤ) + invCount {r} (T.val.erase r) + 1)) +
        quantumInteger q ((k : ℤ) - l) := by
    have h1 := congrArg (q ^ ((k : ℤ) - 1 - l) * ·) hcomm
    have hexp : ((k : ℤ) - 1 - l) + ((l : ℤ) - k + 1) = 0 := by ring
    rw [mul_sub, ← mul_assoc, ← zpow_add₀ hq0, hexp, zpow_zero, one_mul] at h1
    rw [← h1]; ring
  have hid : (quantumInteger q ((k : ℤ) - l) • 𝟙 (fundObj hq n k ⊗ fundObj hq n l)).hom.hom
      (BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T)) =
      quantumInteger q ((k : ℤ) - l) •
        BialgebraModule.tmul K (UqSl K q n) (fundVec S) (fundVec T) := rfl
  rw [hid, hdiag, add_smul]
  abel

/-- Quantum integer identity `[s + 1]_q * [m - s]_q = [m + 1 - s]_q * [s]_q + [m - 2s]_q`. -/
lemma quantumInteger_switch_step (hq : q - q⁻¹ ≠ 0) (m : ℤ) (s : ℕ) :
    quantumInteger q ((s + 1 : ℕ) : ℤ) * quantumInteger q (m - s) =
      quantumInteger q (m + 1 - s) * quantumInteger q (s : ℤ) +
        quantumInteger q (m - 2 * s) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  simp only [quantumInteger_def]
  push_cast
  simp only [zpow_neg, zpow_sub₀ hq0, zpow_add₀ hq0, mul_comm (2 : ℤ), zpow_mul, zpow_ofNat]
  field_simp
  ring

/-- Quantum binomial step identity for Lusztig induction on `r`:
`[M choose j] * [r + 1 - j] + [M choose j - 1] * [M + r + 2 - j] = [r + 1] * [M + 1 choose j]`. -/
lemma qBinom_switch_step (hq : IsGenericQuantumParameter q) (M : ℤ) (r j : ℕ) (hj : 1 ≤ j) :
    qBinom q M j * quantumInteger q ((r + 1 : ℕ) - (j : ℤ)) +
      qBinom q M (j - 1) * quantumInteger q (M + r + 2 - j) =
    quantumInteger q ((r + 1 : ℕ) : ℤ) * qBinom q (M + 1) j := by
  have hq' : q - q⁻¹ ≠ 0 := hq.sub_inv_ne_zero
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq'
  obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [Nat.add_sub_cancel]
  rw [qBinom_add_one_succ hq M j']
  have hrec := qBinom_succ_right hq M j'
  have h1 : quantumInteger q ((r + 1 : ℕ) : ℤ) * q ^ (j' + 1 : ℤ) -
      quantumInteger q ((r + 1 : ℕ) - ((j' + 1 : ℕ) : ℤ)) =
      q ^ ((r + 1 : ℕ) : ℤ) * quantumInteger q ((j' + 1 : ℕ) : ℤ) := by
    simp only [quantumInteger_def]
    push_cast
    simp only [zpow_neg, zpow_sub₀ hq0, zpow_add₀ hq0, zpow_one]
    field_simp
    ring
  have h2 : q ^ ((r + 1 : ℕ) : ℤ) * quantumInteger q (M - j') +
      quantumInteger q ((r + 1 : ℕ) : ℤ) * q ^ (-(M - j')) =
      quantumInteger q (M + r + 2 - ((j' + 1 : ℕ) : ℤ)) := by
    simp only [quantumInteger_def]
    push_cast
    simp only [zpow_neg, zpow_sub₀ hq0, zpow_add₀ hq0, zpow_ofNat]
    field_simp
    ring
  calc qBinom q M (j' + 1) * quantumInteger q ((r + 1 : ℕ) - ((j' + 1 : ℕ) : ℤ)) +
        qBinom q M j' * quantumInteger q (M + r + 2 - ((j' + 1 : ℕ) : ℤ))
      = qBinom q M (j' + 1) *
          (quantumInteger q ((r + 1 : ℕ) : ℤ) * q ^ (j' + 1 : ℤ) -
            q ^ ((r + 1 : ℕ) : ℤ) * quantumInteger q ((j' + 1 : ℕ) : ℤ)) +
        qBinom q M j' *
          (q ^ ((r + 1 : ℕ) : ℤ) * quantumInteger q (M - j') +
            quantumInteger q ((r + 1 : ℕ) : ℤ) * q ^ (-(M - j'))) := by
              rw [← h1, ← h2]; ring
    _ = quantumInteger q ((r + 1 : ℕ) : ℤ) *
          (q ^ (j' + 1 : ℤ) * qBinom q M (j' + 1) + q ^ (-(M - j')) * qBinom q M j') +
        q ^ ((r + 1 : ℕ) : ℤ) *
          (qBinom q M j' * quantumInteger q (M - j') -
            qBinom q M (j' + 1) * quantumInteger q ((j' + 1 : ℕ) : ℤ)) := by ring
    _ = quantumInteger q ((r + 1 : ℕ) : ℤ) *
          (q ^ (j' + 1 : ℤ) * qBinom q M (j' + 1) + q ^ (-(M - j')) * qBinom q M j') := by
            rw [Nat.cast_add j' 1, Nat.cast_one, hrec, sub_self, mul_zero, add_zero]

/-- Helper: naturality of `repLadderE` with respect to `eqToIso`. -/
lemma repLadderE_eqToIso (hq : q - q⁻¹ ≠ 0) {n a b c d s : ℕ}
    (hab : a = b) (hcd : c = d) :
    ((eqToIso (congrArg (fundObj hq n) hab)).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq n) hcd)).hom) ≫
      repLadderE hq n b d s =
    repLadderE hq n a c s ≫
      ((eqToIso (congrArg (fundObj hq n) (by omega : a - s = b - s))).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq n) (by omega : c + s = d + s))).hom) := by
  subst hab hcd; simp

/-- Helper: naturality of `repLadderF` with respect to `eqToIso`. -/
lemma repLadderF_eqToIso (hq : q - q⁻¹ ≠ 0) {n a b c d r : ℕ}
    (hab : a = b) (hcd : c = d) :
    ((eqToIso (congrArg (fundObj hq n) hab)).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq n) hcd)).hom) ≫
      repLadderF hq n b d r =
    repLadderF hq n a c r ≫
      ((eqToIso (congrArg (fundObj hq n) (by omega : a + r = b + r))).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq n) (by omega : c - r = d - r))).hom) := by
  subst hab hcd; simp

/-- Helper: composing two tensor `eqToIso`s in any monoidal category. -/
lemma eqToIso_tensor_comp {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C}
    (hx₁ : X₁ = X₂) (hx₂ : X₂ = X₃) (hy₁ : Y₁ = Y₂) (hy₂ : Y₂ = Y₃) :
    ((eqToIso hx₁).hom ⊗ₘ (eqToIso hy₁).hom) ≫
      ((eqToIso hx₂).hom ⊗ₘ (eqToIso hy₂).hom) =
    ((eqToIso (hx₁.trans hx₂)).hom ⊗ₘ (eqToIso (hy₁.trans hy₂)).hom) := by
  subst hx₁ hx₂ hy₁ hy₂; simp

lemma eqToIso_tensor_comp_assoc {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ Z : C}
    (hx₁ : X₁ = X₂) (hx₂ : X₂ = X₃) (hy₁ : Y₁ = Y₂) (hy₂ : Y₂ = Y₃)
    (f : X₃ ⊗ Y₃ ⟶ Z) :
    ((eqToIso hx₁).hom ⊗ₘ (eqToIso hy₁).hom) ≫
      ((eqToIso hx₂).hom ⊗ₘ (eqToIso hy₂).hom) ≫ f =
    ((eqToIso (hx₁.trans hx₂)).hom ⊗ₘ (eqToIso (hy₁.trans hy₂)).hom) ≫ f := by
  rw [← Category.assoc, eqToIso_tensor_comp]

/-- `E^{(s)} ≫ E^{(1)} = [s + 1]_q • E^{(s + 1)}` directly on `fundObj`. -/
lemma repLadderE_comp_one (hq : IsGenericQuantumParameter q) (n k l s : ℕ) :
    repLadderE hq.sub_inv_ne_zero n k l s ≫ repLadderE hq.sub_inv_ne_zero n (k - s) (l + s) 1 ≫
      ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
          (show k - s - 1 = k - (s + 1) by omega))).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
          (show l + s + 1 = l + (s + 1) by omega))).hom) =
    quantumInteger q ((s + 1 : ℕ) : ℤ) • repLadderE hq.sub_inv_ne_zero n k l (s + 1) := by
  let hq' := hq.sub_inv_ne_zero
  have h := repLadderE_comp hq' n k l 1 s
  have hq1 : quantumBinomial q (1 + s) 1 = quantumInteger q ((s + 1 : ℕ) : ℤ) := by
    rw [Nat.add_comm 1 s, ← qBinom_natCast hq, qBinom_one_right hq']
  rw [hq1] at h
  have hnat : ∀ (a b : ℕ) (hab : a = b) (hka : k - s - 1 = k - a) (hla : l + s + 1 = l + a),
      repLadderE hq' n k l s ≫ repLadderE hq' n (k - s) (l + s) 1 ≫
        ((eqToIso (congrArg (fundObj hq' n) hka)).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq' n) hla)).hom) =
      quantumInteger q ((s + 1 : ℕ) : ℤ) • repLadderE hq' n k l a →
      repLadderE hq' n k l s ≫ repLadderE hq' n (k - s) (l + s) 1 ≫
        ((eqToIso (congrArg (fundObj hq' n) (hab ▸ hka))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq' n) (hab ▸ hla))).hom) =
      quantumInteger q ((s + 1 : ℕ) : ℤ) • repLadderE hq' n k l b := by
    intro a b hab hka hla; subst hab; exact id
  exact hnat (1 + s) (s + 1) (Nat.add_comm 1 s) (by omega) (by omega) h

/-- `F^{(r)} ≫ F^{(1)} = [r + 1]_q • F^{(r + 1)}` directly on `fundObj`. -/
lemma repLadderF_comp_one (hq : IsGenericQuantumParameter q) (n k l r : ℕ) :
    repLadderF hq.sub_inv_ne_zero n k l r ≫ repLadderF hq.sub_inv_ne_zero n (k + r) (l - r) 1 ≫
      ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
          (show k + r + 1 = k + (r + 1) by omega))).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
          (show l - r - 1 = l - (r + 1) by omega))).hom) =
    quantumInteger q ((r + 1 : ℕ) : ℤ) • repLadderF hq.sub_inv_ne_zero n k l (r + 1) := by
  let hq' := hq.sub_inv_ne_zero
  have h := repLadderF_comp hq' n k l 1 r
  have hq1 : quantumBinomial q (1 + r) 1 = quantumInteger q ((r + 1 : ℕ) : ℤ) := by
    rw [Nat.add_comm 1 r, ← qBinom_natCast hq, qBinom_one_right hq']
  rw [hq1] at h
  have hnat : ∀ (a b : ℕ) (hab : a = b) (hka : k + r + 1 = k + a) (hla : l - r - 1 = l - a),
      repLadderF hq' n k l r ≫ repLadderF hq' n (k + r) (l - r) 1 ≫
        ((eqToIso (congrArg (fundObj hq' n) hka)).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq' n) hla)).hom) =
      quantumInteger q ((r + 1 : ℕ) : ℤ) • repLadderF hq' n k l a →
      repLadderF hq' n k l r ≫ repLadderF hq' n (k + r) (l - r) 1 ≫
        ((eqToIso (congrArg (fundObj hq' n) (hab ▸ hka))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq' n) (hab ▸ hla))).hom) =
      quantumInteger q ((r + 1 : ℕ) : ℤ) • repLadderF hq' n k l b := by
    intro a b hab hka hla; subst hab; exact id
  exact hnat (1 + r) (r + 1) (Nat.add_comm 1 r) (by omega) (by omega) h

/-- Helper: `r = 1` case of the square-switch relation Eq. (2.10) on `fundObj`, by induction on
`s`. -/
private theorem repLadder_switch_one_s (hq : IsGenericQuantumParameter q) (n k l : ℕ) :
    ∀ (s : ℕ) (hs : s ≤ k) (hls : 1 ≤ l + s),
    repLadderE hq.sub_inv_ne_zero n k l s ≫ repLadderF hq.sub_inv_ne_zero n (k - s) (l + s) 1 =
      (if hl : 1 ≤ l then
        repLadderF hq.sub_inv_ne_zero n k l 1 ≫
          repLadderE hq.sub_inv_ne_zero n (k + 1) (l - 1) s ≫
          ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
              (by omega : k + 1 - s = k - s + 1))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
              (by omega : l - 1 + s = l + s - 1))).hom)
      else 0) +
      (if hs1 : 1 ≤ s then
        quantumInteger q ((k : ℤ) - l + 1 - s) •
          (repLadderE hq.sub_inv_ne_zero n k l (s - 1) ≫
            ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                (by omega : k - (s - 1) = k - s + 1))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                (by omega : l + (s - 1) = l + s - 1))).hom))
      else 0) := by
  intro s
  induction s with
  | zero =>
    intro _ hl1
    have hl : 1 ≤ l := by omega
    have h0 : ¬ (1 ≤ 0) := by omega
    simp only [hl, h0, ↓reduceDIte, repLadderE_zero, Category.id_comp]
    simp [eqToIso_refl]
  | succ s ih =>
    intro hs1 _
    let hq' := hq.sub_inv_ne_zero
    by_cases hs0 : s = 0
    · subst hs0
      simp only [Nat.zero_add, le_refl, ↓reduceDIte]
      have h11 := repLadder_switch_one_one hq' n k l hs1
      have h2 := congrArg (· ≫
        ((eqToIso (congrArg (fundObj hq' n) (show k = k - 1 + 1 by omega))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq' n) (show l = l + 1 - 1 by omega))).hom)) h11
      simp only [Category.assoc, Preadditive.add_comp, Linear.smul_comp, Category.id_comp] at h2
      have hL : ((eqToIso (congrArg (fundObj hq' n) (show k - 1 + 1 = k by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n) (show l + 1 - 1 = l by omega))).hom) ≫
          ((eqToIso (congrArg (fundObj hq' n) (show k = k - 1 + 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n) (show l = l + 1 - 1 by omega))).hom) = 𝟙 _ := by
        rw [eqToIso_tensor_comp]
        simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id]
      rw [hL, Category.comp_id] at h2
      rw [h2]
      congr 1
      · split_ifs with hl
        · simp only [Category.assoc, eqToIso_tensor_comp]
        · exact Limits.zero_comp
      · erw [repLadderE_zero, Category.id_comp]
        congr 1
        · congr 1; push_cast; ring
    · have hs_pos : 1 ≤ s := by omega
      have hqi_ne : quantumInteger q ((s + 1 : ℕ) : ℤ) ≠ 0 :=
        quantumInteger_ne_zero hq (by omega)
      apply smul_right_injective _ hqi_ne
      dsimp only
      have hEs := (repLadderE_comp_one hq n k l s).symm
      rw [← Linear.smul_comp, hEs, Category.assoc, Category.assoc,
        repLadderF_eqToIso hq' (a := k - s - 1) (b := k - (s + 1)) (c := l + s + 1)
          (d := l + (s + 1)) (by omega) (by omega)]
      -- Use `repLadder_switch_one_one` at `(k - s, l + s)`!
      have h11 := repLadder_switch_one_one hq' n (k - s) (l + s) (by omega)
      have h11' :
          repLadderE hq' n (k - s) (l + s) 1 ≫ repLadderF hq' n (k - s - 1) (l + s + 1) 1 =
          (repLadderF hq' n (k - s) (l + s) 1 ≫ repLadderE hq' n (k - s + 1) (l + s - 1) 1 ≫
            ((eqToIso (congrArg (fundObj hq' n)
                (show k - s + 1 - 1 = k - s - 1 + 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l + s - 1 + 1 = l + s + 1 - 1 by omega))).hom)) +
          quantumInteger q (((k - s : ℕ) : ℤ) - ((l + s : ℕ) : ℤ)) •
            ((eqToIso (congrArg (fundObj hq' n) (show k - s = k - s - 1 + 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n) (show l + s = l + s + 1 - 1 by omega))).hom) := by
        have h := congrArg (· ≫
          ((eqToIso (congrArg (fundObj hq' n) (show k - s = k - s - 1 + 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n) (show l + s = l + s + 1 - 1 by omega))).hom)) h11
        have hls1 : 1 ≤ l + s := by omega
        simp only [hls1, ↓reduceDIte, Category.assoc, eqToIso_tensor_comp, Preadditive.add_comp,
          Linear.smul_comp, Category.id_comp] at h
        have hL : ((eqToIso (congrArg (fundObj hq' n)
              (show k - s - 1 + 1 = k - s - 1 + 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n)
              (show l + s + 1 - 1 = l + s + 1 - 1 by omega))).hom) = 𝟙 _ := by
          simp only [eqToIso_refl, Iso.refl_hom, MonoidalCategory.id_tensorHom_id]
        rw [hL, Category.comp_id] at h
        exact h
      rw [← Category.assoc (repLadderE hq' n (k - s) (l + s) 1), h11', Preadditive.add_comp,
        Preadditive.comp_add]
      -- Apply IH to `repLadderE k l s ≫ repLadderF (k - s) (l + s) 1`!
      rw [← Category.assoc (repLadderE hq' n k l s), ← Category.assoc (repLadderE hq' n k l s),
        ih (by omega) (by omega)]
      simp only [hs_pos, ↓reduceDIte, Preadditive.add_comp, Linear.smul_comp, Linear.comp_smul,
        Category.assoc, eqToIso_tensor_comp]
      rw [smul_add]
      have hterm1 :
          (if hl : 1 ≤ l then
            repLadderF hq' n k l 1 ≫
              repLadderE hq' n (k + 1) (l - 1) s ≫
              ((eqToIso (congrArg (fundObj hq' n) (show k + 1 - s = k - s + 1 by omega))).hom ⊗ₘ
                (eqToIso (congrArg (fundObj hq' n) (show l - 1 + s = l + s - 1 by omega))).hom)
          else 0) ≫
          repLadderE hq' n (k - s + 1) (l + s - 1) 1 ≫
          ((eqToIso (congrArg (fundObj hq' n)
              (show k - s + 1 - 1 = k - (s + 1) + 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n)
              (show l + s - 1 + 1 = l + (s + 1) - 1 by omega))).hom) =
          quantumInteger q ((s + 1 : ℕ) : ℤ) •
            (if hl : 1 ≤ l then
              repLadderF hq' n k l 1 ≫
                repLadderE hq' n (k + 1) (l - 1) (s + 1) ≫
                ((eqToIso (congrArg (fundObj hq' n)
                    (show k + 1 - (s + 1) = k - (s + 1) + 1 by omega))).hom ⊗ₘ
                  (eqToIso (congrArg (fundObj hq' n)
                    (show l - 1 + (s + 1) = l + (s + 1) - 1 by omega))).hom)
            else 0) := by
        by_cases hl : 1 ≤ l
        · simp only [hl, ↓reduceDIte, Category.assoc]
          rw [reassoc_of% (repLadderE_eqToIso hq' (a := k + 1 - s) (b := k - s + 1)
            (c := l - 1 + s) (d := l + s - 1) (by omega) (by omega)), eqToIso_tensor_comp]
          have hstep := congrArg (repLadderF hq' n k l 1 ≫ · ≫
            ((eqToIso (congrArg (fundObj hq' n)
                (show k + 1 - (s + 1) = k - (s + 1) + 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l - 1 + (s + 1) = l + (s + 1) - 1 by omega))).hom))
            (repLadderE_comp_one hq n (k + 1) (l - 1) s)
          simp only [Category.assoc, eqToIso_tensor_comp, Linear.smul_comp,
            Linear.comp_smul] at hstep
          exact hstep
        · simp only [hl, ↓reduceDIte, Limits.zero_comp, smul_zero]
      have hterm2 :
          repLadderE hq' n k l (s - 1) ≫
            ((eqToIso (congrArg (fundObj hq' n) (show k - (s - 1) = k - s + 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n) (show l + (s - 1) = l + s - 1 by omega))).hom) ≫
            repLadderE hq' n (k - s + 1) (l + s - 1) 1 ≫
            ((eqToIso (congrArg (fundObj hq' n)
                (show k - s + 1 - 1 = k - (s + 1) + 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l + s - 1 + 1 = l + (s + 1) - 1 by omega))).hom) =
          quantumInteger q (s : ℤ) •
            (repLadderE hq' n k l s ≫
              ((eqToIso (congrArg (fundObj hq' n) (show k - s = k - (s + 1) + 1 by omega))).hom ⊗ₘ
                (eqToIso (congrArg (fundObj hq' n)
                  (show l + s = l + (s + 1) - 1 by omega))).hom)) := by
        obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
        -- Reduce `(s' + 1) - 1` to `s'` in `repLadderE` and the `eqToIso` indices.
        change repLadderE hq' n k l s' ≫
            ((eqToIso (congrArg (fundObj hq' n) (show k - s' = k - (s' + 1) + 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l + s' = l + (s' + 1) - 1 by omega))).hom) ≫
            repLadderE hq' n (k - (s' + 1) + 1) (l + (s' + 1) - 1) 1 ≫
            ((eqToIso (congrArg (fundObj hq' n)
                (show k - (s' + 1) + 1 - 1 = k - (s' + 1 + 1) + 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l + (s' + 1) - 1 + 1 = l + (s' + 1 + 1) - 1 by omega))).hom) = _
        rw [← Category.assoc ((eqToIso _).hom ⊗ₘ _),
          repLadderE_eqToIso hq' (a := k - s') (b := k - (s' + 1) + 1)
            (c := l + s') (d := l + (s' + 1) - 1) (by omega) (by omega),
          Category.assoc, eqToIso_tensor_comp]
        have hstep := congrArg (· ≫
          ((eqToIso (congrArg (fundObj hq' n)
              (show k - (s' + 1) = k - (s' + 1 + 1) + 1 by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n)
              (show l + (s' + 1) = l + (s' + 1 + 1) - 1 by omega))).hom))
          (repLadderE_comp_one hq n k l s')
        simp only [Category.assoc, eqToIso_tensor_comp, Linear.smul_comp] at hstep
        exact hstep
      rw [hterm1, hterm2, smul_smul, add_assoc]
      congr 1
      simp only [Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceDIte]
      -- Reduce `(s + 1) - 1` to `s` on the RHS `repLadderE` term.
      change _ = quantumInteger q ((s + 1 : ℕ) : ℤ) •
        (quantumInteger q ((k : ℤ) - l + 1 - ((s + 1 : ℕ) : ℤ)) •
          (repLadderE hq' n k l s ≫
            ((eqToIso (congrArg (fundObj hq' n)
                (show k - s = k - (s + 1) + 1 by omega))).hom ⊗ₘ
              (eqToIso (congrArg (fundObj hq' n)
                (show l + s = l + (s + 1) - 1 by omega))).hom)))
      rw [← add_smul, smul_smul]
      congr 1
      have hqi := quantumInteger_switch_step hq' ((k : ℤ) - l) s
      have hsub1 : ((k - s : ℕ) : ℤ) - ((l + s : ℕ) : ℤ) = ((k : ℤ) - l) - 2 * s := by omega
      have hsub2 : (k : ℤ) - l + 1 - ((s + 1 : ℕ) : ℤ) = ((k : ℤ) - l) - s := by push_cast; ring
      rw [hsub1, hsub2, hqi]

/-- Helper: the `t`-th standard summand `F^{(r - t)} ≫ E^{(s - t)}` (adjusted by `eqToIso`)
appearing on the RHS of `repLadder_switch_FE`. -/
private def repLadderSwitchTerm (hq : q - q⁻¹ ≠ 0) (n k l r s t : ℕ)
    (hs : s ≤ k) (hr : r ≤ l + s) :
    fundObj hq n k ⊗ fundObj hq n l ⟶
      fundObj hq n (k - s + r) ⊗ fundObj hq n (l + s - r) :=
  if ht : t ≤ min r s ∧ r - t ≤ l then
    repLadderF hq n k l (r - t) ≫
      repLadderE hq n (k + (r - t)) (l - (r - t)) (s - t) ≫
      ((eqToIso (congrArg (fundObj hq n)
          (by omega : k + (r - t) - (s - t) = k - s + r))).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq n)
          (by omega : l - (r - t) + (s - t) = l + s - r))).hom)
  else 0

/-- Helper: right-composing a single `repLadderSwitchTerm` at `(r, s, t)` with `F^{(1)}` splits it
into a `t`-term and a `(t + 1)`-term at `(r + 1, s)`. -/
private theorem repLadderSwitchTerm_comp_F_one (hq : IsGenericQuantumParameter q)
    (n k l r s t : ℕ) (hs : s ≤ k) (hr1 : r + 1 ≤ l + s) (ht_le : t ≤ min r s) :
    repLadderSwitchTerm hq.sub_inv_ne_zero n k l r s t hs (by omega) ≫
      repLadderF hq.sub_inv_ne_zero n (k - s + r) (l + s - r) 1 ≫
      ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
          (show k - s + r + 1 = k - s + (r + 1) by omega))).hom ⊗ₘ
        (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
          (show l + s - r - 1 = l + s - (r + 1) by omega))).hom) =
    quantumInteger q ((r + 1 : ℕ) - (t : ℤ)) •
      repLadderSwitchTerm hq.sub_inv_ne_zero n k l (r + 1) s t hs hr1 +
    quantumInteger q (((k : ℤ) - l + r - s) + r + 1 - t) •
      repLadderSwitchTerm hq.sub_inv_ne_zero n k l (r + 1) s (t + 1) hs hr1 := by
  let hq' := hq.sub_inv_ne_zero
  by_cases hrl : r - t ≤ l
  · have ht : t ≤ min r s ∧ r - t ≤ l := ⟨ht_le, hrl⟩
    rw [repLadderSwitchTerm]
    simp only [ht.left, ht.right, and_self, ↓reduceDIte, Category.assoc]
    rw [reassoc_of% (repLadderF_eqToIso hq' (a := k + (r - t) - (s - t)) (b := k - s + r)
      (c := l - (r - t) + (s - t)) (d := l + s - r) (by omega) (by omega)),
      eqToIso_tensor_comp]
    rw [← Category.assoc (repLadderE hq' n (k + (r - t)) (l - (r - t)) (s - t)),
      repLadder_switch_one_s hq n (k + (r - t)) (l - (r - t)) (s - t) (by omega) (by omega),
      Preadditive.add_comp, Preadditive.comp_add]
    congr 1
    · -- `t` term (`F^{(r - t)} ≫ F^{(1)} = [r + 1 - t] F^{(r + 1 - t)}`)
      by_cases hl1 : 1 ≤ l - (r - t)
      · have ht' : t ≤ min (r + 1) s ∧ r + 1 - t ≤ l := by omega
        simp only [hl1, ↓reduceDIte, repLadderSwitchTerm, ht'.left, ht'.right, and_self,
          Category.assoc, eqToIso_tensor_comp]
        have hFcomp' :
            repLadderF hq' n k l (r - t) ≫ repLadderF hq' n (k + (r - t)) (l - (r - t)) 1 ≫
              ((eqToIso (congrArg (fundObj hq' n)
                  (show k + (r - t) + 1 = k + (r + 1 - t) by omega))).hom ⊗ₘ
                (eqToIso (congrArg (fundObj hq' n)
                  (show l - (r - t) - 1 = l - (r + 1 - t) by omega))).hom) =
            quantumInteger q ((r + 1 - t : ℕ) : ℤ) • repLadderF hq' n k l (r + 1 - t) := by
          have hnat : ∀ (a b : ℕ) (hab : a = b)
              (h1 : k + (r - t) + 1 = k + a) (h2 : l - (r - t) - 1 = l - a),
              repLadderF hq' n k l (r - t) ≫ repLadderF hq' n (k + (r - t)) (l - (r - t)) 1 ≫
                ((eqToIso (congrArg (fundObj hq' n) h1)).hom ⊗ₘ
                  (eqToIso (congrArg (fundObj hq' n) h2)).hom) =
              quantumInteger q (a : ℤ) • repLadderF hq' n k l a →
              repLadderF hq' n k l (r - t) ≫ repLadderF hq' n (k + (r - t)) (l - (r - t)) 1 ≫
                ((eqToIso (congrArg (fundObj hq' n) (hab ▸ h1))).hom ⊗ₘ
                  (eqToIso (congrArg (fundObj hq' n) (hab ▸ h2))).hom) =
              quantumInteger q (b : ℤ) • repLadderF hq' n k l b := by
            intro a b hab h1 h2; subst hab; exact id
          exact hnat (r - t + 1) (r + 1 - t) (by omega) (by omega) (by omega)
            (repLadderF_comp_one hq n k l (r - t))
        have hstep := congrArg (· ≫
          repLadderE hq' n (k + (r + 1 - t)) (l - (r + 1 - t)) (s - t) ≫
          ((eqToIso (congrArg (fundObj hq' n)
              (show k + (r + 1 - t) - (s - t) = k - s + (r + 1) by omega))).hom ⊗ₘ
            (eqToIso (congrArg (fundObj hq' n)
              (show l - (r + 1 - t) + (s - t) = l + s - (r + 1) by omega))).hom)) hFcomp'
        simp only [Category.assoc, Linear.smul_comp] at hstep
        rw [reassoc_of% (repLadderE_eqToIso hq' (a := k + (r - t) + 1) (b := k + (r + 1 - t))
          (c := l - (r - t) - 1) (d := l - (r + 1 - t)) (by omega) (by omega)),
          eqToIso_tensor_comp] at hstep
        rw [hstep]
        congr 1; congr 1; omega
      · have hnot : ¬ (t ≤ min (r + 1) s ∧ r + 1 - t ≤ l) := by omega
        simp only [hl1, ↓reduceDIte, repLadderSwitchTerm, hnot, Limits.zero_comp, Limits.comp_zero,
          smul_zero]
    · -- `t + 1` term (`E^{(s - t - 1)}`)
      by_cases hs1 : 1 ≤ s - t
      · have ht' : t + 1 ≤ min (r + 1) s ∧ r + 1 - (t + 1) ≤ l := by omega
        simp only [hs1, ↓reduceDIte, repLadderSwitchTerm, ht'.left, ht'.right, and_self,
          Linear.smul_comp, Linear.comp_smul, Category.assoc, eqToIso_tensor_comp]
        have he1 : r + 1 - (t + 1) = r - t := by omega
        have he2 : s - (t + 1) = s - t - 1 := by omega
        congr 1
        · congr 1; omega
        · have hnat : ∀ (a b c d : ℕ) (hab : a = b) (hcd : c = d)
              (h1 : k + a - c = k - s + (r + 1)) (h2 : l - a + c = l + s - (r + 1)),
              repLadderF hq' n k l a ≫ repLadderE hq' n (k + a) (l - a) c ≫
                ((eqToIso (congrArg (fundObj hq' n) h1)).hom ⊗ₘ
                  (eqToIso (congrArg (fundObj hq' n) h2)).hom) =
              repLadderF hq' n k l b ≫ repLadderE hq' n (k + b) (l - b) d ≫
                ((eqToIso (congrArg (fundObj hq' n) (hab ▸ hcd ▸ h1))).hom ⊗ₘ
                  (eqToIso (congrArg (fundObj hq' n) (hab ▸ hcd ▸ h2))).hom) := by
            intro a b c d hab hcd h1 h2; subst hab hcd; rfl
          exact hnat (r - t) (r + 1 - (t + 1)) (s - t - 1) (s - (t + 1)) he1.symm he2.symm
            (by omega) (by omega)
      · have hnot : ¬ (t + 1 ≤ min (r + 1) s ∧ r + 1 - (t + 1) ≤ l) := by omega
        simp only [hs1, ↓reduceDIte, repLadderSwitchTerm, hnot, Limits.zero_comp, Limits.comp_zero,
          smul_zero]
  · have hnot1 : ¬ (t ≤ min r s ∧ r - t ≤ l) := fun h ↦ hrl h.right
    have hnot2 : ¬ (t ≤ min (r + 1) s ∧ r + 1 - t ≤ l) := by omega
    have hnot3 : ¬ (t + 1 ≤ min (r + 1) s ∧ r + 1 - (t + 1) ≤ l) := by omega
    simp only [repLadderSwitchTerm, hnot1, hnot2, hnot3, ↓reduceDIte, Limits.zero_comp, smul_zero,
      add_zero]

/-- Helper: reindexing and quantum-binomial combination step for Lusztig induction on `r` in
`repLadder_switch_FE`. -/
private theorem qBinom_switch_sum_step {V : Type*} [AddCommGroup V] [Module K V]
    (hq : IsGenericQuantumParameter q) (M : ℤ) (r s : ℕ) (term : ℕ → V)
    (hterm : ¬ (r + 1 ≤ s) → term (s + 1) = 0) :
    (∑ t ∈ range (min r s + 1),
      (qBinom q M t * quantumInteger q ((r + 1 : ℕ) - (t : ℤ))) • term t) +
    (∑ t ∈ range (min r s + 1),
      (qBinom q M t * quantumInteger q (M + r + 1 - t)) • term (t + 1)) =
    ∑ j ∈ range (min (r + 1) s + 1),
      (quantumInteger q ((r + 1 : ℕ) : ℤ) * qBinom q (M + 1) j) • term j := by
  have hsum1 :
      (∑ t ∈ range (min r s + 1),
        (qBinom q M t * quantumInteger q ((r + 1 : ℕ) - (t : ℤ))) • term t) =
      ∑ j ∈ range (min (r + 1) s + 1),
        (qBinom q M j * quantumInteger q ((r + 1 : ℕ) - (j : ℤ))) • term j := by
    by_cases hle : r + 1 ≤ s
    · have hm1 : min r s = r := Nat.min_eq_left (by omega)
      have hm2 : min (r + 1) s = r + 1 := Nat.min_eq_left hle
      rw [hm1, hm2]
      symm
      rw [sum_range_succ, sub_self, quantumInteger_zero, mul_zero, zero_smul, add_zero]
    · have hm : min (r + 1) s = min r s := by omega
      rw [hm]
  have hsum2 :
      (∑ t ∈ range (min r s + 1),
        (qBinom q M t * quantumInteger q (M + r + 1 - t)) • term (t + 1)) =
      ∑ j ∈ range (min (r + 1) s + 1),
        if 1 ≤ j then
          (qBinom q M (j - 1) * quantumInteger q (M + r + 2 - j)) • term j
        else 0 := by
    have h0 : ¬ (1 ≤ 0) := by omega
    symm
    rw [sum_range_succ']
    simp only [h0, ↓reduceIte, add_zero, Nat.succ_le_succ_iff, Nat.zero_le, Nat.add_sub_cancel]
    symm
    by_cases hle : r + 1 ≤ s
    · have hm1 : min r s = r := Nat.min_eq_left (by omega)
      have hm2 : min (r + 1) s = r + 1 := Nat.min_eq_left hle
      rw [hm1, hm2]
      refine sum_congr rfl fun t _ ↦ ?_
      congr 1; congr 1; congr 1; push_cast; ring
    · have hm1 : min r s = s := Nat.min_eq_right (by omega)
      have hm2 : min (r + 1) s = s := Nat.min_eq_right (by omega)
      rw [hm1, hm2, sum_range_succ, hterm hle, smul_zero, add_zero]
      refine sum_congr rfl fun t _ ↦ ?_
      congr 1; congr 1; congr 1; push_cast; ring
  rw [hsum1, hsum2, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 1 ≤ j
  · simp only [hj, ↓reduceIte, ← add_smul, qBinom_switch_step hq M r j hj]
  · have hj0 : j = 0 := by omega
    subst hj0
    have h0 : ¬ (1 ≤ 0) := by omega
    simp only [h0, ↓reduceIte, add_zero, qBinom_zero_right, one_mul,
      Nat.cast_zero, sub_zero, mul_one]

/-- Helper: rewriting the conditional scaled summand in `repLadder_switch_FE` in terms of
`repLadderSwitchTerm`. -/
private theorem repLadderSwitchSummand_eq (hq : q - q⁻¹ ≠ 0) (n k l r s t : ℕ)
    (hs : s ≤ k) (hr : r ≤ l + s) (c : K) :
    (if ht : t ≤ min r s ∧ r - t ≤ l then
      c • (repLadderF hq n k l (r - t) ≫
        repLadderE hq n (k + (r - t)) (l - (r - t)) (s - t) ≫
        ((eqToIso (congrArg (fundObj hq n)
            (by omega : k + (r - t) - (s - t) = k - s + r))).hom ⊗ₘ
          (eqToIso (congrArg (fundObj hq n)
            (by omega : l - (r - t) + (s - t) = l + s - r))).hom))
    else 0) =
    c • repLadderSwitchTerm hq n k l r s t hs hr := by
  rw [repLadderSwitchTerm]
  split_ifs <;> simp only [smul_zero]

/-- **Square switch Eq. (2.10) (`eq:commutation`)** directly on `fundObj`, by induction on `r`. -/
theorem repLadder_switch_FE (hq : IsGenericQuantumParameter q) (n k l : ℕ) :
    ∀ (r s : ℕ) (hs : s ≤ k) (hr : r ≤ l + s),
    repLadderE hq.sub_inv_ne_zero n k l s ≫ repLadderF hq.sub_inv_ne_zero n (k - s) (l + s) r =
      ∑ t ∈ range (min r s + 1),
        if ht : t ≤ min r s ∧ r - t ≤ l then
          qBinom q ((k : ℤ) - l + r - s) t •
            (repLadderF hq.sub_inv_ne_zero n k l (r - t) ≫
              repLadderE hq.sub_inv_ne_zero n (k + (r - t)) (l - (r - t)) (s - t) ≫
              ((eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                  (by omega : k + (r - t) - (s - t) = k - s + r))).hom ⊗ₘ
                (eqToIso (congrArg (fundObj hq.sub_inv_ne_zero n)
                  (by omega : l - (r - t) + (s - t) = l + s - r))).hom))
        else 0 := by
  intro r
  induction r with
  | zero =>
    intro s hs _
    simp only [Nat.zero_min, Nat.zero_add, range_one, sum_singleton, le_refl, Nat.sub_zero,
      Nat.zero_le, and_self, ↓reduceDIte, qBinom_zero_right, one_smul, repLadderF_zero,
      Category.id_comp, Category.comp_id, eqToIso_refl, Iso.refl_hom,
      MonoidalCategory.id_tensorHom_id, Nat.add_zero]
  | succ r ih =>
    intro s hs hr1
    let hq' := hq.sub_inv_ne_zero
    have hqi_ne : quantumInteger q ((r + 1 : ℕ) : ℤ) ≠ 0 :=
      quantumInteger_ne_zero hq (by omega)
    apply smul_right_injective _ hqi_ne
    dsimp only
    have hFr := (repLadderF_comp_one hq n (k - s) (l + s) r).symm
    rw [← Linear.comp_smul, hFr, ← Category.assoc (repLadderE hq' n k l s),
      ih s hs (by omega), Preadditive.sum_comp, smul_sum]
    trans (∑ t ∈ range (min r s + 1),
        ((qBinom q ((k : ℤ) - l + r - s) t * quantumInteger q ((r + 1 : ℕ) - (t : ℤ))) •
          repLadderSwitchTerm hq' n k l (r + 1) s t hs hr1 +
        (qBinom q ((k : ℤ) - l + r - s) t *
            quantumInteger q (((k : ℤ) - l + r - s) + r + 1 - t)) •
          repLadderSwitchTerm hq' n k l (r + 1) s (t + 1) hs hr1))
    · refine sum_congr rfl fun t ht_mem ↦ ?_
      have ht_le : t ≤ min r s := Nat.lt_succ_iff.mp (mem_range.mp ht_mem)
      rw [repLadderSwitchSummand_eq hq' n k l r s t hs (by omega), Linear.smul_comp,
        repLadderSwitchTerm_comp_F_one hq n k l r s t hs hr1 ht_le,
        smul_add, smul_smul, smul_smul]
    · rw [sum_add_distrib, qBinom_switch_sum_step hq ((k : ℤ) - l + r - s) r s
        (fun j ↦ repLadderSwitchTerm hq' n k l (r + 1) s j hs hr1) (fun hle ↦ by
          have hnot : ¬ (s + 1 ≤ min (r + 1) s ∧ r + 1 - (s + 1) ≤ l) := by omega
          simp only [repLadderSwitchTerm, hnot, ↓reduceDIte])]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [repLadderSwitchSummand_eq hq' n k l (r + 1) s j hs hr1, smul_smul]
      congr 1; congr 1; congr 1; push_cast; ring

end SquareSwitch

end Papers.arxiv_1210_6437

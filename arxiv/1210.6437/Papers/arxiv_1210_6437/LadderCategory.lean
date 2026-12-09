/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.LadderCategoryDef

import Mathlib.Tactic.Abel

/-!
# Equivalence $\mathrm{Lad}_m^n / \text{(5.1)–(5.5)} \simeq \dot{U}^n(\mathfrak{gl}_m)$

Completes the proof of **Proposition 5.1.2 (`prop:LaddertoU`)** from §5.1 of
Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):
constructs the inverse functor `dotNBoundedToLadderQuot` via `ZeroAdjoin`, establishes the
equivalence `ladderQuotEquivDotNBounded : LadderQuot K q m n ≌ DotUqGlNBounded K q m n`,
and deduces fullness (`ladderToDotNBounded_full`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset

namespace Papers.arxiv_1210_6437

universe u

section LadderCatSection

private def dotToZeroObj (K : Type u) [Field K] (q : K) (m n : ℕ) (k : GlWeight m) :
    ZeroAdjoin (LadderQuot K q m n) :=
  if hk : IsNBounded n k then ZeroAdjoin.of ((toLadderQuot K q m n).obj (LadderCat.ofWeight k hk))
  else ZeroAdjoin.zeroObj

private theorem dotToZeroObj_of {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k : GlWeight m} (hk : IsNBounded n k) :
    dotToZeroObj K q m n k =
      ZeroAdjoin.of ((toLadderQuot K q m n).obj (LadderCat.ofWeight k hk)) :=
  dite_eq_left_of_eq_true (eq_true hk)

private theorem dotToZeroObj_none {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k : GlWeight m} (hk : ¬ IsNBounded n k) :
    dotToZeroObj K q m n k = ZeroAdjoin.zeroObj :=
  dite_eq_right_of_eq_false (eq_false hk)

private def dotToZeroLadderQuotData (K : Type u) [Field K] (q : K) (m n : ℕ) :
    FreeDotUqGl.LiftData K m (ZeroAdjoin (LadderQuot K q m n)) where
  obj k := dotToZeroObj K q m n k
  mapE i r k :=
    if hk : IsNBounded n k then
      if hl : IsNBounded n (k + r • simpleRoot i) then
        eqToHom (dotToZeroObj_of hk) ≫
        ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (LadderCat.rungF i r k hk hl)) ≫
        eqToHom (dotToZeroObj_of hl).symm
      else 0
    else 0
  mapF i r k :=
    if hk : IsNBounded n k then
      if hl : IsNBounded n (k - r • simpleRoot i) then
        eqToHom (dotToZeroObj_of hk) ≫
        ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (LadderCat.rungE i r k hk hl)) ≫
        eqToHom (dotToZeroObj_of hl).symm
      else 0
    else 0

private theorem dotToZeroLadderQuot_eqToHom {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k l : GlWeight m} (h : k = l) (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
        (eqToHom (congrArg FreeDotUqGl.ofWeight h)) =
      eqToHom (dotToZeroObj_of hk) ≫
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (eqToHom (ladder_ofWeight_eq h hk hl))) ≫
      eqToHom (dotToZeroObj_of hl).symm := by
  subst h
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, ZeroAdjoin.ofHom_id, Category.id_comp,
    eqToHom_trans]; rfl

private theorem dotToZero_mapE_conj {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    eqToHom (dotToZeroObj_of hk).symm ≫ (dotToZeroLadderQuotData K q m n).mapE i r k ≫
      eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (LadderCat.rungF i r k hk hl)) := by
  dsimp only [dotToZeroLadderQuotData]
  rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hl)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem dotToZero_mapF_conj {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    eqToHom (dotToZeroObj_of hk).symm ≫ (dotToZeroLadderQuotData K q m n).mapF i r k ≫
      eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (LadderCat.rungE i r k hk hl)) := by
  dsimp only [dotToZeroLadderQuotData]
  rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_left_of_eq_true (eq_true hl)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem dotToZero_mapE_zero {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hl : ¬ IsNBounded n (k + r • simpleRoot i)) :
    (dotToZeroLadderQuotData K q m n).mapE i r k = 0 := by
  dsimp only [dotToZeroLadderQuotData]; by_cases hk : IsNBounded n k
  · rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_right_of_eq_false (eq_false hl)]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false hk)]; rfl

private theorem dotToZero_mapF_zero {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) (hl : ¬ IsNBounded n (k - r • simpleRoot i)) :
    (dotToZeroLadderQuotData K q m n).mapF i r k = 0 := by
  dsimp only [dotToZeroLadderQuotData]; by_cases hk : IsNBounded n k
  · rw [dite_eq_left_of_eq_true (eq_true hk), dite_eq_right_of_eq_false (eq_false hl)]; rfl
  · rw [dite_eq_right_of_eq_false (eq_false hk)]; rfl

private theorem dotToZero_if_comp {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k mid l : GlWeight m} {hk : IsNBounded n k} {hl : IsNBounded n l}
    (fD : dotToZeroObj K q m n k ⟶ dotToZeroObj K q m n mid)
    (gD : dotToZeroObj K q m n mid ⟶ dotToZeroObj K q m n l)
    (fL : ∀ hmid : IsNBounded n mid, LadderCat.ofWeight k hk ⟶ LadderCat.ofWeight mid hmid)
    (gL : ∀ hmid : IsNBounded n mid, LadderCat.ofWeight mid hmid ⟶ LadderCat.ofWeight l hl)
    (hf : ∀ hmid, eqToHom (dotToZeroObj_of hk).symm ≫ fD ≫ eqToHom (dotToZeroObj_of hmid) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (fL hmid)))
    (hg : ∀ hmid, eqToHom (dotToZeroObj_of hmid).symm ≫ gD ≫ eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (gL hmid)))
    (hf0 : ¬ IsNBounded n mid → fD = 0) :
    eqToHom (dotToZeroObj_of hk).symm ≫ (fD ≫ gD) ≫ eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map
        (if hmid : IsNBounded n mid then fL hmid ≫ gL hmid else 0)) := by
  by_cases hmid : IsNBounded n mid
  · rw [dite_eq_left_of_eq_true (eq_true hmid), Functor.map_comp, ZeroAdjoin.ofHom_comp,
      ← hf hmid, ← hg hmid]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · rw [dite_eq_right_of_eq_false (eq_false hmid), Functor.map_zero, ZeroAdjoin.ofHom_zero,
      hf0 hmid]
    simp only [Limits.zero_comp, Limits.comp_zero]

private theorem dotToZero_if_comp_eq {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k mid l l' : GlWeight m} {hk : IsNBounded n k} {hl' : IsNBounded n l'} (heq : l = l')
    (fD : dotToZeroObj K q m n k ⟶ dotToZeroObj K q m n mid)
    (gD : dotToZeroObj K q m n mid ⟶ dotToZeroObj K q m n l)
    (fL : ∀ hmid : IsNBounded n mid, LadderCat.ofWeight k hk ⟶ LadderCat.ofWeight mid hmid)
    (gL : ∀ hmid : IsNBounded n mid,
      LadderCat.ofWeight mid hmid ⟶ LadderCat.ofWeight l (by rwa [heq]))
    (hf : ∀ hmid, eqToHom (dotToZeroObj_of hk).symm ≫ fD ≫ eqToHom (dotToZeroObj_of hmid) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (fL hmid)))
    (hg : ∀ hmid,
      eqToHom (dotToZeroObj_of hmid).symm ≫ gD ≫ eqToHom (dotToZeroObj_of (by rwa [heq])) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (gL hmid)))
    (hf0 : ¬ IsNBounded n mid → fD = 0) :
    eqToHom (dotToZeroObj_of hk).symm ≫
      (fD ≫ gD ≫ (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
        (eqToHom (congrArg FreeDotUqGl.ofWeight heq))) ≫
      eqToHom (dotToZeroObj_of hl') =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map
        (if hmid : IsNBounded n mid then
          fL hmid ≫ gL hmid ≫ eqToHom (ladder_ofWeight_eq heq (by rwa [heq]) hl')
        else 0)) := by
  have hl : IsNBounded n l := by rwa [heq]
  by_cases hmid : IsNBounded n mid
  · rw [dite_eq_left_of_eq_true (eq_true hmid), Functor.map_comp, Functor.map_comp,
      ZeroAdjoin.ofHom_comp, ZeroAdjoin.ofHom_comp, dotToZeroLadderQuot_eqToHom heq hl hl',
      ← hf hmid, ← hg hmid]
    dsimp only [FreeDotUqGl.lift, FreeDotUqGl.ofWeight, dotToZeroLadderQuotData]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  · rw [dite_eq_right_of_eq_false (eq_false hmid), Functor.map_zero, ZeroAdjoin.ofHom_zero,
      hf0 hmid]
    simp only [Limits.zero_comp, Limits.comp_zero]

private theorem zeroAdjoin_conj_sub {C : Type*} [Category* C] [Preadditive C]
    {X Y : ZeroAdjoin C} {X' Y' : C} (hX : X = ZeroAdjoin.of X') (hY : Y = ZeroAdjoin.of Y')
    {f g : X ⟶ Y}
    (h : eqToHom hX.symm ≫ f ≫ eqToHom hY = eqToHom hX.symm ≫ g ≫ eqToHom hY) :
    f - g = 0 :=
  ZeroAdjoin.eq_zero_of_conj hX hY (by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, sub_eq_zero]; exact h)

private theorem zeroAdjoin_conj_add {C : Type*} [Category* C] [Preadditive C]
    {X Y : ZeroAdjoin C} {X' Y' : C} (hX : X = ZeroAdjoin.of X') (hY : Y = ZeroAdjoin.of Y')
    (f g : X ⟶ Y) :
    eqToHom hX.symm ≫ (f + g) ≫ eqToHom hY =
      (eqToHom hX.symm ≫ f ≫ eqToHom hY) + (eqToHom hX.symm ≫ g ≫ eqToHom hY) := by
  rw [Preadditive.add_comp, Preadditive.comp_add]

private theorem dotToZero_if_comp3 {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k m1 m2 l : GlWeight m} {hk : IsNBounded n k} {hl : IsNBounded n l}
    (fD : dotToZeroObj K q m n k ⟶ dotToZeroObj K q m n m1)
    (gD : dotToZeroObj K q m n m1 ⟶ dotToZeroObj K q m n m2)
    (hD : dotToZeroObj K q m n m2 ⟶ dotToZeroObj K q m n l)
    (fL : ∀ hm1 : IsNBounded n m1, LadderCat.ofWeight k hk ⟶ LadderCat.ofWeight m1 hm1)
    (gL : ∀ (hm1 : IsNBounded n m1) (hm2 : IsNBounded n m2),
      LadderCat.ofWeight m1 hm1 ⟶ LadderCat.ofWeight m2 hm2)
    (hL : ∀ hm2 : IsNBounded n m2, LadderCat.ofWeight m2 hm2 ⟶ LadderCat.ofWeight l hl)
    (hf : ∀ hm1, eqToHom (dotToZeroObj_of hk).symm ≫ fD ≫ eqToHom (dotToZeroObj_of hm1) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (fL hm1)))
    (hg : ∀ hm1 hm2, eqToHom (dotToZeroObj_of hm1).symm ≫ gD ≫ eqToHom (dotToZeroObj_of hm2) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (gL hm1 hm2)))
    (hh : ∀ hm2, eqToHom (dotToZeroObj_of hm2).symm ≫ hD ≫ eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map (hL hm2)))
    (hf0 : ¬ IsNBounded n m1 → fD = 0) (hg0 : ¬ IsNBounded n m2 → gD = 0) :
    eqToHom (dotToZeroObj_of hk).symm ≫ (fD ≫ gD ≫ hD) ≫ eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map
        (if h1 : IsNBounded n m1 ∧ IsNBounded n m2 then
          fL h1.left ≫ gL h1.left h1.right ≫ hL h1.right
        else 0)) := by
  by_cases h1 : IsNBounded n m1 ∧ IsNBounded n m2
  · rw [dite_eq_left_of_eq_true (eq_true h1), Functor.map_comp, Functor.map_comp,
      ZeroAdjoin.ofHom_comp, ZeroAdjoin.ofHom_comp, ← hf h1.left, ← hg h1.left h1.right,
      ← hh h1.right]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · rw [dite_eq_right_of_eq_false (eq_false h1), Functor.map_zero, ZeroAdjoin.ofHom_zero]
    by_cases h1a : IsNBounded n m1
    · rw [hg0 (fun h ↦ h1 ⟨h1a, h⟩)]; simp only [Limits.zero_comp, Limits.comp_zero]
    · rw [hf0 h1a]; simp only [Limits.zero_comp, Limits.comp_zero]

private theorem zeroAdjoin_conj_sum {C : Type*} [Category* C] [Preadditive C]
    {X Y : ZeroAdjoin C} {X' Y' : C} (hX : X = ZeroAdjoin.of X') (hY : Y = ZeroAdjoin.of Y')
    {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    eqToHom hX.symm ≫ (∑ t ∈ s, f t) ≫ eqToHom hY =
      ∑ t ∈ s, eqToHom hX.symm ≫ f t ≫ eqToHom hY := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum]

private theorem zeroAdjoin_conj_smul {K : Type*} [Semiring K] {C : Type*} [Category* C]
    [Preadditive C] [Linear K C]
    {X Y : ZeroAdjoin C} {X' Y' : C} (hX : X = ZeroAdjoin.of X') (hY : Y = ZeroAdjoin.of Y')
    (c : K) (f : X ⟶ Y) :
    eqToHom hX.symm ≫ (c • f) ≫ eqToHom hY = c • (eqToHom hX.symm ≫ f ≫ eqToHom hY) := by
  rw [Linear.smul_comp, Linear.comp_smul]

private theorem dotToZero_comp_eq {K : Type u} [Field K] {q : K} {m n : ℕ}
    {k l l' : GlWeight m} (hk : IsNBounded n k) (hl : IsNBounded n l) (hl' : IsNBounded n l')
    (heq : l = l') (fD : dotToZeroObj K q m n k ⟶ dotToZeroObj K q m n l)
    (fL : LadderCat.ofWeight k hk ⟶ LadderCat.ofWeight l hl)
    (hf : eqToHom (dotToZeroObj_of hk).symm ≫ fD ≫ eqToHom (dotToZeroObj_of hl) =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map fL)) :
    eqToHom (dotToZeroObj_of hk).symm ≫
      (fD ≫ (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
        (eqToHom (congrArg FreeDotUqGl.ofWeight heq))) ≫
      eqToHom (dotToZeroObj_of hl') =
      ZeroAdjoin.ofHom ((toLadderQuot K q m n).map
        (fL ≫ eqToHom (ladder_ofWeight_eq heq hl hl'))) := by
  rw [Functor.map_comp, ZeroAdjoin.ofHom_comp, dotToZeroLadderQuot_eqToHom heq hl hl', ← hf]
  dsimp only [FreeDotUqGl.lift, FreeDotUqGl.ofWeight, dotToZeroLadderQuotData]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

private theorem dotToZero_vanishes_eDiv_zero (K : Type u) [Field K] (q : K) (m n : ℕ)
    (i : Fin (m - 1)) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
      (FreeDotUqGl.eDiv i 0 k ≫ eqToHom (congrArg FreeDotUqGl.ofWeight (by simp)) -
        𝟙 (FreeDotUqGl.ofWeight k)) = 0 := by
  by_cases hk : IsNBounded n k
  · have hl : IsNBounded n (k + 0 • simpleRoot i) := by simpa using hk
    rw [Functor.map_sub]
    apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hk)
    have hrel := sub_eq_zero.mp (by
      simpa only [Functor.map_sub, Functor.map_comp, CategoryTheory.Functor.map_id] using
        toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rungF_zero (q := q) i k hk))
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, FreeDotUqGl.lift_map_eDiv]
    have hL := dotToZero_comp_eq hk hl hk (by simp)
      ((dotToZeroLadderQuotData K q m n).mapE i 0 k) (LadderCat.rungF i 0 k hk hl)
      (dotToZero_mapE_conj i 0 k hk hl)
    have hR : eqToHom (dotToZeroObj_of hk).symm ≫
        𝟙 (dotToZeroObj K q m n k) ≫ eqToHom (dotToZeroObj_of hk) =
        ZeroAdjoin.ofHom (𝟙 ((toLadderQuot K q m n).obj (LadderCat.ofWeight k hk))) := by
      simp only [Category.id_comp, eqToHom_trans, eqToHom_refl, ZeroAdjoin.ofHom_id]
    exact hL.trans ((congrArg ZeroAdjoin.ofHom hrel).trans hR.symm)
  · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _

private theorem dotToZero_vanishes_fDiv_zero (K : Type u) [Field K] (q : K) (m n : ℕ)
    (i : Fin (m - 1)) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
      (FreeDotUqGl.fDiv i 0 k ≫ eqToHom (congrArg FreeDotUqGl.ofWeight (by simp)) -
        𝟙 (FreeDotUqGl.ofWeight k)) = 0 := by
  by_cases hk : IsNBounded n k
  · have hl : IsNBounded n (k - 0 • simpleRoot i) := by simpa using hk
    rw [Functor.map_sub]
    apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hk)
    have hrel := sub_eq_zero.mp (by
      simpa only [Functor.map_sub, Functor.map_comp, CategoryTheory.Functor.map_id] using
        toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rungE_zero (q := q) i k hk))
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, FreeDotUqGl.lift_map_fDiv]
    have hL := dotToZero_comp_eq hk hl hk (by simp)
      ((dotToZeroLadderQuotData K q m n).mapF i 0 k) (LadderCat.rungE i 0 k hk hl)
      (dotToZero_mapF_conj i 0 k hk hl)
    have hR : eqToHom (dotToZeroObj_of hk).symm ≫
        𝟙 (dotToZeroObj K q m n k) ≫ eqToHom (dotToZeroObj_of hk) =
        ZeroAdjoin.ofHom (𝟙 ((toLadderQuot K q m n).obj (LadderCat.ofWeight k hk))) := by
      simp only [Category.id_comp, eqToHom_trans, eqToHom_refl, ZeroAdjoin.ofHom_id]
    exact hL.trans ((congrArg ZeroAdjoin.ofHom hrel).trans hR.symm)
  · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _

private theorem dotToZero_vanishes_switch (K : Type u) [Field K] (q : K) (m n : ℕ)
    (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
      (FreeDotUqGl.fDiv i s k ≫ FreeDotUqGl.eDiv i r (k - s • simpleRoot i) -
        ∑ t ∈ Finset.range (min r s + 1),
          qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
            if ht : t ≤ r ∧ t ≤ s then
              FreeDotUqGl.eDiv i (r - t) k ≫
              FreeDotUqGl.fDiv i (s - t) (k + (r - t) • simpleRoot i) ≫
              eqToHom (congrArg FreeDotUqGl.ofWeight (by
                ext j
                simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                  Pi.natCast_apply]
                rw [Nat.cast_sub ht.left, Nat.cast_sub ht.right]; ring))
            else 0) = 0 := by
  by_cases hk : IsNBounded n k
  · by_cases hl : IsNBounded n (k - s • simpleRoot i + r • simpleRoot i)
    · rw [Functor.map_sub]
      apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
      have hrel := sub_eq_zero.mp (by
        simpa only [Functor.map_sub, Functor.map_sum] using
          toLinearQuot_map_eq_zero (K := K)
            (LadderRelPred.rel_switch (q := q) i r s k hk hl))
      rw [Functor.map_comp, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_eDiv]
      refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
        (fun h ↦ dotToZero_mapF_conj i s k hk h) (fun h ↦ dotToZero_mapE_conj i r _ h hl)
        (dotToZero_mapF_zero i s k)) ?_
      rw [hrel, Functor.map_sum]
      refine Eq.trans ?_ (zeroAdjoin_conj_sum (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
      rw [show ZeroAdjoin.ofHom (∑ t ∈ Finset.range (min r s + 1), _) =
          ∑ t ∈ Finset.range (min r s + 1), ZeroAdjoin.ofHom _ from by
            induction (Finset.range (min r s + 1)) using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, ZeroAdjoin.ofHom_add, ih]]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Functor.map_smul, Functor.map_smul, ZeroAdjoin.ofHom_smul]
      refine Eq.trans ?_
        (zeroAdjoin_conj_smul (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
      congr 1; symm
      by_cases ht1 : t ≤ r ∧ t ≤ s
      · rw [dite_eq_left_of_eq_true (eq_true ht1)]
        have heq : k + (r - t) • simpleRoot i - (s - t) • simpleRoot i =
            k - s • simpleRoot i + r • simpleRoot i := by
          ext j
          simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
          rw [Nat.cast_sub ht1.left, Nat.cast_sub ht1.right]; ring
        have hterm := dotToZero_if_comp_eq (hk := hk) (hl' := hl) heq
          ((dotToZeroLadderQuotData K q m n).mapE i (r - t) k)
          ((dotToZeroLadderQuotData K q m n).mapF i (s - t) _)
          (fun hmid ↦ LadderCat.rungF i (r - t) k hk hmid)
          (fun hmid ↦ LadderCat.rungE i (s - t) _ hmid (by rwa [heq]))
          (fun hmid ↦ dotToZero_mapE_conj i (r - t) k hk hmid)
          (fun hmid ↦ dotToZero_mapF_conj i (s - t) _ hmid (by rwa [heq]))
          (dotToZero_mapE_zero i (r - t) k)
        simp only [Functor.map_comp, FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_fDiv]
        refine hterm.trans ?_; congr 2
        by_cases hmid : IsNBounded n (k + (r - t) • simpleRoot i)
        · have ht : t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i) :=
            ⟨ht1.left, ht1.right, hmid⟩
          rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true hmid)]
        · have ht : ¬ (t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i)) :=
            fun h ↦ hmid h.right.right
          rw [dite_eq_right_of_eq_false (eq_false ht),
            dite_eq_right_of_eq_false (eq_false hmid)]
      · have ht : ¬ (t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i)) :=
          fun h ↦ ht1 ⟨h.left, h.right.left⟩
        rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false ht1)]
        simp only [Functor.map_zero, ZeroAdjoin.ofHom_zero]
        -- Unfold `ZeroAdjoin` zero morphism between `dotToZeroObj` endpoints
        change eqToHom _ ≫ (0 : dotToZeroObj K q m n k ⟶ _) ≫ eqToHom _ = 0
        simp only [Limits.zero_comp, Limits.comp_zero]
    · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
  · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _

private theorem dotToZero_vanishes_comm_EF (K : Type u) [Field K] (q : K) (m n : ℕ)
    {i j : Fin (m - 1)} (hne : i ≠ j) (r s : ℕ) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
      (FreeDotUqGl.fDiv j s k ≫ FreeDotUqGl.eDiv i r (k - s • simpleRoot j) -
        FreeDotUqGl.eDiv i r k ≫ FreeDotUqGl.fDiv j s (k + r • simpleRoot i) ≫
          eqToHom (congrArg FreeDotUqGl.ofWeight (by abel))) = 0 := by
  by_cases hk : IsNBounded n k
  · by_cases hl : IsNBounded n (k - s • simpleRoot j + r • simpleRoot i)
    · rw [Functor.map_sub]
      apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
      have hrel := sub_eq_zero.mp (by
        simpa only [Functor.map_sub] using
          toLinearQuot_map_eq_zero (K := K)
            (LadderRelPred.rel_comm_EF (q := q) hne r s k hk hl))
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_eDiv,
        FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv]
      refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
        (fun h ↦ dotToZero_mapF_conj j s k hk h) (fun h ↦ dotToZero_mapE_conj i r _ h hl)
        (dotToZero_mapF_zero j s k)) ?_
      rw [hrel]
      exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
        (by abel) _ _ _ _ (fun h ↦ dotToZero_mapE_conj i r k hk h)
        (fun h ↦ dotToZero_mapF_conj j s _ h _) (dotToZero_mapE_zero i r k)).symm
    · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
  · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _

private theorem dotToZero_vanishes_serre_E (K : Type u) [Field K] (q : K) (m n : ℕ)
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
      (FreeDotUqGl.eDiv i 1 k ≫ FreeDotUqGl.eDiv j 1 (k + 1 • simpleRoot i) ≫
          FreeDotUqGl.eDiv i 1 (k + 1 • simpleRoot i + 1 • simpleRoot j) -
        (FreeDotUqGl.eDiv j 1 k ≫ FreeDotUqGl.eDiv i 2 (k + 1 • simpleRoot j) ≫
            eqToHom (congrArg FreeDotUqGl.ofWeight (by abel)) +
          FreeDotUqGl.eDiv i 2 k ≫ FreeDotUqGl.eDiv j 1 (k + 2 • simpleRoot i) ≫
            eqToHom (congrArg FreeDotUqGl.ofWeight (by abel)))) = 0 := by
  by_cases hk : IsNBounded n k
  · by_cases hl : IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i)
    · rw [Functor.map_sub]
      apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
      have hrel := sub_eq_zero.mp (by
        simpa only [Functor.map_sub, Functor.map_add] using
          toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rel_serre_F (q := q) hadj k hk hl))
      rw [Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_eDiv,
        FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv]
      refine Eq.trans (dotToZero_if_comp3 (hk := hk) (hl := hl) _ _ _ _ _ _
        (fun h ↦ dotToZero_mapE_conj i 1 k hk h)
        (fun h1 h2 ↦ dotToZero_mapE_conj j 1 _ h1 h2)
        (fun h ↦ dotToZero_mapE_conj i 1 _ h hl)
        (dotToZero_mapE_zero i 1 k) (dotToZero_mapE_zero j 1 _)) ?_
      rw [hrel, ZeroAdjoin.ofHom_add, Functor.map_add]
      refine Eq.trans ?_
        (zeroAdjoin_conj_add (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
      congr 1 <;>
        (rw [Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_eDiv,
          FreeDotUqGl.lift_map_eDiv])
      · exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
          (by abel) _ _ _ _ (fun h ↦ dotToZero_mapE_conj j 1 k hk h)
          (fun h ↦ dotToZero_mapE_conj i 2 _ h _) (dotToZero_mapE_zero j 1 k)).symm
      · exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
          (by abel) _ _ _ _ (fun h ↦ dotToZero_mapE_conj i 2 k hk h)
          (fun h ↦ dotToZero_mapE_conj j 1 _ h _) (dotToZero_mapE_zero i 2 k)).symm
    · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
  · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _

private theorem dotToZero_vanishes_serre_F (K : Type u) [Field K] (q : K) (m n : ℕ)
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
      (FreeDotUqGl.fDiv i 1 k ≫ FreeDotUqGl.fDiv j 1 (k - 1 • simpleRoot i) ≫
          FreeDotUqGl.fDiv i 1 (k - 1 • simpleRoot i - 1 • simpleRoot j) -
        (FreeDotUqGl.fDiv j 1 k ≫ FreeDotUqGl.fDiv i 2 (k - 1 • simpleRoot j) ≫
            eqToHom (congrArg FreeDotUqGl.ofWeight (by abel)) +
          FreeDotUqGl.fDiv i 2 k ≫ FreeDotUqGl.fDiv j 1 (k - 2 • simpleRoot i) ≫
            eqToHom (congrArg FreeDotUqGl.ofWeight (by abel)))) = 0 := by
  by_cases hk : IsNBounded n k
  · by_cases hl : IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i)
    · rw [Functor.map_sub]
      apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
      have hrel := sub_eq_zero.mp (by
        simpa only [Functor.map_sub, Functor.map_add] using
          toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rel_serre_E (q := q) hadj k hk hl))
      rw [Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_fDiv,
        FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv]
      refine Eq.trans (dotToZero_if_comp3 (hk := hk) (hl := hl) _ _ _ _ _ _
        (fun h ↦ dotToZero_mapF_conj i 1 k hk h)
        (fun h1 h2 ↦ dotToZero_mapF_conj j 1 _ h1 h2)
        (fun h ↦ dotToZero_mapF_conj i 1 _ h hl)
        (dotToZero_mapF_zero i 1 k) (dotToZero_mapF_zero j 1 _)) ?_
      rw [hrel, ZeroAdjoin.ofHom_add, Functor.map_add]
      refine Eq.trans ?_
        (zeroAdjoin_conj_add (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
      congr 1 <;>
        (rw [Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_fDiv,
          FreeDotUqGl.lift_map_fDiv])
      · exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
          (by abel) _ _ _ _ (fun h ↦ dotToZero_mapF_conj j 1 k hk h)
          (fun h ↦ dotToZero_mapF_conj i 2 _ h _) (dotToZero_mapF_zero j 1 k)).symm
      · exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
          (by abel) _ _ _ _ (fun h ↦ dotToZero_mapF_conj i 2 k hk h)
          (fun h ↦ dotToZero_mapF_conj j 1 _ h _) (dotToZero_mapF_zero i 2 k)).symm
    · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
  · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _

private theorem dotToZero_vanishes_comm_E (K : Type u) [Field K] (q : K) (m n : ℕ)
    {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
      (FreeDotUqGl.eDiv j s k ≫ FreeDotUqGl.eDiv i r (k + s • simpleRoot j) -
        FreeDotUqGl.eDiv i r k ≫ FreeDotUqGl.eDiv j s (k + r • simpleRoot i) ≫
          eqToHom (congrArg FreeDotUqGl.ofWeight (by abel))) = 0 := by
  by_cases hk : IsNBounded n k
  · by_cases hl : IsNBounded n (k + s • simpleRoot j + r • simpleRoot i)
    · rw [Functor.map_sub]
      apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
      have hrel := sub_eq_zero.mp (by
        simpa only [Functor.map_sub] using
          toLinearQuot_map_eq_zero (K := K)
            (LadderRelPred.rel_comm_F (q := q) hfar r s k hk hl))
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_eDiv,
        FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv]
      refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
        (fun h ↦ dotToZero_mapE_conj j s k hk h) (fun h ↦ dotToZero_mapE_conj i r _ h hl)
        (dotToZero_mapE_zero j s k)) ?_
      rw [hrel]
      exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
        (by abel) _ _ _ _ (fun h ↦ dotToZero_mapE_conj i r k hk h)
        (fun h ↦ dotToZero_mapE_conj j s _ h _) (dotToZero_mapE_zero i r k)).symm
    · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
  · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _

private theorem dotToZero_vanishes_comm_F (K : Type u) [Field K] (q : K) (m n : ℕ)
    {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (r s : ℕ) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
      (FreeDotUqGl.fDiv j s k ≫ FreeDotUqGl.fDiv i r (k - s • simpleRoot j) -
        FreeDotUqGl.fDiv i r k ≫ FreeDotUqGl.fDiv j s (k - r • simpleRoot i) ≫
          eqToHom (congrArg FreeDotUqGl.ofWeight (by abel))) = 0 := by
  by_cases hk : IsNBounded n k
  · by_cases hl : IsNBounded n (k - s • simpleRoot j - r • simpleRoot i)
    · rw [Functor.map_sub]
      apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
      have hrel := sub_eq_zero.mp (by
        simpa only [Functor.map_sub] using
          toLinearQuot_map_eq_zero (K := K)
            (LadderRelPred.rel_comm_E (q := q) hfar r s k hk hl))
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, FreeDotUqGl.lift_map_fDiv,
        FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv]
      refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
        (fun h ↦ dotToZero_mapF_conj j s k hk h) (fun h ↦ dotToZero_mapF_conj i r _ h hl)
        (dotToZero_mapF_zero j s k)) ?_
      rw [hrel]
      exact (dotToZero_if_comp_eq (K := K) (q := q) (hk := hk) (hl' := hl)
        (by abel) _ _ _ _ (fun h ↦ dotToZero_mapF_conj i r k hk h)
        (fun h ↦ dotToZero_mapF_conj j s _ h _) (dotToZero_mapF_zero i r k)).symm
    · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
  · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _

private theorem dotToZero_vanishes_div_E (K : Type u) [Field K] (q : K) (m n : ℕ)
    (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
      (FreeDotUqGl.eDiv i r k ≫ FreeDotUqGl.eDiv i s (k + r • simpleRoot i) -
        qBinom q ((r + s : ℕ) : ℤ) r •
          (FreeDotUqGl.eDiv i (r + s) k ≫
            eqToHom (congrArg FreeDotUqGl.ofWeight (by rw [add_nsmul, add_assoc])))) = 0 := by
  by_cases hk : IsNBounded n k
  · by_cases hl : IsNBounded n (k + r • simpleRoot i + s • simpleRoot i)
    · rw [Functor.map_sub]
      apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
      have hrel := sub_eq_zero.mp (by
        simpa only [Functor.map_sub, Functor.map_smul] using
          toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rel_div_F (q := q) i r s k hk hl))
      rw [Functor.map_comp, FreeDotUqGl.lift_map_eDiv, FreeDotUqGl.lift_map_eDiv]
      refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
        (fun h ↦ dotToZero_mapE_conj i r k hk h) (fun h ↦ dotToZero_mapE_conj i s _ h hl)
        (dotToZero_mapE_zero i r k)) ?_
      rw [hrel, ZeroAdjoin.ofHom_smul, Functor.map_smul]
      refine Eq.trans ?_
        (zeroAdjoin_conj_smul (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
      congr 1; symm
      have heq : k + (r + s) • simpleRoot i =
          k + r • simpleRoot i + s • simpleRoot i := by rw [add_nsmul, add_assoc]
      have hl' : IsNBounded n (k + (r + s) • simpleRoot i) := by rwa [heq]
      rw [Functor.map_comp, FreeDotUqGl.lift_map_eDiv]
      exact dotToZero_comp_eq hk hl' hl heq
        ((dotToZeroLadderQuotData K q m n).mapE i (r + s) k)
        (LadderCat.rungF i (r + s) k hk hl') (dotToZero_mapE_conj i (r + s) k hk hl')
    · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
  · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _

private theorem dotToZero_vanishes_div_F (K : Type u) [Field K] (q : K) (m n : ℕ)
    (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map
      (FreeDotUqGl.fDiv i r k ≫ FreeDotUqGl.fDiv i s (k - r • simpleRoot i) -
        qBinom q ((r + s : ℕ) : ℤ) r •
          (FreeDotUqGl.fDiv i (r + s) k ≫
            eqToHom (congrArg FreeDotUqGl.ofWeight (by rw [add_nsmul, sub_add_eq_sub_sub])))) =
      0 := by
  by_cases hk : IsNBounded n k
  · by_cases hl : IsNBounded n (k - r • simpleRoot i - s • simpleRoot i)
    · rw [Functor.map_sub]
      apply zeroAdjoin_conj_sub (dotToZeroObj_of hk) (dotToZeroObj_of hl)
      have hrel := sub_eq_zero.mp (by
        simpa only [Functor.map_sub, Functor.map_smul] using
          toLinearQuot_map_eq_zero (K := K) (LadderRelPred.rel_div_E (q := q) i r s k hk hl))
      rw [Functor.map_comp, FreeDotUqGl.lift_map_fDiv, FreeDotUqGl.lift_map_fDiv]
      refine Eq.trans (dotToZero_if_comp (hk := hk) (hl := hl) _ _ _ _
        (fun h ↦ dotToZero_mapF_conj i r k hk h) (fun h ↦ dotToZero_mapF_conj i s _ h hl)
        (dotToZero_mapF_zero i r k)) ?_
      rw [hrel, ZeroAdjoin.ofHom_smul, Functor.map_smul]
      refine Eq.trans ?_
        (zeroAdjoin_conj_smul (dotToZeroObj_of hk) (dotToZeroObj_of hl) _ _).symm
      congr 1; symm
      have heq : k - (r + s) • simpleRoot i =
          k - r • simpleRoot i - s • simpleRoot i := by rw [add_nsmul, sub_add_eq_sub_sub]
      have hl' : IsNBounded n (k - (r + s) • simpleRoot i) := by rwa [heq]
      rw [Functor.map_comp, FreeDotUqGl.lift_map_fDiv]
      exact dotToZero_comp_eq hk hl' hl heq
        ((dotToZeroLadderQuotData K q m n).mapF i (r + s) k)
        (LadderCat.rungE i (r + s) k hk hl') (dotToZero_mapF_conj i (r + s) k hk hl')
    · exact ZeroAdjoin.hom_eq_zero_of_none_right (dotToZeroObj_none hl) _
  · exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _

private theorem dotToZeroLadderQuot_vanishes (K : Type u) [Field K] (q : K) (m n : ℕ)
    {X Y : FreeDotUqGl K m} {f : X ⟶ Y} (h : DotRelPred K q m f) :
    (FreeDotUqGl.lift (dotToZeroLadderQuotData K q m n)).map f = 0 := by
  cases h with
  | eDiv_zero i k => exact dotToZero_vanishes_eDiv_zero K q m n i k
  | fDiv_zero i k => exact dotToZero_vanishes_fDiv_zero K q m n i k
  | rel_switch i r s k => exact dotToZero_vanishes_switch K q m n i r s k
  | rel_comm_EF hne r s k => exact dotToZero_vanishes_comm_EF K q m n hne r s k
  | rel_serre_E hadj k => exact dotToZero_vanishes_serre_E K q m n hadj k
  | rel_serre_F hadj k => exact dotToZero_vanishes_serre_F K q m n hadj k
  | rel_comm_E hfar r s k => exact dotToZero_vanishes_comm_E K q m n hfar r s k
  | rel_comm_F hfar r s k => exact dotToZero_vanishes_comm_F K q m n hfar r s k
  | rel_div_E i r s k => exact dotToZero_vanishes_div_E K q m n i r s k
  | rel_div_F i r s k => exact dotToZero_vanishes_div_F K q m n i r s k

/-- Inverse functor `DotUqGlNBounded K q m n ⥤ LadderQuot K q m n`. -/
def dotNBoundedToLadderQuot (K : Type u) [Field K] (q : K) (m n : ℕ) :
    DotUqGlNBounded K q m n ⥤ LadderQuot K q m n :=
  let Fdot : DotUqGl K q m ⥤ ZeroAdjoin (LadderQuot K q m n) :=
    DotUqGl.lift (dotToZeroLadderQuotData K q m n) (dotToZeroLadderQuot_vanishes K q m n)
  let Ftrunc : DotUqGlTrunc K q m n ⥤ ZeroAdjoin (LadderQuot K q m n) :=
    DotUqGlSubQuot.lift (IsNBounded n) Fdot fun k hk ↦ by
      rw [Fdot.map_id]
      exact ZeroAdjoin.hom_eq_zero_of_none_left (dotToZeroObj_none hk) _
  ZeroAdjoin.restrictFull Ftrunc (isNBoundedObjProp K q m n)
    (fun X ↦ (toLadderQuot K q m n).obj (LadderCat.ofWeight (dotTruncWeight X.obj) X.property))
    (fun X ↦ dotToZeroObj_of X.property)

instance dotNBoundedToLadderQuot_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (dotNBoundedToLadderQuot K q m n).Additive := ZeroAdjoin.restrictFull_additive _ _ _ _
instance dotNBoundedToLadderQuot_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (dotNBoundedToLadderQuot K q m n).Linear K := ZeroAdjoin.restrictFull_linear (K := K) _ _ _ _
instance ladderQuotToDotNBounded_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderQuotToDotNBounded K q m n).Additive := LinearIdealQuot.lift_additive (K := K) _ _ _
instance ladderQuotToDotNBounded_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderQuotToDotNBounded K q m n).Linear K := LinearIdealQuot.lift_linear (K := K) _ _ _

private theorem dotNBoundedToLadderQuot_map_eDiv {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    (dotNBoundedToLadderQuot K q m n).map
      (ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
        ((toDotUqGl K q m).map (FreeDotUqGl.eDiv i r k))) :
        DotUqGlNBounded.ofWeight k hk ⟶ DotUqGlNBounded.ofWeight (k + r • simpleRoot i) hl) =
      (toLadderQuot K q m n).map (LadderCat.rungF i r k hk hl) := by
  dsimp only [dotNBoundedToLadderQuot, ZeroAdjoin.restrictFull, DotUqGlSubQuot.lift]
  -- Unfold quotient lift and fold `DotUqGl.eDiv`
  change ZeroAdjoin.unofHom (eqToHom (dotToZeroObj_of hk).symm ≫
    (DotUqGl.lift (dotToZeroLadderQuotData K q m n) (dotToZeroLadderQuot_vanishes K q m n)).map
      (DotUqGl.eDiv i r k) ≫ eqToHom (dotToZeroObj_of hl)) = _
  rw [DotUqGl.lift_map_eDiv]
  exact congrArg ZeroAdjoin.unofHom (dotToZero_mapE_conj i r k hk hl)

private theorem dotNBoundedToLadderQuot_map_fDiv {K : Type u} [Field K] {q : K} {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    (dotNBoundedToLadderQuot K q m n).map
      (ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
        ((toDotUqGl K q m).map (FreeDotUqGl.fDiv i r k))) :
        DotUqGlNBounded.ofWeight k hk ⟶ DotUqGlNBounded.ofWeight (k - r • simpleRoot i) hl) =
      (toLadderQuot K q m n).map (LadderCat.rungE i r k hk hl) := by
  dsimp only [dotNBoundedToLadderQuot, ZeroAdjoin.restrictFull, DotUqGlSubQuot.lift]
  -- Unfold quotient lift and fold `DotUqGl.fDiv`
  change ZeroAdjoin.unofHom (eqToHom (dotToZeroObj_of hk).symm ≫
    (DotUqGl.lift (dotToZeroLadderQuotData K q m n) (dotToZeroLadderQuot_vanishes K q m n)).map
      (DotUqGl.fDiv i r k) ≫ eqToHom (dotToZeroObj_of hl)) = _
  rw [DotUqGl.lift_map_fDiv]
  exact congrArg ZeroAdjoin.unofHom (dotToZero_mapF_conj i r k hk hl)

private theorem ladderQuotEquiv_unit_naturality (K : Type u) [Field K] (q : K) (m n : ℕ)
    {X Y : LadderQuot K q m n} (f : X ⟶ Y) :
    f ≫ (eqToIso (by rcases Y with ⟨⟨⟨k, hk⟩⟩⟩; rfl) :
        Y ≅ (ladderQuotToDotNBounded K q m n ⋙ dotNBoundedToLadderQuot K q m n).obj Y).hom =
      (eqToIso (by rcases X with ⟨⟨⟨k, hk⟩⟩⟩; rfl) :
        X ≅ (ladderQuotToDotNBounded K q m n ⋙ dotNBoundedToLadderQuot K q m n).obj X).hom ≫
      (ladderQuotToDotNBounded K q m n ⋙ dotNBoundedToLadderQuot K q m n).map f := by
  obtain ⟨f0, rfl⟩ := (toLadderQuot K q m n).map_surjective f
  rcases X with ⟨⟨⟨kX, hkX⟩⟩⟩; rcases Y with ⟨⟨⟨kY, hkY⟩⟩⟩
  let toH : (Quiver.Path (⟨kX, hkX⟩ : LadderVertex m n) ⟨kY, hkY⟩ →₀ K) →
      (LadderCat.ofWeight kX hkX ⟶ (LadderCat.ofWeight kY hkY : LadderCat K m n)) := fun g ↦ g
  suffices h : ∀ g, (toLadderQuot K q m n).map (toH g) =
      (dotNBoundedToLadderQuot K q m n).map ((ladderToDotNBounded K q m n).map (toH g)) by
    exact (Category.comp_id _).trans ((h f0).trans (Category.id_comp _).symm)
  intro g
  induction g using Finsupp.induction_linear with
  | zero =>
    have hz : toH 0 = 0 := rfl
    rw [hz, Functor.map_zero, Functor.map_zero, Functor.map_zero]; rfl
  | add f₁ f₂ h1 h2 =>
    have hadd : toH (f₁ + f₂) = toH f₁ + toH f₂ := rfl
    rw [hadd, Functor.map_add, Functor.map_add, Functor.map_add, h1, h2]; rfl
  | single p c =>
    have hsc : toH (Finsupp.single p c) = c • toH (Finsupp.single p 1) := by
      -- Unfold `toH` and `LadderCat` morphism smul as `Finsupp` smul
      change Finsupp.single p c = c • (Finsupp.single p (1 : K))
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsc, Functor.map_smul, Functor.map_smul, Functor.map_smul]; congr 1
    -- Fold `toH (Finsupp.single p 1)` into `LadderCat.ofPath p`
    change (toLadderQuot K q m n).map (LadderCat.ofPath p) =
      (dotNBoundedToLadderQuot K q m n).map
        ((ladderToDotNBounded K q m n).map (LadderCat.ofPath p))
    clear c hsc toH f0
    have hp_all : ∀ (Z : LadderVertex m n)
        (q' : Quiver.Path (⟨kX, hkX⟩ : LadderVertex m n) Z),
        (toLadderQuot K q m n).map (LadderCat.ofPath q') =
          (dotNBoundedToLadderQuot K q m n).map
            ((ladderToDotNBounded K q m n).map (LadderCat.ofPath q')) := by
      intro Z q'
      induction q' with
      | nil =>
        have h1 : LadderCat.ofPath (K := K)
            (Quiver.Path.nil : Quiver.Path (⟨kX, hkX⟩ : LadderVertex m n) ⟨kX, hkX⟩) =
            𝟙 (⟨⟨kX, hkX⟩⟩ : LadderCat K m n) := rfl
        rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id]
        rfl
      | cons q' a ih =>
        have hcomp : LadderCat.ofPath (K := K) (q'.cons a) =
            LadderCat.ofPath (K := K) q' ≫ LadderCat.ofPath (K := K) (Quiver.Hom.toPath a) := by
          -- Unfold `LadderCat.ofPath` and composition in `LadderCat`
          change Finsupp.single (q'.cons a) 1 = ladderPathComp (Finsupp.single q' 1)
            (Finsupp.single (Quiver.Hom.toPath a) 1)
          rw [ladderPathComp_single, one_mul]; rfl
        rw [hcomp, Functor.map_comp, Functor.map_comp, Functor.map_comp, ih]
        congr 1
        cases a with
        | rungF i r k hk hl =>
          have h2 : (ladderToDotNBounded K q m n).map
              (LadderCat.ofPath (Quiver.Hom.toPath (LadderArrow.rungF i r k hk hl))) =
              ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
                ((toDotUqGl K q m).map (FreeDotUqGl.eDiv i r k))) :=
            ObjectProperty.hom_ext _ (ladderToDot_rungF_hom i r k hk hl)
          rw [h2]; exact (dotNBoundedToLadderQuot_map_eDiv i r k hk hl).symm
        | rungE i r k hk hl =>
          have h2 : (ladderToDotNBounded K q m n).map
              (LadderCat.ofPath (Quiver.Hom.toPath (LadderArrow.rungE i r k hk hl))) =
              ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
                ((toDotUqGl K q m).map (FreeDotUqGl.fDiv i r k))) :=
            ObjectProperty.hom_ext _ (ladderToDot_rungE_hom i r k hk hl)
          rw [h2]; exact (dotNBoundedToLadderQuot_map_fDiv i r k hk hl).symm
    exact hp_all ⟨kY, hkY⟩ p

private theorem ladderQuotEquiv_counit_naturality (K : Type u) [Field K] (q : K) (m n : ℕ)
    {X Y : DotUqGlNBounded K q m n} (f : X ⟶ Y) :
    (dotNBoundedToLadderQuot K q m n ⋙ ladderQuotToDotNBounded K q m n).map f ≫
        (eqToIso (by rcases Y with ⟨⟨⟨⟨⟨k⟩⟩⟩⟩, hk⟩; rfl) :
          (dotNBoundedToLadderQuot K q m n ⋙ ladderQuotToDotNBounded K q m n).obj Y ≅ Y).hom =
      (eqToIso (by rcases X with ⟨⟨⟨⟨⟨k⟩⟩⟩⟩, hk⟩; rfl) :
        (dotNBoundedToLadderQuot K q m n ⋙ ladderQuotToDotNBounded K q m n).obj X ≅ X).hom ≫
      f := by
  rcases X with ⟨⟨⟨⟨⟨kX⟩⟩⟩⟩, hkX⟩
  rcases Y with ⟨⟨⟨⟨⟨kY⟩⟩⟩⟩, hkY⟩
  dsimp only [isNBoundedObjProp, dotTruncWeight] at hkX hkY
  obtain ⟨f1, hf1⟩ := (toDotSubQuot K q m (IsNBounded n)).map_surjective f.hom
  obtain ⟨f0, rfl⟩ := (toDotUqGl K q m).map_surjective f1
  have hf : f = ObjectProperty.homMk
      ((toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map f0)) :=
    ObjectProperty.hom_ext _ hf1.symm
  rw [hf]
  let toD : (Quiver.Path (⟨kX⟩ : DotVertex m) ⟨kY⟩ →₀ K) →
      (DotUqGlNBounded.ofWeight kX hkX ⟶
        (DotUqGlNBounded.ofWeight kY hkY : DotUqGlNBounded K q m n)) := fun g ↦
    ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
      ((toDotUqGl K q m).map (g : FreeDotUqGl.ofWeight kX ⟶ FreeDotUqGl.ofWeight kY)))
  suffices h : ∀ g, (ladderQuotToDotNBounded K q m n).map
      ((dotNBoundedToLadderQuot K q m n).map (toD g)) = toD g by
    exact (Category.comp_id _).trans ((h f0).trans (Category.id_comp _).symm)
  clear f hf hf1 f0
  intro g
  induction g using Finsupp.induction_linear with
  | zero =>
    have hz : toD 0 = 0 := ObjectProperty.hom_ext _ (by simp only [toD, Functor.map_zero]; rfl)
    rw [hz, Functor.map_zero, Functor.map_zero]; rfl
  | add f₁ f₂ h1 h2 =>
    have hmk : toD (f₁ + f₂) = toD f₁ + toD f₂ := ObjectProperty.hom_ext _ (by
      dsimp only [toD, ObjectProperty.homMk]
      rw [Functor.map_add, Functor.map_add]; rfl)
    rw [hmk, Functor.map_add, Functor.map_add, h1, h2]; rfl
  | single p c =>
    have hmk : toD (Finsupp.single p c) = c • toD (FreeDotUqGl.ofPath p) :=
      ObjectProperty.hom_ext _ (by
        have hsc : (Finsupp.single p c : FreeDotUqGl.ofWeight kX ⟶ FreeDotUqGl.ofWeight kY) =
            c • FreeDotUqGl.ofPath p := by
          -- Unfold `FreeDotUqGl.ofPath` and morphism smul as `Finsupp` smul
          change Finsupp.single p c = c • Finsupp.single p 1; simp
        dsimp only [toD, ObjectProperty.homMk]
        rw [hsc, Functor.map_smul, Functor.map_smul]; rfl)
    rw [hmk, Functor.map_smul, Functor.map_smul]; congr 1
    clear c hmk
    let mkP : ∀ {Z : DotVertex m} (hZ : IsNBounded n Z.weight),
        Quiver.Path (⟨kX⟩ : DotVertex m) Z →
          (DotUqGlNBounded.ofWeight kX hkX ⟶
            (DotUqGlNBounded.ofWeight Z.weight hZ : DotUqGlNBounded K q m n)) :=
      fun hZ q' ↦ ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
        ((toDotUqGl K q m).map (FreeDotUqGl.ofPath q')))
    have hp_all : ∀ (Z : DotVertex m) (hZ : IsNBounded n Z.weight)
        (q' : Quiver.Path (⟨kX⟩ : DotVertex m) Z),
        (ladderQuotToDotNBounded K q m n).map
          ((dotNBoundedToLadderQuot K q m n).map (mkP hZ q')) = mkP hZ q' := by
      intro Z hZ q'
      induction q' with
      | nil =>
        have h1 : mkP hkX Quiver.Path.nil = 𝟙 _ := ObjectProperty.hom_ext _ (by
          -- Unfold `mkP` and identify `FreeDotUqGl.ofPath .nil` with `𝟙 _`
          change (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map (𝟙 _)) = 𝟙 _
          simp)
        rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; exact h1.symm
      | cons q' a ih =>
        rename_i mid Z'
        have hcomp : FreeDotUqGl.ofPath (K := K) (q'.cons a) =
            FreeDotUqGl.ofPath q' ≫ FreeDotUqGl.ofPath (Quiver.Hom.toPath a) := by
          -- Unfold `FreeDotUqGl.ofPath` and composition in `FreeDotUqGl`
          change Finsupp.single (q'.cons a) 1 = pathCompFinsupp (Finsupp.single q' 1)
            (Finsupp.single (Quiver.Hom.toPath a) 1)
          rw [pathCompFinsupp_single, one_mul]; rfl
        by_cases hmid : IsNBounded n mid.weight
        · have hstep : mkP hZ (q'.cons a) = mkP hmid q' ≫
              (ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
                ((toDotUqGl K q m).map (FreeDotUqGl.ofPath (Quiver.Hom.toPath a)))) :
                DotUqGlNBounded.ofWeight mid.weight hmid ⟶
                  DotUqGlNBounded.ofWeight Z'.weight hZ) := ObjectProperty.hom_ext _ (by
            dsimp only [mkP, ObjectProperty.homMk]
            rw [hcomp, Functor.map_comp, Functor.map_comp]; rfl)
          rw [hstep, Functor.map_comp, Functor.map_comp, ih hmid]; congr 1
          have harrow : ∀ {A B : DotVertex m} (e : A ⟶ B)
              (hA : IsNBounded n A.weight) (hB : IsNBounded n B.weight),
              (ladderQuotToDotNBounded K q m n).map ((dotNBoundedToLadderQuot K q m n).map
                (ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
                  ((toDotUqGl K q m).map (FreeDotUqGl.ofPath (Quiver.Hom.toPath e)))) :
                  DotUqGlNBounded.ofWeight A.weight hA ⟶
                    DotUqGlNBounded.ofWeight B.weight hB)) =
                ObjectProperty.homMk ((toDotSubQuot K q m (IsNBounded n)).map
                  ((toDotUqGl K q m).map (FreeDotUqGl.ofPath (Quiver.Hom.toPath e)))) := by
            intro A B e hA hB; rcases A with ⟨kA⟩; rcases B with ⟨kB⟩
            cases e with
            | genE i r =>
              exact (congrArg (ladderQuotToDotNBounded K q m n).map
                (dotNBoundedToLadderQuot_map_eDiv i r kA hA hB)).trans
                (ObjectProperty.hom_ext _ (ladderToDot_rungF_hom i r kA hA hB))
            | genF i r =>
              exact (congrArg (ladderQuotToDotNBounded K q m n).map
                (dotNBoundedToLadderQuot_map_fDiv i r kA hA hB)).trans
                (ObjectProperty.hom_ext _ (ladderToDot_rungE_hom i r kA hA hB))
          exact harrow a hmid hZ
        · have hz : mkP hZ (q'.cons a) = 0 := ObjectProperty.hom_ext _ (by
            dsimp only [mkP, ObjectProperty.homMk]
            rw [hcomp, Functor.map_comp, Functor.map_comp]
            exact toDotSubQuot_comp_eq_zero_of_not_isNBounded hmid _ _)
          rw [hz, Functor.map_zero, Functor.map_zero]; rfl
    exact hp_all ⟨kY⟩ hkY p

/-- **Proposition 5.1.2 (`prop:LaddertoU`)**: the quotient of the ladder category $\mathrm{Lad}_m^n$
by relations (5.1)–(5.5) (together with mirrors and distant-rung isotopy) is equivalent to
`DotUqGlNBounded K q m n`. -/
def ladderQuotEquivDotNBounded (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderQuot K q m n ≌ DotUqGlNBounded K q m n where
  functor := ladderQuotToDotNBounded K q m n
  inverse := dotNBoundedToLadderQuot K q m n
  unitIso := NatIso.ofComponents
    (fun X ↦ eqToIso (by rcases X with ⟨⟨⟨k, hk⟩⟩⟩; rfl))
    (fun f ↦ ladderQuotEquiv_unit_naturality K q m n f)
  counitIso := NatIso.ofComponents
    (fun X ↦ eqToIso (by rcases X with ⟨⟨⟨⟨⟨k⟩⟩⟩⟩, hk⟩; rfl))
    (fun f ↦ ladderQuotEquiv_counit_naturality K q m n f)
  functor_unitIso_comp X := by
    rcases X with ⟨⟨⟨k, hk⟩⟩⟩
    -- Reduce `eqToIso` components on matching weight objects to identity morphisms
    change (ladderQuotToDotNBounded K q m n).map (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp
/-- **Proposition 5.1.2 (`prop:LaddertoU`, fullness)**: the functor
`ladderToDotNBounded : LadderCat K m n ⥤ DotUqGlNBounded K q m n` is full. -/
theorem ladderToDotNBounded_full (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderToDotNBounded K q m n).Full where
  map_surjective f := by
    obtain ⟨g, hg⟩ := (ladderQuotEquivDotNBounded K q m n).functor.map_surjective f
    obtain ⟨g0, rfl⟩ := (toLadderQuot K q m n).map_surjective g; exact ⟨g0, hg⟩
/-- Canonical natural isomorphism `ladderToDotNBounded ⋙ dotNBoundedToLadderQuot ≅ toLadderQuot`. -/
def ladderToDotNBoundedCompInverseIso (K : Type u) [Field K] (q : K) (m n : ℕ) :
    ladderToDotNBounded K q m n ⋙ dotNBoundedToLadderQuot K q m n ≅ toLadderQuot K q m n :=
  NatIso.ofComponents (fun _ ↦ (ladderQuotEquivDotNBounded K q m n).unitIso.symm.app _)
    (fun f ↦ (ladderQuotEquivDotNBounded K q m n).unitIso.symm.hom.naturality
      ((toLadderQuot K q m n).map f))
end LadderCatSection
end Papers.arxiv_1210_6437

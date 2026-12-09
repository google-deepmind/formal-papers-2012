/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.LadderCategory
public import Papers.arxiv_1210_6437.SpiderLaddersSerre

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Functor $\Psi_m^n$ (Proposition 5.2.1 `prop:psi`)

Formalizes the first half of §5.2 of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe
duality* (`arXiv:1210.6437v4`):

1. **`ladderToSpider`** and **`ladderToSpider_vanishes`**: lifts the $K$-linear functor
   `LadderCat K m n ⥤ Spider K q n` sending $\underline{k}$ to `spiderUpTensor K q n k` and
   verifies that it kills every defining relation of `LadderRelPred K q m n`.
2. **`psiFunctor`** (**Proposition 5.2.1 `prop:psi`**): composes `dotNBoundedToLadderQuot`
   (Proposition 5.1.2) with `ladderQuotToSpider` to obtain the $K$-linear functor
   $\Psi_m^n : \dot{U}^n(\mathfrak{gl}_m) \to \mathcal{S}p(\mathrm{SL}_n)$ on $n$-bounded
   weights, together with the left square of diagram (5.6) (`diag:main2`),
   `ladderToDotNBoundedCompPsiFunctorIso`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory MonoidalCategory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Arithmetic Helpers for $n$-Bounded Weights -/

section WeightArith

theorem toNat_le_of_isNBounded {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k)
    (j : Fin m) : (k j).toNat ≤ n := by
  have ⟨h0, hn⟩ := hk j
  omega

theorem toNat_cast_of_isNBounded {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k)
    (j : Fin m) : ((k j).toNat : ℤ) = k j :=
  Int.toNat_of_nonneg (hk j).left

theorem simpleRoot_apply_eq {m : ℕ} (i : Fin (m - 1)) (j : Fin m) :
    simpleRoot i j =
      if j = ⟨i.val, by omega⟩ then (1 : ℤ)
      else if j = ⟨i.val + 1, by omega⟩ then -1
      else 0 := by
  simp only [simpleRoot]
  split_ifs with h1 h2 h3 <;> simp_all [Fin.ext_iff]

theorem add_nsmul_simpleRoot_apply {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ)
    (j : Fin m) :
    (k + r • simpleRoot i) j =
      if j = ⟨i.val, by omega⟩ then k j + r
      else if j = ⟨i.val + 1, by omega⟩ then k j - r
      else k j := by
  rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, simpleRoot_apply_eq]
  split_ifs <;> ring

theorem sub_nsmul_simpleRoot_apply {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ)
    (j : Fin m) :
    (k - r • simpleRoot i) j =
      if j = ⟨i.val, by omega⟩ then k j - r
      else if j = ⟨i.val + 1, by omega⟩ then k j + r
      else k j := by
  rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, simpleRoot_apply_eq]
  split_ifs <;> ring

theorem isNBounded_add_nsmul_iff {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k)
    (i : Fin (m - 1)) (r : ℕ) :
    IsNBounded n (k + r • simpleRoot i) ↔
      r ≤ (k ⟨i.val + 1, by omega⟩).toNat ∧ (k ⟨i.val, by omega⟩).toNat + r ≤ n := by
  constructor
  · intro h
    have h0 := h ⟨i.val, by omega⟩
    have h1 := h ⟨i.val + 1, by omega⟩
    rw [add_nsmul_simpleRoot_apply] at h0 h1
    simp only [↓reduceIte, show (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val, by omega⟩ by
      intro heq; simp only [Fin.mk.injEq] at heq; omega] at h0 h1
    have := hk ⟨i.val, by omega⟩; have := hk ⟨i.val + 1, by omega⟩
    omega
  · rintro ⟨hr1, hr2⟩ j
    rw [add_nsmul_simpleRoot_apply]
    have hj := hk j
    split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · exact hj

theorem isNBounded_sub_nsmul_iff {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k)
    (i : Fin (m - 1)) (r : ℕ) :
    IsNBounded n (k - r • simpleRoot i) ↔
      r ≤ (k ⟨i.val, by omega⟩).toNat ∧ (k ⟨i.val + 1, by omega⟩).toNat + r ≤ n := by
  constructor
  · intro h
    have h0 := h ⟨i.val, by omega⟩
    have h1 := h ⟨i.val + 1, by omega⟩
    rw [sub_nsmul_simpleRoot_apply] at h0 h1
    simp only [↓reduceIte, show (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val, by omega⟩ by
      intro heq; simp only [Fin.mk.injEq] at heq; omega] at h0 h1
    have := hk ⟨i.val, by omega⟩; have := hk ⟨i.val + 1, by omega⟩
    omega
  · rintro ⟨hr1, hr2⟩ j
    rw [sub_nsmul_simpleRoot_apply]
    have hj := hk j
    split_ifs with h1 h2
    · subst h1; omega
    · subst h2; omega
    · exact hj

theorem weightPairing_eq_toNat_sub {m n : ℕ} {k : GlWeight m} (hk : IsNBounded n k)
    (i : Fin (m - 1)) :
    weightPairing k i =
      ((k ⟨i.val, by omega⟩).toNat : ℤ) - ((k ⟨i.val + 1, by omega⟩).toNat : ℤ) := by
  rw [weightPairing, toNat_cast_of_isNBounded hk, toNat_cast_of_isNBounded hk]

theorem dotNBounded_ofWeight_eq (K : Type u) [Field K] (q : K) {m n : ℕ}
    {k l : GlWeight m} (h : k = l) (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (DotUqGlNBounded.ofWeight k hk : DotUqGlNBounded K q m n) =
      DotUqGlNBounded.ofWeight l hl := by
  subst h; rfl

theorem eqToIso_hom_comp_hom {C : Type*} [Category* C] {X Y Z : C}
    (h1 : X = Y) (h2 : Y = Z) :
    (eqToIso h1).hom ≫ (eqToIso h2).hom = (eqToIso (h1.trans h2)).hom := by
  subst h1 h2; simp

end WeightArith

/-! ### 2. `ladderToSpider` and Relation Vanishing -/

section PsiFunctor

variable {K : Type u} [Field K] {q : K}

/-- Generating data for the $K$-linear functor `ladderToSpider : LadderCat K m n ⥤ Spider K q n`
sending $\underline{k}$ to `spiderUpTensor K q n (fun j ↦ (k j).toNat)`. -/
@[expose]
def ladderToSpiderData (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderCat.LiftData K m n (Spider K q n) where
  obj k _ := spiderUpTensor K q n (fun j ↦ (k j).toNat)
  mapF i r k hk hl :=
    spiderTensorLadderF K q n (fun j ↦ (k j).toNat) i r ≫
      (eqToIso (congrArg (spiderUpTensor K q n) (toNat_add_nsmul_simpleRoot hk hl).symm)).hom
  mapE i r k hk hl :=
    spiderTensorLadderE K q n (fun j ↦ (k j).toNat) i r ≫
      (eqToIso (congrArg (spiderUpTensor K q n) (toNat_sub_nsmul_simpleRoot hk hl).symm)).hom

/-- The $K$-linear functor `LadderCat K m n ⥤ Spider K q n` sending elementary ladders to
multi-strand spider ladder webs. -/
@[expose]
def ladderToSpider (K : Type u) [Field K] (q : K) (m n : ℕ) :
    LadderCat K m n ⥤ Spider K q n :=
  LadderCat.lift (ladderToSpiderData K q m n)

instance ladderToSpider_additive (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderToSpider K q m n).Additive :=
  LadderCat.lift_additive _

instance ladderToSpider_linear (K : Type u) [Field K] (q : K) (m n : ℕ) :
    (ladderToSpider K q m n).Linear K :=
  LadderCat.lift_linear _

theorem ladderToSpider_map_rungF {m n : ℕ} (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    (ladderToSpider K q m n).map (LadderCat.rungF i r k hk hl) =
      spiderTensorLadderF K q n (fun j ↦ (k j).toNat) i r ≫
        (eqToIso (congrArg (spiderUpTensor K q n) (toNat_add_nsmul_simpleRoot hk hl).symm)).hom :=
  LadderCat.lift_map_rungF (ladderToSpiderData K q m n) i r k hk hl

theorem ladderToSpider_map_rungE {m n : ℕ} (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    (ladderToSpider K q m n).map (LadderCat.rungE i r k hk hl) =
      spiderTensorLadderE K q n (fun j ↦ (k j).toNat) i r ≫
        (eqToIso (congrArg (spiderUpTensor K q n) (toNat_sub_nsmul_simpleRoot hk hl).symm)).hom :=
  LadderCat.lift_map_rungE (ladderToSpiderData K q m n) i r k hk hl

private theorem ladderToSpider_map_eqToHom {m n : ℕ} {k l : GlWeight m} (h : k = l)
    (hk : IsNBounded n k) (hl : IsNBounded n l) :
    (ladderToSpider K q m n).map (eqToHom (ladder_ofWeight_eq h hk hl)) =
      (eqToIso (congrArg (spiderUpTensor K q n)
        (congrArg (fun w j ↦ (w j).toNat) h))).hom := by
  subst h
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, eqToIso_refl, Iso.refl_hom]; rfl

private theorem eq_spider_hom {m n : ℕ} {k l : GlWeight m} (hk : IsNBounded n k)
    (hl : IsNBounded n l)
    {f g : (ladderToSpider K q m n).obj (LadderCat.ofWeight k hk) ⟶
      (ladderToSpider K q m n).obj (LadderCat.ofWeight l hl)}
    (h : (f : spiderUpTensor K q n (fun j ↦ (k j).toNat) ⟶
      spiderUpTensor K q n (fun j ↦ (l j).toNat)) = g) : f = g := h

private theorem spider_smul_eq {m n : ℕ} {k l : GlWeight m}
    {hk : IsNBounded n k} {hl : IsNBounded n l} (c : K)
    (f : LadderCat.ofWeight k hk ⟶ (LadderCat.ofWeight l hl : LadderCat K m n))
    (f' : spiderUpTensor K q n (fun j ↦ (k j).toNat) ⟶
      spiderUpTensor K q n (fun j ↦ (l j).toNat))
    (hf : (ladderToSpider K q m n).map f = f') :
    (ladderToSpider K q m n).map (c • f) = c • f' := by
  rw [Functor.map_smul, hf]; rfl

private theorem spider_comp_eq {m n : ℕ} {k₁ k₂ k₃ : GlWeight m}
    {hk₁ : IsNBounded n k₁} {hk₂ : IsNBounded n k₂} {hk₃ : IsNBounded n k₃}
    (f : LadderCat.ofWeight k₁ hk₁ ⟶ (LadderCat.ofWeight k₂ hk₂ : LadderCat K m n))
    (g : LadderCat.ofWeight k₂ hk₂ ⟶ (LadderCat.ofWeight k₃ hk₃ : LadderCat K m n))
    (f' : spiderUpTensor K q n (fun j ↦ (k₁ j).toNat) ⟶
      spiderUpTensor K q n (fun j ↦ (k₂ j).toNat))
    (g' : spiderUpTensor K q n (fun j ↦ (k₂ j).toNat) ⟶
      spiderUpTensor K q n (fun j ↦ (k₃ j).toNat))
    (hf : (ladderToSpider K q m n).map f = f') (hg : (ladderToSpider K q m n).map g = g') :
    (ladderToSpider K q m n).map (f ≫ g) = f' ≫ g' := by
  rw [Functor.map_comp, hf, hg]; rfl

private theorem spider_comp3_eq {m n : ℕ} {k₁ k₂ k₃ k₄ : GlWeight m}
    {hk₁ : IsNBounded n k₁} {hk₂ : IsNBounded n k₂}
    {hk₃ : IsNBounded n k₃} {hk₄ : IsNBounded n k₄}
    (f : LadderCat.ofWeight k₁ hk₁ ⟶ (LadderCat.ofWeight k₂ hk₂ : LadderCat K m n))
    (g : LadderCat.ofWeight k₂ hk₂ ⟶ (LadderCat.ofWeight k₃ hk₃ : LadderCat K m n))
    (h : LadderCat.ofWeight k₃ hk₃ ⟶ (LadderCat.ofWeight k₄ hk₄ : LadderCat K m n))
    (f' : spiderUpTensor K q n (fun j ↦ (k₁ j).toNat) ⟶
      spiderUpTensor K q n (fun j ↦ (k₂ j).toNat))
    (g' : spiderUpTensor K q n (fun j ↦ (k₂ j).toNat) ⟶
      spiderUpTensor K q n (fun j ↦ (k₃ j).toNat))
    (h' : spiderUpTensor K q n (fun j ↦ (k₃ j).toNat) ⟶
      spiderUpTensor K q n (fun j ↦ (k₄ j).toNat))
    (hf : (ladderToSpider K q m n).map f = f') (hg : (ladderToSpider K q m n).map g = g')
    (hh : (ladderToSpider K q m n).map h = h') :
    (ladderToSpider K q m n).map (f ≫ g ≫ h) = f' ≫ g' ≫ h' := by
  rw [Functor.map_comp, Functor.map_comp, hf, hg, hh]; rfl

private theorem spiderTensorLadderF_eq_conj {n m : ℕ} {k₁ k₂ : Fin m → ℕ} (hk : k₁ = k₂)
    (p : Fin (m - 1)) (r : ℕ) :
    (eqToIso (congrArg (spiderUpTensor K q n) hk)).hom ≫
      spiderTensorLadderF K q n k₂ p r =
    spiderTensorLadderF K q n k₁ p r ≫
      (eqToIso (congrArg (spiderUpTensor K q n)
        (congrArg (fun k ↦ natWeightAddR k p r) hk))).hom := by
  subst hk; simp

private theorem spiderTensorLadderE_eq_conj {n m : ℕ} {k₁ k₂ : Fin m → ℕ} (hk : k₁ = k₂)
    (p : Fin (m - 1)) (r : ℕ) :
    (eqToIso (congrArg (spiderUpTensor K q n) hk)).hom ≫
      spiderTensorLadderE K q n k₂ p r =
    spiderTensorLadderE K q n k₁ p r ≫
      (eqToIso (congrArg (spiderUpTensor K q n)
        (congrArg (fun k ↦ natWeightSubR k p r) hk))).hom := by
  subst hk; simp

private theorem ladderToSpider_vanishes_switch (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - s • simpleRoot i + r • simpleRoot i)) :
    (ladderToSpider K q m n).map
      ((if hmid : IsNBounded n (k - s • simpleRoot i) then
          LadderCat.rungE i s k hk hmid ≫ LadderCat.rungF i r (k - s • simpleRoot i) hmid hl
        else 0) -
        ∑ t ∈ Finset.range (min r s + 1),
          qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
            (if ht : t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i) then
              LadderCat.rungF i (r - t) k hk ht.right.right ≫
              LadderCat.rungE i (s - t) (k + (r - t) • simpleRoot i) ht.right.right
                (isNBounded_of_eq (by
                  ext j; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                    Pi.natCast_apply]
                  rw [Nat.cast_sub ht.left, Nat.cast_sub ht.right.left]; ring) hl) ≫
              eqToHom (ladder_ofWeight_eq (by
                ext j; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply,
                  Pi.natCast_apply]
                rw [Nat.cast_sub ht.left, Nat.cast_sub ht.right.left]; ring) _ hl)
            else 0)) = 0 := by
  rw [Functor.map_sub, sub_eq_zero]
  let kn : Fin m → ℕ := fun j ↦ (k j).toNat
  let ln : Fin m → ℕ := fun j ↦ ((k - s • simpleRoot i + r • simpleRoot i) j).toNat
  have hkn : ∀ j, kn j ≤ n := toNat_le_of_isNBounded hk
  have hln_def : ∀ j, ln j =
      if j = ⟨i.val + 1, by omega⟩ then ((kn j : ℤ) + s - r).toNat
      else if j = ⟨i.val, by omega⟩ then ((kn j : ℤ) - s + r).toNat
      else kn j := by
    intro j
    dsimp only [ln]
    rw [add_nsmul_simpleRoot_apply, sub_nsmul_simpleRoot_apply]
    have hj := toNat_cast_of_isNBounded hk j
    rw [← hj]
    have hne : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
      intro heq; simp only [Fin.mk.injEq] at heq; omega
    by_cases h1 : j = ⟨i.val + 1, by omega⟩
    · simp only [h1, hne.symm, ↓reduceIte, kn]
    · by_cases h2 : j = ⟨i.val, by omega⟩
      · simp only [h2, hne, ↓reduceIte, kn]
      · simp only [h1, h2, ↓reduceIte, kn, Int.toNat_natCast]
  have hkr0 : (0 : ℤ) ≤ (kn ⟨i.val, by omega⟩ : ℤ) - s + r := by
    have h0 := (hl ⟨i.val, by omega⟩).left
    rw [add_nsmul_simpleRoot_apply, sub_nsmul_simpleRoot_apply] at h0
    simp only [↓reduceIte] at h0
    have := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
    dsimp only [kn]; omega
  have hkrn : (kn ⟨i.val, by omega⟩ : ℤ) - s + r ≤ n := by
    have h0 := (hl ⟨i.val, by omega⟩).right
    rw [add_nsmul_simpleRoot_apply, sub_nsmul_simpleRoot_apply] at h0
    simp only [↓reduceIte] at h0
    have := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
    dsimp only [kn]; omega
  have hls0 : (0 : ℤ) ≤ (kn ⟨i.val + 1, by omega⟩ : ℤ) + s - r := by
    have h0 := (hl ⟨i.val + 1, by omega⟩).left
    rw [add_nsmul_simpleRoot_apply, sub_nsmul_simpleRoot_apply] at h0
    have hne : (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val, by omega⟩ := by
      intro heq; simp only [Fin.mk.injEq] at heq; omega
    simp only [hne, ↓reduceIte] at h0
    have := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
    dsimp only [kn]; omega
  have hlsn : (kn ⟨i.val + 1, by omega⟩ : ℤ) + s - r ≤ n := by
    have h0 := (hl ⟨i.val + 1, by omega⟩).right
    rw [add_nsmul_simpleRoot_apply, sub_nsmul_simpleRoot_apply] at h0
    have hne : (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val, by omega⟩ := by
      intro heq; simp only [Fin.mk.injEq] at heq; omega
    simp only [hne, ↓reduceIte] at h0
    have := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
    dsimp only [kn]; omega
  have hsw := spiderTensorLadder_switch (K := K) (q := q) hq kn ln hkn i r s
    hln_def hkr0 hkrn hls0 hlsn
  have hLHS : (ladderToSpider K q m n).map
      (if hmid : IsNBounded n (k - s • simpleRoot i) then
        LadderCat.rungE i s k hk hmid ≫ LadderCat.rungF i r (k - s • simpleRoot i) hmid hl
      else 0) =
      if hmid : s ≤ kn ⟨i.val, by omega⟩ ∧ kn ⟨i.val + 1, by omega⟩ + s ≤ n then
        spiderTensorLadderE K q n kn i s ≫
          spiderTensorLadderF K q n (natWeightSubR kn i s) i r ≫
          (eqToIso (congrArg (spiderUpTensor K q n)
            (natWeight_switch_lhs_eq hln_def hmid.left hls0))).hom
      else 0 := by
    by_cases hmid : IsNBounded n (k - s • simpleRoot i)
    · have hmid' : s ≤ kn ⟨i.val, by omega⟩ ∧ kn ⟨i.val + 1, by omega⟩ + s ≤ n :=
        (isNBounded_sub_nsmul_iff hk i s).mp hmid
      rw [dite_eq_left_of_eq_true (eq_true hmid), dite_eq_left_of_eq_true (eq_true hmid'),
        Functor.map_comp, ladderToSpider_map_rungE, ladderToSpider_map_rungF]
      dsimp only [ladderToSpider, LadderCat.lift, ladderToSpiderData, LadderCat.ofWeight]
      rw [Category.assoc, ← Category.assoc (eqToIso _).hom,
        spiderTensorLadderF_eq_conj (toNat_sub_nsmul_simpleRoot hk hmid).symm i r,
        Category.assoc, eqToIso_hom_comp_hom]
    · have hmid' : ¬ (s ≤ kn ⟨i.val, by omega⟩ ∧ kn ⟨i.val + 1, by omega⟩ + s ≤ n) :=
        fun h ↦ hmid ((isNBounded_sub_nsmul_iff hk i s).mpr h)
      rw [dite_eq_right_of_eq_false (eq_false hmid),
        dite_eq_right_of_eq_false (eq_false hmid'), Functor.map_zero]; rfl
  rw [hLHS, hsw, Functor.map_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Functor.map_smul, weightPairing_eq_toNat_sub hk i]
  by_cases ht : t ≤ r ∧ t ≤ s ∧ IsNBounded n (k + (r - t) • simpleRoot i)
  · have ht' : t ≤ min r s ∧ r - t ≤ kn ⟨i.val + 1, by omega⟩ ∧
        kn ⟨i.val, by omega⟩ + (r - t) ≤ n :=
      ⟨le_min ht.left ht.right.left, (isNBounded_add_nsmul_iff hk i (r - t)).mp ht.right.right⟩
    rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ht')]
    congr 1
    rw [spider_comp3_eq _ _ _ _ _ _ (ladderToSpider_map_rungF _ _ _ _ _)
      (ladderToSpider_map_rungE _ _ _ _ _) (ladderToSpider_map_eqToHom (by
        ext j; simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
        rw [Nat.cast_sub ht.left, Nat.cast_sub ht.right.left]; ring) _ _)]
    refine eq_spider_hom hk hl ?_
    simp only [Category.assoc]
    rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderE _ _ _ _ _ _),
      spiderTensorLadderE_eq_conj (toNat_add_nsmul_simpleRoot hk ht.right.right).symm i (s - t),
      Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom]
  · have ht' : ¬ (t ≤ min r s ∧ r - t ≤ kn ⟨i.val + 1, by omega⟩ ∧
        kn ⟨i.val, by omega⟩ + (r - t) ≤ n) := fun h ↦
      ht ⟨le_trans h.left (min_le_left _ _), le_trans h.left (min_le_right _ _),
        (isNBounded_add_nsmul_iff hk i (r - t)).mpr h.right⟩
    rw [dite_eq_right_of_eq_false (eq_false ht), dite_eq_right_of_eq_false (eq_false ht'),
      Functor.map_zero, smul_zero]; rfl

private theorem comm_EF_bounds {m n : ℕ} {i j : Fin (m - 1)} (hne : i ≠ j)
    (r s : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k - s • simpleRoot j + r • simpleRoot i)) :
    s ≤ (k ⟨j.val, by omega⟩).toNat ∧ (k ⟨j.val + 1, by omega⟩).toNat + s ≤ n ∧
      r ≤ (k ⟨i.val + 1, by omega⟩).toNat ∧ (k ⟨i.val, by omega⟩).toNat + r ≤ n ∧
      (i.val + 1 = j.val → r + s ≤ (k ⟨i.val + 1, by omega⟩).toNat) ∧
      (j.val + 1 = i.val → (k ⟨j.val + 1, by omega⟩).toNat + r + s ≤ n) := by
  have hne_val : i.val ≠ j.val := fun h ↦ hne (Fin.ext h)
  have hi0 := hl ⟨i.val, by omega⟩
  have hi1 := hl ⟨i.val + 1, by omega⟩
  have hj0 := hl ⟨j.val, by omega⟩
  have hj1 := hl ⟨j.val + 1, by omega⟩
  rw [add_nsmul_simpleRoot_apply, sub_nsmul_simpleRoot_apply] at hi0 hi1 hj0 hj1
  have hki0 := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
  have hki1 := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
  have hkj0 := toNat_cast_of_isNBounded hk ⟨j.val, by omega⟩
  have hkj1 := toNat_cast_of_isNBounded hk ⟨j.val + 1, by omega⟩
  have e_ii1 : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have e_jj1 : (⟨j.val, by omega⟩ : Fin m) ≠ ⟨j.val + 1, by omega⟩ := by
    intro h; simp only [Fin.mk.injEq] at h; omega
  have e_ij : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨j.val, by omega⟩ := by
    intro h; apply hne_val; simpa [Fin.ext_iff] using h
  by_cases c1 : i.val + 1 = j.val
  · have hkv : k ⟨i.val + 1, by omega⟩ = k ⟨j.val, by omega⟩ := congrArg k (Fin.ext c1)
    have e1 : (⟨i.val + 1, by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := Fin.ext c1
    have e2 : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨j.val + 1, by omega⟩ := by
      intro h; simp only [Fin.mk.injEq] at h; omega
    have e3 : (⟨j.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
      intro h; simp only [Fin.mk.injEq] at h; omega
    simp only [e1, e2, e2.symm, e_jj1.symm, e_ij, e_ij.symm, ↓reduceIte] at hi0 hi1 hj0 hj1
    exact ⟨by omega, by omega, by omega, by omega, fun _ ↦ by omega, fun h ↦ by omega⟩
  · by_cases c2 : j.val + 1 = i.val
    · have hkv : k ⟨j.val + 1, by omega⟩ = k ⟨i.val, by omega⟩ := congrArg k (Fin.ext c2)
      have e1 : (⟨j.val + 1, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ := Fin.ext c2
      have e2 : (⟨j.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; simp only [Fin.mk.injEq] at h; omega
      simp only [e1, e2, e2.symm, e_ii1.symm, e_ij, e_ij.symm, ↓reduceIte] at hi0 hi1 hj0 hj1
      exact ⟨by omega, by omega, by omega, by omega, fun h ↦ by omega, fun _ ↦ by omega⟩
    · have e1 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨j.val, by omega⟩ := by
        intro h; apply c1; simpa [Fin.ext_iff] using h
      have e2 : (⟨j.val + 1, by omega⟩ : Fin m) ≠ ⟨i.val, by omega⟩ := by
        intro h; apply c2; simpa [Fin.ext_iff] using h
      have e3 : (⟨i.val + 1, by omega⟩ : Fin m) ≠ ⟨j.val + 1, by omega⟩ := by
        intro h; apply hne_val; simp only [Fin.mk.injEq] at h; omega
      simp only [e1, e1.symm, e2, e2.symm, e3, e3.symm, e_ii1.symm, e_jj1.symm,
        e_ij, e_ij.symm, ↓reduceIte] at hi0 hi1 hj0 hj1
      exact ⟨by omega, by omega, by omega, by omega, fun h ↦ absurd h c1, fun h ↦ absurd h c2⟩

private theorem ladderToSpider_vanishes_comm_EF {m n : ℕ} {i j : Fin (m - 1)} (hne : i ≠ j)
    (r s : ℕ) (k : GlWeight m) (hk : IsNBounded n k)
    (hl : IsNBounded n (k - s • simpleRoot j + r • simpleRoot i)) :
    (ladderToSpider K q m n).map
      ((if h1 : IsNBounded n (k - s • simpleRoot j) then
          LadderCat.rungE j s k hk h1 ≫ LadderCat.rungF i r (k - s • simpleRoot j) h1 hl
        else 0) -
        (if h2 : IsNBounded n (k + r • simpleRoot i) then
          LadderCat.rungF i r k hk h2 ≫
            LadderCat.rungE j s (k + r • simpleRoot i) h2
              (isNBounded_of_eq (by abel) hl) ≫
            eqToHom (ladder_ofWeight_eq (by abel) _ hl)
        else 0)) = 0 := by
  rw [Functor.map_sub, sub_eq_zero]
  let kn : Fin m → ℕ := fun x ↦ (k x).toNat
  have hkn : ∀ x, kn x ≤ n := toNat_le_of_isNBounded hk
  have h1 := comm_EF_bounds hne r s k hk hl
  have hm1 : IsNBounded n (k - s • simpleRoot j) :=
    (isNBounded_sub_nsmul_iff hk j s).mpr ⟨h1.left, h1.right.left⟩
  have hm2 : IsNBounded n (k + r • simpleRoot i) :=
    (isNBounded_add_nsmul_iff hk i r).mpr ⟨h1.right.right.left, h1.right.right.right.left⟩
  rw [dite_eq_left_of_eq_true (eq_true hm1), dite_eq_left_of_eq_true (eq_true hm2),
    spider_comp_eq _ _ _ _ (ladderToSpider_map_rungE _ _ _ _ _)
      (ladderToSpider_map_rungF _ _ _ _ _),
    spider_comp3_eq _ _ _ _ _ _ (ladderToSpider_map_rungF _ _ _ _ _)
      (ladderToSpider_map_rungE _ _ _ _ _)
      (ladderToSpider_map_eqToHom (by abel) _ _)]
  refine eq_spider_hom hk hl ?_
  simp only [Category.assoc]
  rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderF _ _ _ _ _ _),
    spiderTensorLadderF_eq_conj (toNat_sub_nsmul_simpleRoot hk hm1).symm i r,
    Category.assoc, eqToIso_hom_comp_hom,
    ← Category.assoc (eqToIso _).hom (spiderTensorLadderE _ _ _ _ _ _),
    spiderTensorLadderE_eq_conj (toNat_add_nsmul_simpleRoot hk hm2).symm j s,
    Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom]
  have hcomm := spiderTensorLadder_comm_EF (K := K) (q := q) kn hkn i j hne r s
    h1.left h1.right.left h1.right.right.left h1.right.right.right.left
    h1.right.right.right.right.left h1.right.right.right.right.right
  rw [← Category.assoc (spiderTensorLadderE _ _ _ _ _ _), hcomm, Category.assoc, Category.assoc,
    eqToIso_hom_comp_hom]

private theorem ladderToSpider_vanishes_serre_F (hq : IsGenericQuantumParameter q) {m n : ℕ}
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m)
    (hk : IsNBounded n k)
    (hl : IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i)) :
    (ladderToSpider K q m n).map
      ((if h1 : IsNBounded n (k + 1 • simpleRoot i) ∧
            IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j) then
          LadderCat.rungF i 1 k hk h1.left ≫
            LadderCat.rungF j 1 (k + 1 • simpleRoot i) h1.left h1.right ≫
            LadderCat.rungF i 1 (k + 1 • simpleRoot i + 1 • simpleRoot j) h1.right hl
        else 0) -
        ((if h2 : IsNBounded n (k + 1 • simpleRoot j) then
            LadderCat.rungF j 1 k hk h2 ≫
              LadderCat.rungF i 2 (k + 1 • simpleRoot j) h2
                (isNBounded_of_eq (by abel) hl) ≫
              eqToHom (ladder_ofWeight_eq (by abel) _ hl)
          else 0) +
          (if h3 : IsNBounded n (k + 2 • simpleRoot i) then
            LadderCat.rungF i 2 k hk h3 ≫
              LadderCat.rungF j 1 (k + 2 • simpleRoot i) h3
                (isNBounded_of_eq (by abel) hl) ≫
              eqToHom (ladder_ofWeight_eq (by abel) _ hl)
          else 0))) = 0 := by
  rw [Functor.map_sub, sub_eq_zero]
  let kn : Fin m → ℕ := fun x ↦ (k x).toNat
  have hkn : ∀ x, kn x ≤ n := toNat_le_of_isNBounded hk
  have hbd : i.val + 1 = j.val →
      kn ⟨i.val, by omega⟩ + 2 ≤ n ∧ 1 ≤ kn ⟨i.val + 1, by omega⟩ ∧
        1 ≤ kn ⟨j.val + 1, by omega⟩ := by
    intro heq
    have h0 := hl ⟨i.val, by omega⟩
    have h1 := hl ⟨i.val + 1, by omega⟩
    have h2 := hl ⟨j.val + 1, by omega⟩
    simp only [add_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1 h2
    have hk0 := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
    have hk1 := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
    have hk2 := toNat_cast_of_isNBounded hk ⟨j.val + 1, by omega⟩
    dsimp only [kn]; split_ifs at h0 h1 h2 <;> omega
  have hbd' : j.val + 1 = i.val →
      kn ⟨j.val, by omega⟩ + 1 ≤ n ∧ kn ⟨i.val, by omega⟩ + 1 ≤ n ∧
        2 ≤ kn ⟨i.val + 1, by omega⟩ := by
    intro heq
    have h0 := hl ⟨j.val, by omega⟩
    have h1 := hl ⟨i.val, by omega⟩
    have h2 := hl ⟨i.val + 1, by omega⟩
    simp only [add_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1 h2
    have hk0 := toNat_cast_of_isNBounded hk ⟨j.val, by omega⟩
    have hk1 := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
    have hk2 := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
    dsimp only [kn]; split_ifs at h0 h1 h2 <;> omega
  have hm1 : IsNBounded n (k + 1 • simpleRoot i) := by
    rw [isNBounded_add_nsmul_iff hk i 1]
    rcases hadj with heq | heq
    · have := hbd heq; dsimp only [kn] at this; omega
    · have := hbd' heq; dsimp only [kn] at this; omega
  have hm2 : IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j) := by
    rw [isNBounded_add_nsmul_iff hm1 j 1]
    have h1 := toNat_add_nsmul_simpleRoot hk hm1
    have h1_apply : ∀ x, ((k + 1 • simpleRoot i) x).toNat = natWeightAddR kn i 1 x :=
      fun x ↦ congrFun h1 x
    rw [h1_apply, h1_apply, natWeightAddR_apply, natWeightAddR_apply]
    rcases hadj with heq | heq
    · have := hbd heq
      have := hkn ⟨i.val + 1, by omega⟩
      have heqk : kn ⟨i.val + 1, by omega⟩ = kn ⟨j.val, by omega⟩ := congrArg kn (Fin.ext heq)
      simp only [Fin.ext_iff]; split_ifs <;> omega
    · have := hbd' heq
      have := hkn ⟨j.val + 1, by omega⟩
      have heqk : kn ⟨j.val + 1, by omega⟩ = kn ⟨i.val, by omega⟩ := congrArg kn (Fin.ext heq)
      simp only [Fin.ext_iff]; split_ifs <;> omega
  have h1 : IsNBounded n (k + 1 • simpleRoot i) ∧
      IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j) := ⟨hm1, hm2⟩
  have hLHS : (ladderToSpider K q m n).map
      (if h1 : IsNBounded n (k + 1 • simpleRoot i) ∧
          IsNBounded n (k + 1 • simpleRoot i + 1 • simpleRoot j) then
        LadderCat.rungF i 1 k hk h1.left ≫
          LadderCat.rungF j 1 (k + 1 • simpleRoot i) h1.left h1.right ≫
          LadderCat.rungF i 1 (k + 1 • simpleRoot i + 1 • simpleRoot j) h1.right hl
      else 0) =
      (spiderTensorLadderF K q n kn i 1 ≫
        spiderTensorLadderF K q n (natWeightAddR kn i 1) j 1 ≫
        spiderTensorLadderF K q n (natWeightAddR (natWeightAddR kn i 1) j 1) i 1) ≫
      (eqToIso (congrArg (spiderUpTensor K q n)
        (show natWeightAddR (natWeightAddR (natWeightAddR kn i 1) j 1) i 1 =
          fun x ↦ ((k + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i) x).toNat by
          rw [← toNat_add_nsmul_simpleRoot hk hm1, ← toNat_add_nsmul_simpleRoot hm1 hm2,
            ← toNat_add_nsmul_simpleRoot hm2 hl]))).hom := by
    rw [dite_eq_left_of_eq_true (eq_true h1),
      spider_comp3_eq _ _ _ _ _ _ (ladderToSpider_map_rungF _ _ _ _ _)
        (ladderToSpider_map_rungF _ _ _ _ _) (ladderToSpider_map_rungF _ _ _ _ _)]
    refine eq_spider_hom hk hl ?_
    simp only [Category.assoc]
    rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderF _ _ _ _ i 1),
      spiderTensorLadderF_eq_conj (toNat_add_nsmul_simpleRoot hm1 hm2).symm i 1,
      ← Category.assoc (eqToIso _).hom (spiderTensorLadderF _ _ _ _ j 1),
      spiderTensorLadderF_eq_conj (toNat_add_nsmul_simpleRoot hk hm1).symm j 1,
      Category.assoc, Category.assoc,
      ← Category.assoc (eqToIso _).hom (spiderTensorLadderF _ _ _ _ i 1),
      spiderTensorLadderF_eq_conj
        (congrArg (fun w ↦ natWeightAddR w j 1) (toNat_add_nsmul_simpleRoot hk hm1).symm) i 1,
      Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom]
  rw [hLHS, Functor.map_add]
  have hser := spiderTensorLadder_serre_F (K := K) (q := q) hq kn hkn i j hadj hbd hbd'
  rw [hser, Preadditive.add_comp]
  congr 1
  · by_cases h2 : IsNBounded n (k + 1 • simpleRoot j)
    · have h2' : 1 ≤ kn ⟨j.val + 1, by omega⟩ ∧ kn ⟨j.val, by omega⟩ + 1 ≤ n :=
        (isNBounded_add_nsmul_iff hk j 1).mp h2
      rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2'),
        spider_comp3_eq _ _ _ _ _ _ (ladderToSpider_map_rungF _ _ _ _ _)
          (ladderToSpider_map_rungF _ _ _ _ _)
          (ladderToSpider_map_eqToHom (by abel) _ _)]
      refine eq_spider_hom hk hl ?_
      simp only [Category.assoc]
      rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderF _ _ _ _ i 2),
        spiderTensorLadderF_eq_conj (toNat_add_nsmul_simpleRoot hk h2).symm i 2,
        Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom]
    · have h2' : ¬ (1 ≤ kn ⟨j.val + 1, by omega⟩ ∧ kn ⟨j.val, by omega⟩ + 1 ≤ n) :=
        fun h ↦ h2 ((isNBounded_add_nsmul_iff hk j 1).mpr h)
      rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h2'),
        Functor.map_zero, Limits.zero_comp]; rfl
  · by_cases h3 : IsNBounded n (k + 2 • simpleRoot i)
    · have h3' : 2 ≤ kn ⟨i.val + 1, by omega⟩ ∧ kn ⟨i.val, by omega⟩ + 2 ≤ n :=
        (isNBounded_add_nsmul_iff hk i 2).mp h3
      rw [dite_eq_left_of_eq_true (eq_true h3), dite_eq_left_of_eq_true (eq_true h3'),
        spider_comp3_eq _ _ _ _ _ _ (ladderToSpider_map_rungF _ _ _ _ _)
          (ladderToSpider_map_rungF _ _ _ _ _)
          (ladderToSpider_map_eqToHom (by abel) _ _)]
      refine eq_spider_hom hk hl ?_
      simp only [Category.assoc]
      rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderF _ _ _ _ j 1),
        spiderTensorLadderF_eq_conj (toNat_add_nsmul_simpleRoot hk h3).symm j 1,
        Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom]
    · have h3' : ¬ (2 ≤ kn ⟨i.val + 1, by omega⟩ ∧ kn ⟨i.val, by omega⟩ + 2 ≤ n) :=
        fun h ↦ h3 ((isNBounded_add_nsmul_iff hk i 2).mpr h)
      rw [dite_eq_right_of_eq_false (eq_false h3), dite_eq_right_of_eq_false (eq_false h3'),
        Functor.map_zero, Limits.zero_comp]; rfl

private theorem ladderToSpider_vanishes_serre_E (hq : IsGenericQuantumParameter q) {m n : ℕ}
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m)
    (hk : IsNBounded n k)
    (hl : IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i)) :
    (ladderToSpider K q m n).map
      ((if h1 : IsNBounded n (k - 1 • simpleRoot i) ∧
            IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j) then
          LadderCat.rungE i 1 k hk h1.left ≫
            LadderCat.rungE j 1 (k - 1 • simpleRoot i) h1.left h1.right ≫
            LadderCat.rungE i 1 (k - 1 • simpleRoot i - 1 • simpleRoot j) h1.right hl
        else 0) -
        ((if h2 : IsNBounded n (k - 1 • simpleRoot j) then
            LadderCat.rungE j 1 k hk h2 ≫
              LadderCat.rungE i 2 (k - 1 • simpleRoot j) h2
                (isNBounded_of_eq (by abel) hl) ≫
              eqToHom (ladder_ofWeight_eq (by abel) _ hl)
          else 0) +
          (if h3 : IsNBounded n (k - 2 • simpleRoot i) then
            LadderCat.rungE i 2 k hk h3 ≫
              LadderCat.rungE j 1 (k - 2 • simpleRoot i) h3
                (isNBounded_of_eq (by abel) hl) ≫
              eqToHom (ladder_ofWeight_eq (by abel) _ hl)
          else 0))) = 0 := by
  rw [Functor.map_sub, sub_eq_zero]
  let kn : Fin m → ℕ := fun x ↦ (k x).toNat
  have hkn : ∀ x, kn x ≤ n := toNat_le_of_isNBounded hk
  have hbd : i.val + 1 = j.val →
      2 ≤ kn ⟨i.val, by omega⟩ ∧ kn ⟨i.val + 1, by omega⟩ + 1 ≤ n ∧
        kn ⟨j.val + 1, by omega⟩ + 1 ≤ n := by
    intro heq
    have h0 := hl ⟨i.val, by omega⟩
    have h1 := hl ⟨i.val + 1, by omega⟩
    have h2 := hl ⟨j.val + 1, by omega⟩
    simp only [sub_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1 h2
    have hk0 := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
    have hk1 := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
    have hk2 := toNat_cast_of_isNBounded hk ⟨j.val + 1, by omega⟩
    dsimp only [kn]; split_ifs at h0 h1 h2 <;> omega
  have hbd' : j.val + 1 = i.val →
      1 ≤ kn ⟨j.val, by omega⟩ ∧ 1 ≤ kn ⟨i.val, by omega⟩ ∧ kn ⟨i.val + 1, by omega⟩ + 2 ≤ n := by
    intro heq
    have h0 := hl ⟨j.val, by omega⟩
    have h1 := hl ⟨i.val, by omega⟩
    have h2 := hl ⟨i.val + 1, by omega⟩
    simp only [sub_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1 h2
    have hk0 := toNat_cast_of_isNBounded hk ⟨j.val, by omega⟩
    have hk1 := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
    have hk2 := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
    dsimp only [kn]; split_ifs at h0 h1 h2 <;> omega
  have hm1 : IsNBounded n (k - 1 • simpleRoot i) := by
    rw [isNBounded_sub_nsmul_iff hk i 1]
    rcases hadj with heq | heq
    · have := hbd heq; dsimp only [kn] at this; omega
    · have := hbd' heq; dsimp only [kn] at this; omega
  have hm2 : IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j) := by
    rw [isNBounded_sub_nsmul_iff hm1 j 1]
    have h1 := toNat_sub_nsmul_simpleRoot hk hm1
    have h1_apply : ∀ x, ((k - 1 • simpleRoot i) x).toNat = natWeightSubR kn i 1 x :=
      fun x ↦ congrFun h1 x
    rw [h1_apply, h1_apply, natWeightSubR_apply, natWeightSubR_apply]
    rcases hadj with heq | heq
    · have := hbd heq
      have := hkn ⟨i.val + 1, by omega⟩
      have heqk : kn ⟨i.val + 1, by omega⟩ = kn ⟨j.val, by omega⟩ := congrArg kn (Fin.ext heq)
      simp only [Fin.ext_iff]; split_ifs <;> omega
    · have := hbd' heq
      have := hkn ⟨j.val + 1, by omega⟩
      have heqk : kn ⟨j.val + 1, by omega⟩ = kn ⟨i.val, by omega⟩ := congrArg kn (Fin.ext heq)
      simp only [Fin.ext_iff]; split_ifs <;> omega
  have h1 : IsNBounded n (k - 1 • simpleRoot i) ∧
      IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j) := ⟨hm1, hm2⟩
  have hLHS : (ladderToSpider K q m n).map
      (if h1 : IsNBounded n (k - 1 • simpleRoot i) ∧
          IsNBounded n (k - 1 • simpleRoot i - 1 • simpleRoot j) then
        LadderCat.rungE i 1 k hk h1.left ≫
          LadderCat.rungE j 1 (k - 1 • simpleRoot i) h1.left h1.right ≫
          LadderCat.rungE i 1 (k - 1 • simpleRoot i - 1 • simpleRoot j) h1.right hl
      else 0) =
      (spiderTensorLadderE K q n kn i 1 ≫
        spiderTensorLadderE K q n (natWeightSubR kn i 1) j 1 ≫
        spiderTensorLadderE K q n (natWeightSubR (natWeightSubR kn i 1) j 1) i 1) ≫
      (eqToIso (congrArg (spiderUpTensor K q n)
        (show natWeightSubR (natWeightSubR (natWeightSubR kn i 1) j 1) i 1 =
          fun x ↦ ((k - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i) x).toNat by
          rw [← toNat_sub_nsmul_simpleRoot hk hm1, ← toNat_sub_nsmul_simpleRoot hm1 hm2,
            ← toNat_sub_nsmul_simpleRoot hm2 hl]))).hom := by
    rw [dite_eq_left_of_eq_true (eq_true h1),
      spider_comp3_eq _ _ _ _ _ _ (ladderToSpider_map_rungE _ _ _ _ _)
        (ladderToSpider_map_rungE _ _ _ _ _) (ladderToSpider_map_rungE _ _ _ _ _)]
    refine eq_spider_hom hk hl ?_
    simp only [Category.assoc]
    rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderE _ _ _ _ i 1),
      spiderTensorLadderE_eq_conj (toNat_sub_nsmul_simpleRoot hm1 hm2).symm i 1,
      ← Category.assoc (eqToIso _).hom (spiderTensorLadderE _ _ _ _ j 1),
      spiderTensorLadderE_eq_conj (toNat_sub_nsmul_simpleRoot hk hm1).symm j 1,
      Category.assoc, Category.assoc,
      ← Category.assoc (eqToIso _).hom (spiderTensorLadderE _ _ _ _ i 1),
      spiderTensorLadderE_eq_conj
        (congrArg (fun w ↦ natWeightSubR w j 1) (toNat_sub_nsmul_simpleRoot hk hm1).symm) i 1,
      Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom]
  rw [hLHS, Functor.map_add]
  have hser := spiderTensorLadder_serre_E (K := K) (q := q) hq kn hkn i j hadj hbd hbd'
  rw [hser, Preadditive.add_comp]
  congr 1
  · by_cases h2 : IsNBounded n (k - 1 • simpleRoot j)
    · have h2' : 1 ≤ kn ⟨j.val, by omega⟩ ∧ kn ⟨j.val + 1, by omega⟩ + 1 ≤ n :=
        (isNBounded_sub_nsmul_iff hk j 1).mp h2
      rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h2'),
        spider_comp3_eq _ _ _ _ _ _ (ladderToSpider_map_rungE _ _ _ _ _)
          (ladderToSpider_map_rungE _ _ _ _ _)
          (ladderToSpider_map_eqToHom (by abel) _ _)]
      refine eq_spider_hom hk hl ?_
      simp only [Category.assoc]
      rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderE _ _ _ _ i 2),
        spiderTensorLadderE_eq_conj (toNat_sub_nsmul_simpleRoot hk h2).symm i 2,
        Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom]
    · have h2' : ¬ (1 ≤ kn ⟨j.val, by omega⟩ ∧ kn ⟨j.val + 1, by omega⟩ + 1 ≤ n) :=
        fun h ↦ h2 ((isNBounded_sub_nsmul_iff hk j 1).mpr h)
      rw [dite_eq_right_of_eq_false (eq_false h2), dite_eq_right_of_eq_false (eq_false h2'),
        Functor.map_zero, Limits.zero_comp]; rfl
  · by_cases h3 : IsNBounded n (k - 2 • simpleRoot i)
    · have h3' : 2 ≤ kn ⟨i.val, by omega⟩ ∧ kn ⟨i.val + 1, by omega⟩ + 2 ≤ n :=
        (isNBounded_sub_nsmul_iff hk i 2).mp h3
      rw [dite_eq_left_of_eq_true (eq_true h3), dite_eq_left_of_eq_true (eq_true h3'),
        spider_comp3_eq _ _ _ _ _ _ (ladderToSpider_map_rungE _ _ _ _ _)
          (ladderToSpider_map_rungE _ _ _ _ _)
          (ladderToSpider_map_eqToHom (by abel) _ _)]
      refine eq_spider_hom hk hl ?_
      simp only [Category.assoc]
      rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderE _ _ _ _ j 1),
        spiderTensorLadderE_eq_conj (toNat_sub_nsmul_simpleRoot hk h3).symm j 1,
        Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom]
    · have h3' : ¬ (2 ≤ kn ⟨i.val, by omega⟩ ∧ kn ⟨i.val + 1, by omega⟩ + 2 ≤ n) :=
        fun h ↦ h3 ((isNBounded_sub_nsmul_iff hk i 2).mpr h)
      rw [dite_eq_right_of_eq_false (eq_false h3), dite_eq_right_of_eq_false (eq_false h3'),
        Functor.map_zero, Limits.zero_comp]; rfl

/-- `ladderToSpider` kills every defining relation of `LadderRelPred K q m n`. -/
theorem ladderToSpider_vanishes (hq : IsGenericQuantumParameter q) (m n : ℕ)
    {X Y : LadderCat K m n} {f : X ⟶ Y} (h : LadderRelPred K q m n f) :
    (ladderToSpider K q m n).map f = 0 := by
  cases h with
  | rungF_zero i k hk =>
    rw [Functor.map_sub, sub_eq_zero, CategoryTheory.Functor.map_id,
      spider_comp_eq _ _ _ _ (ladderToSpider_map_rungF _ _ _ _ _)
        (ladderToSpider_map_eqToHom (by simp) _ _),
      spiderTensorLadderF_zero_r (fun j ↦ (k j).toNat) (toNat_le_of_isNBounded hk) i]
    simp only [eqToIso_hom_comp_hom, eqToIso_refl, Iso.refl_hom]; rfl
  | rungE_zero i k hk =>
    rw [Functor.map_sub, sub_eq_zero, CategoryTheory.Functor.map_id,
      spider_comp_eq _ _ _ _ (ladderToSpider_map_rungE _ _ _ _ _)
        (ladderToSpider_map_eqToHom (by simp) _ _),
      spiderTensorLadderE_zero_r (fun j ↦ (k j).toNat) (toNat_le_of_isNBounded hk) i]
    simp only [eqToIso_hom_comp_hom, eqToIso_refl, Iso.refl_hom]; rfl
  | rel_switch i r s k hk hl => exact ladderToSpider_vanishes_switch hq i r s k hk hl
  | rel_comm_EF hne r s k hk hl => exact ladderToSpider_vanishes_comm_EF hne r s k hk hl
  | rel_serre_F hadj k hk hl => exact ladderToSpider_vanishes_serre_F hq hadj k hk hl
  | rel_serre_E hadj k hk hl => exact ladderToSpider_vanishes_serre_E hq hadj k hk hl
  | @rel_comm_F i j hfar r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero]
    let kn : Fin m → ℕ := fun x ↦ (k x).toNat
    have hm1 : IsNBounded n (k + s • simpleRoot j) := by
      rw [isNBounded_add_nsmul_iff hk j s]
      have h0 := hl ⟨j.val, by omega⟩; have h1 := hl ⟨j.val + 1, by omega⟩
      simp only [add_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1
      have := toNat_cast_of_isNBounded hk ⟨j.val, by omega⟩
      have := toNat_cast_of_isNBounded hk ⟨j.val + 1, by omega⟩
      split_ifs at h0 h1 <;> omega
    have hm2 : IsNBounded n (k + r • simpleRoot i) := by
      rw [isNBounded_add_nsmul_iff hk i r]
      have h0 := hl ⟨i.val, by omega⟩; have h1 := hl ⟨i.val + 1, by omega⟩
      simp only [add_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1
      have := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
      have := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
      split_ifs at h0 h1 <;> omega
    rw [dite_eq_left_of_eq_true (eq_true hm1), dite_eq_left_of_eq_true (eq_true hm2),
      spider_comp_eq _ _ _ _ (ladderToSpider_map_rungF _ _ _ _ _)
        (ladderToSpider_map_rungF _ _ _ _ _),
      spider_comp3_eq _ _ _ _ _ _ (ladderToSpider_map_rungF _ _ _ _ _)
        (ladderToSpider_map_rungF _ _ _ _ _)
        (ladderToSpider_map_eqToHom (by abel) _ _)]
    refine eq_spider_hom hk hl ?_
    simp only [Category.assoc]
    rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderF _ _ _ _ i r),
      spiderTensorLadderF_eq_conj (toNat_add_nsmul_simpleRoot hk hm1).symm i r,
      Category.assoc, eqToIso_hom_comp_hom,
      ← Category.assoc (eqToIso _).hom (spiderTensorLadderF _ _ _ _ j s),
      spiderTensorLadderF_eq_conj (toNat_add_nsmul_simpleRoot hk hm2).symm j s,
      Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom,
      ← Category.assoc (spiderTensorLadderF _ _ _ _ _ _),
      spiderTensorLadderF_comm_far kn i j hfar r s, Category.assoc, Category.assoc,
      eqToIso_hom_comp_hom]
  | @rel_comm_E i j hfar r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero]
    let kn : Fin m → ℕ := fun x ↦ (k x).toNat
    have hm1 : IsNBounded n (k - s • simpleRoot j) := by
      rw [isNBounded_sub_nsmul_iff hk j s]
      have h0 := hl ⟨j.val, by omega⟩; have h1 := hl ⟨j.val + 1, by omega⟩
      simp only [sub_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1
      have := toNat_cast_of_isNBounded hk ⟨j.val, by omega⟩
      have := toNat_cast_of_isNBounded hk ⟨j.val + 1, by omega⟩
      split_ifs at h0 h1 <;> omega
    have hm2 : IsNBounded n (k - r • simpleRoot i) := by
      rw [isNBounded_sub_nsmul_iff hk i r]
      have h0 := hl ⟨i.val, by omega⟩; have h1 := hl ⟨i.val + 1, by omega⟩
      simp only [sub_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1
      have := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
      have := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
      split_ifs at h0 h1 <;> omega
    rw [dite_eq_left_of_eq_true (eq_true hm1), dite_eq_left_of_eq_true (eq_true hm2),
      spider_comp_eq _ _ _ _ (ladderToSpider_map_rungE _ _ _ _ _)
        (ladderToSpider_map_rungE _ _ _ _ _),
      spider_comp3_eq _ _ _ _ _ _ (ladderToSpider_map_rungE _ _ _ _ _)
        (ladderToSpider_map_rungE _ _ _ _ _)
        (ladderToSpider_map_eqToHom (by abel) _ _)]
    refine eq_spider_hom hk hl ?_
    simp only [Category.assoc]
    rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderE _ _ _ _ i r),
      spiderTensorLadderE_eq_conj (toNat_sub_nsmul_simpleRoot hk hm1).symm i r,
      Category.assoc, eqToIso_hom_comp_hom,
      ← Category.assoc (eqToIso _).hom (spiderTensorLadderE _ _ _ _ j s),
      spiderTensorLadderE_eq_conj (toNat_sub_nsmul_simpleRoot hk hm2).symm j s,
      Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom,
      ← Category.assoc (spiderTensorLadderE _ _ _ _ _ _),
      spiderTensorLadderE_comm_far kn i j hfar r s, Category.assoc, Category.assoc,
      eqToIso_hom_comp_hom]
  | rel_div_F i r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero]
    let kn : Fin m → ℕ := fun x ↦ (k x).toNat
    have hrs : r + s ≤ kn ⟨i.val + 1, by omega⟩ ∧ kn ⟨i.val, by omega⟩ + (r + s) ≤ n := by
      have h0 := hl ⟨i.val, by omega⟩; have h1 := hl ⟨i.val + 1, by omega⟩
      simp only [add_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1
      have := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
      have := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
      dsimp only [kn]; split_ifs at h0 h1 <;> omega
    have hm1 : IsNBounded n (k + r • simpleRoot i) := by
      rw [isNBounded_add_nsmul_iff hk i r]; dsimp only [kn] at hrs; omega
    rw [dite_eq_left_of_eq_true (eq_true hm1),
      spider_comp_eq _ _ _ _ (ladderToSpider_map_rungF _ _ _ _ _)
        (ladderToSpider_map_rungF _ _ _ _ _),
      spider_smul_eq _ _ _ (spider_comp_eq _ _ _ _ (ladderToSpider_map_rungF _ _ _ _ _)
        (ladderToSpider_map_eqToHom (by rw [add_nsmul, add_assoc]) _ _))]
    refine eq_spider_hom hk hl ?_
    simp only [Category.assoc]
    rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderF _ _ _ _ i s),
      spiderTensorLadderF_eq_conj (toNat_add_nsmul_simpleRoot hk hm1).symm i s,
      Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom]
    have hcomp := spiderTensorLadderF_comp_F (K := K) (q := q) hq kn
      (toNat_le_of_isNBounded hk) i r s hrs.left hrs.right
    have hpost := congrArg (· ≫ (eqToIso (congrArg (spiderUpTensor K q n)
      (show natWeightAddR kn i (r + s) =
        fun x ↦ ((k + r • simpleRoot i + s • simpleRoot i) x).toNat by
        rw [← natWeightAddR_add, ← toNat_add_nsmul_simpleRoot hk hm1,
          ← toNat_add_nsmul_simpleRoot hm1 hl]))).hom) hcomp
    simp only [Category.assoc, eqToIso_hom_comp_hom, Linear.smul_comp] at hpost
    exact hpost
  | rel_div_E i r s k hk hl =>
    rw [Functor.map_sub, sub_eq_zero]
    let kn : Fin m → ℕ := fun x ↦ (k x).toNat
    have hrs : r + s ≤ kn ⟨i.val, by omega⟩ ∧ kn ⟨i.val + 1, by omega⟩ + (r + s) ≤ n := by
      have h0 := hl ⟨i.val, by omega⟩; have h1 := hl ⟨i.val + 1, by omega⟩
      simp only [sub_nsmul_simpleRoot_apply, Fin.ext_iff] at h0 h1
      have := toNat_cast_of_isNBounded hk ⟨i.val, by omega⟩
      have := toNat_cast_of_isNBounded hk ⟨i.val + 1, by omega⟩
      dsimp only [kn]; split_ifs at h0 h1 <;> omega
    have hm1 : IsNBounded n (k - r • simpleRoot i) := by
      rw [isNBounded_sub_nsmul_iff hk i r]; dsimp only [kn] at hrs; omega
    rw [dite_eq_left_of_eq_true (eq_true hm1),
      spider_comp_eq _ _ _ _ (ladderToSpider_map_rungE _ _ _ _ _)
        (ladderToSpider_map_rungE _ _ _ _ _),
      spider_smul_eq _ _ _ (spider_comp_eq _ _ _ _ (ladderToSpider_map_rungE _ _ _ _ _)
        (ladderToSpider_map_eqToHom (by rw [add_nsmul, sub_add_eq_sub_sub]) _ _))]
    refine eq_spider_hom hk hl ?_
    simp only [Category.assoc]
    rw [← Category.assoc (eqToIso _).hom (spiderTensorLadderE _ _ _ _ i s),
      spiderTensorLadderE_eq_conj (toNat_sub_nsmul_simpleRoot hk hm1).symm i s,
      Category.assoc, eqToIso_hom_comp_hom, eqToIso_hom_comp_hom]
    have hcomp := spiderTensorLadderE_comp_E (K := K) (q := q) hq kn
      (toNat_le_of_isNBounded hk) i r s hrs.left hrs.right
    have hpost := congrArg (· ≫ (eqToIso (congrArg (spiderUpTensor K q n)
      (show natWeightSubR kn i (r + s) =
        fun x ↦ ((k - r • simpleRoot i - s • simpleRoot i) x).toNat by
        rw [← natWeightSubR_add, ← toNat_sub_nsmul_simpleRoot hk hm1,
          ← toNat_sub_nsmul_simpleRoot hm1 hl]))).hom) hcomp
    simp only [Category.assoc, eqToIso_hom_comp_hom, Linear.smul_comp] at hpost
    exact hpost

/-! ### 3. The Functor $\Psi_m^n$ (Proposition 5.2.1 `prop:psi`) -/

/-- Induced $K$-linear functor `LadderQuot K q m n ⥤ Spider K q n`. -/
@[expose]
def ladderQuotToSpider (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    LadderQuot K q m n ⥤ Spider K q n :=
  LinearIdealQuot.lift (K := K) (LadderRelPred K q m n) (ladderToSpider K q m n)
    (fun h ↦ ladderToSpider_vanishes hq m n h)

instance ladderQuotToSpider_additive (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    (ladderQuotToSpider hq m n).Additive :=
  LinearIdealQuot.lift_additive (K := K) _ _ _

instance ladderQuotToSpider_linear (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    (ladderQuotToSpider hq m n).Linear K :=
  LinearIdealQuot.lift_linear (K := K) _ _ _

/-- **Proposition 5.2.1 (`prop:psi`)** of Cautis–Kamnitzer–Morrison (`arXiv:1210.6437v4`):
there is a well-defined $K$-linear functor
$$\Psi_m^n : \dot{U}^n(\mathfrak{gl}_m) \to \mathcal{S}p(\mathrm{SL}_n)$$
on $n$-bounded weights sending $\underline{k} = (k_1, \ldots, k_m)$ to $k_1^+ \otimes \cdots \otimes
k_m^+$, $E_i^{(r)} \mathbf{1}_{\underline{k}}$ to `spiderTensorLadderF`, and
$F_i^{(r)} \mathbf{1}_{\underline{k}}$ to `spiderTensorLadderE`. -/
def psiFunctor (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    DotUqGlNBounded K q m n ⥤ Spider K q n :=
  dotNBoundedToLadderQuot K q m n ⋙ ladderQuotToSpider hq m n

instance psiFunctor_additive (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    (psiFunctor hq m n).Additive := by
  dsimp only [psiFunctor]; infer_instance

instance psiFunctor_linear (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    (psiFunctor hq m n).Linear K := by
  dsimp only [psiFunctor]; infer_instance

/-- Left square of diagram (5.6) (`diag:main2`):
`ladderToDotNBounded ⋙ psiFunctor ≅ ladderToSpider`. -/
def ladderToDotNBoundedCompPsiFunctorIso (hq : IsGenericQuantumParameter q) (m n : ℕ) :
    (ladderToDotNBounded K q m n ⋙ psiFunctor hq m n) ≅ ladderToSpider K q m n :=
  Functor.isoWhiskerRight (ladderToDotNBoundedCompInverseIso K q m n)
    (ladderQuotToSpider hq m n)

/-- Canonical isomorphism identifying `(psiFunctor hq m n).obj X` with
`spiderUpTensor K q n (fun j ↦ (dotTruncWeight X.obj j).toNat)`. -/
def psiFunctorObjIso (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (X : DotUqGlNBounded K q m n) :
    (psiFunctor hq m n).obj X ≅
      spiderUpTensor K q n (fun j ↦ (dotTruncWeight X.obj j).toNat) :=
  (psiFunctor hq m n).mapIso
      (eqToIso (by rcases X with ⟨⟨⟨⟨⟨k⟩⟩⟩⟩, hk⟩; rfl)) ≪≫
    (ladderToDotNBoundedCompPsiFunctorIso hq m n).app
      (LadderCat.ofWeight (dotTruncWeight X.obj) X.property)

theorem psiFunctor_map_ladderToDot (hq : IsGenericQuantumParameter q) {m n : ℕ}
    {X Y : LadderCat K m n} (f : X ⟶ Y) :
    (psiFunctorObjIso hq ((ladderToDotNBounded K q m n).obj X)).inv ≫
      (psiFunctor hq m n).map ((ladderToDotNBounded K q m n).map f) ≫
      (psiFunctorObjIso hq ((ladderToDotNBounded K q m n).obj Y)).hom =
    (ladderToSpider K q m n).map f := by
  rcases X with ⟨⟨kX, hkX⟩⟩; rcases Y with ⟨⟨kY, hkY⟩⟩
  have hnat := (ladderToDotNBoundedCompPsiFunctorIso hq m n).hom.naturality f
  have hinv := congrArg ((ladderToDotNBoundedCompPsiFunctorIso hq m n).inv.app _ ≫ ·) hnat
  simp only [Functor.comp_map, Iso.inv_hom_id_app_assoc] at hinv
  -- Unfold `psiFunctorObjIso` and reduce the proof-irrelevant `eqToIso` to `eqToIso rfl`.
  change ((psiFunctor hq m n).mapIso (eqToIso rfl) ≪≫
      (ladderToDotNBoundedCompPsiFunctorIso hq m n).app ⟨⟨kX, hkX⟩⟩).inv ≫
    (psiFunctor hq m n).map ((ladderToDotNBounded K q m n).map f) ≫
    ((psiFunctor hq m n).mapIso (eqToIso rfl) ≪≫
      (ladderToDotNBoundedCompPsiFunctorIso hq m n).app ⟨⟨kY, hkY⟩⟩).hom = _
  simp only [Iso.trans_hom, Iso.trans_inv, eqToIso_refl,
    CategoryTheory.Functor.mapIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
    Category.comp_id]
  exact hinv

theorem psiFunctor_map_eDiv (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k + r • simpleRoot i)) :
    (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight k hk)).inv ≫
      (psiFunctor hq m n).map (DotUqGlNBounded.eDiv i r k hk hl) ≫
      (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight (k + r • simpleRoot i) hl)).hom =
    spiderTensorLadderF K q n (fun j ↦ (k j).toNat) i r ≫
      (eqToIso (congrArg (spiderUpTensor K q n) (toNat_add_nsmul_simpleRoot hk hl).symm)).hom := by
  have h := psiFunctor_map_ladderToDot hq (LadderCat.rungF i r k hk hl)
  dsimp only [ladderToDotNBounded] at h
  rw [LadderCat.lift_map_rungF, ladderToSpider_map_rungF] at h
  exact h

theorem psiFunctor_map_fDiv (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : IsNBounded n k) (hl : IsNBounded n (k - r • simpleRoot i)) :
    (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight k hk)).inv ≫
      (psiFunctor hq m n).map (DotUqGlNBounded.fDiv i r k hk hl) ≫
      (psiFunctorObjIso hq (DotUqGlNBounded.ofWeight (k - r • simpleRoot i) hl)).hom =
    spiderTensorLadderE K q n (fun j ↦ (k j).toNat) i r ≫
      (eqToIso (congrArg (spiderUpTensor K q n) (toNat_sub_nsmul_simpleRoot hk hl).symm)).hom := by
  have h := psiFunctor_map_ladderToDot hq (LadderCat.rungE i r k hk hl)
  dsimp only [ladderToDotNBounded] at h
  rw [LadderCat.lift_map_rungE, ladderToSpider_map_rungE] at h
  exact h

end PsiFunctor

end Papers.arxiv_1210_6437

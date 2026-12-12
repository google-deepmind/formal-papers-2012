/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgDivided

import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Forward $K$-Algebra Homomorphism `DotAlgRing →ₐ[K] DotAlgOfFinset`

Constructs the canonical surjective $K$-algebra homomorphism
`dotAlgToOfFinset : DotAlgRing K u S →ₐ[K] DotAlgOfFinset K (u : K) P S` for any generic
parameter `u : Kˣ` and finite weight block `S = {ν | P ν ∧ weightSum ν = c}`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

section ForwardHom

private theorem dotSubQuot_rel_zero {K : Type u} [Field K] {q : K} {m : ℕ}
    (P : GlWeight m → Prop) {X Y : FreeDotUqGl K m} {f : X ⟶ Y}
    (h : DotRelPred K q m f) :
    (toDotSubQuot K q m P).map ((toDotUqGl K q m).map f) = 0 := by
  rw [toLinearQuot_map_eq_zero h, Functor.map_zero]

private theorem dotSubQuot_eDiv_zero {K : Type u} [Field K] {q : K} {m : ℕ}
    (P : GlWeight m → Prop) (i : Fin (m - 1)) (k : GlWeight m) :
    (toDotSubQuot K q m P).map (DotUqGl.eDiv i 0 k) ≫
      eqToHom (by simp) = 𝟙 ((toDotSubQuot K q m P).obj (DotUqGl.obj k)) := by
  have h0 := dotSubQuot_rel_zero P (DotRelPred.eDiv_zero (K := K) (q := q) (m := m) i k)
  simp only [Functor.map_sub, Functor.map_comp, sub_eq_zero] at h0
  simpa [DotUqGl.eDiv, DotUqGl.obj, eqToHom_map] using h0

private theorem dotSubQuot_fDiv_zero {K : Type u} [Field K] {q : K} {m : ℕ}
    (P : GlWeight m → Prop) (i : Fin (m - 1)) (k : GlWeight m) :
    (toDotSubQuot K q m P).map (DotUqGl.fDiv i 0 k) ≫
      eqToHom (by simp) = 𝟙 ((toDotSubQuot K q m P).obj (DotUqGl.obj k)) := by
  have h0 := dotSubQuot_rel_zero P (DotRelPred.fDiv_zero (K := K) (q := q) (m := m) i k)
  simp only [Functor.map_sub, Functor.map_comp, sub_eq_zero] at h0
  simpa [DotUqGl.fDiv, DotUqGl.obj, eqToHom_map] using h0

private theorem ofFinset_eDiv_fDiv_apply {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    (i j : Fin (m - 1)) (r s : ℕ) (l k : S) :
    ((DotAlgOfFinset.eDivElem (K := K) (q := q) (P := P) (S := S) i r *
      DotAlgOfFinset.fDivElem j s : DotAlgOfFinset K q P S)) (l, k) =
    if h : l.val = k.val - s • simpleRoot j + r • simpleRoot i then
      (toDotSubQuot K q m P).map
        (DotUqGl.fDiv j s k.val ≫ DotUqGl.eDiv i r (k.val - s • simpleRoot j)) ≫
        eqToHom (by rw [h])
    else 0 := by
  rw [DotAlgOfFinset.mul_apply]
  by_cases hmid : k.val - s • simpleRoot j ∈ S
  · rw [Finset.sum_eq_single ⟨k.val - s • simpleRoot j, hmid⟩]
    · simp only [DotAlgOfFinset.fDivElem, DotAlgOfFinset.eDivElem, ↓reduceDIte, eqToHom_refl,
        Category.comp_id]
      split_ifs with h
      · rw [Functor.map_comp, Category.assoc]
      · simp
    · intro μ _ hμ
      have hne : μ.val ≠ k.val - s • simpleRoot j := fun h ↦ hμ (Subtype.ext h)
      simp only [DotAlgOfFinset.fDivElem, hne, ↓reduceDIte, Limits.zero_comp]
    · simp
  · rw [Finset.sum_eq_zero]
    · split_ifs with h
      · symm
        have hk_sum : weightSum (k.val - s • simpleRoot j) = c := by
          rw [weightSum_sub, weightSum_nsmul, weightSum_simpleRoot, mul_zero, sub_zero]
          exact ((hS k.val).mp k.property).right
        have hzero : (toDotSubQuot K q m P).map
            (𝟙 (DotUqGl.obj (k.val - s • simpleRoot j))) = 0 :=
          toDotSubQuot_map_id_eq_zero (fun hP ↦ hmid ((hS _).mpr ⟨hP, hk_sum⟩))
        rw [Functor.map_comp,
          ← Category.comp_id ((toDotSubQuot K q m P).map (DotUqGl.fDiv j s k.val)),
          ← (toDotSubQuot K q m P).map_id, hzero,
          Limits.comp_zero, Limits.zero_comp, Limits.zero_comp]
      · rfl
    · intro ν _
      have hne : ν.val ≠ k.val - s • simpleRoot j := fun h ↦ hmid (h ▸ ν.property)
      simp only [DotAlgOfFinset.fDivElem, hne, ↓reduceDIte, Limits.zero_comp]

private theorem ofFinset_fDiv_eDiv_apply {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    (i j : Fin (m - 1)) (r s : ℕ) (l k : S) :
    ((DotAlgOfFinset.fDivElem (K := K) (q := q) (P := P) (S := S) j s *
      DotAlgOfFinset.eDivElem i r : DotAlgOfFinset K q P S)) (l, k) =
    if h : l.val = k.val + r • simpleRoot i - s • simpleRoot j then
      (toDotSubQuot K q m P).map
        (DotUqGl.eDiv i r k.val ≫ DotUqGl.fDiv j s (k.val + r • simpleRoot i)) ≫
        eqToHom (by rw [h])
    else 0 := by
  rw [DotAlgOfFinset.mul_apply]
  by_cases hmid : k.val + r • simpleRoot i ∈ S
  · rw [Finset.sum_eq_single ⟨k.val + r • simpleRoot i, hmid⟩]
    · simp only [DotAlgOfFinset.fDivElem, DotAlgOfFinset.eDivElem, ↓reduceDIte, eqToHom_refl,
        Category.comp_id]
      split_ifs with h
      · rw [Functor.map_comp, Category.assoc]
      · simp
    · intro μ _ hμ
      have hne : μ.val ≠ k.val + r • simpleRoot i := fun h ↦ hμ (Subtype.ext h)
      simp only [DotAlgOfFinset.eDivElem, hne, ↓reduceDIte, Limits.zero_comp]
    · simp
  · rw [Finset.sum_eq_zero]
    · split_ifs with h
      · symm
        have hk_sum : weightSum (k.val + r • simpleRoot i) = c := by
          rw [weightSum_add, weightSum_nsmul, weightSum_simpleRoot, mul_zero, add_zero]
          exact ((hS k.val).mp k.property).right
        have hzero : (toDotSubQuot K q m P).map
            (𝟙 (DotUqGl.obj (k.val + r • simpleRoot i))) = 0 :=
          toDotSubQuot_map_id_eq_zero (fun hP ↦ hmid ((hS _).mpr ⟨hP, hk_sum⟩))
        rw [Functor.map_comp,
          ← Category.comp_id ((toDotSubQuot K q m P).map (DotUqGl.eDiv i r k.val)),
          ← (toDotSubQuot K q m P).map_id, hzero,
          Limits.comp_zero, Limits.zero_comp, Limits.zero_comp]
      · rfl
    · intro ν _
      have hne : ν.val ≠ k.val + r • simpleRoot i := fun h ↦ hmid (h ▸ ν.property)
      simp only [DotAlgOfFinset.eDivElem, hne, ↓reduceDIte, Limits.zero_comp]

private theorem ofFinset_eDiv_eDiv_apply {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    (i j : Fin (m - 1)) (r s : ℕ) (l k : S) :
    ((DotAlgOfFinset.eDivElem (K := K) (q := q) (P := P) (S := S) i r *
      DotAlgOfFinset.eDivElem j s : DotAlgOfFinset K q P S)) (l, k) =
    if h : l.val = k.val + s • simpleRoot j + r • simpleRoot i then
      (toDotSubQuot K q m P).map
        (DotUqGl.eDiv j s k.val ≫ DotUqGl.eDiv i r (k.val + s • simpleRoot j)) ≫
        eqToHom (by rw [h])
    else 0 := by
  rw [DotAlgOfFinset.mul_apply]
  by_cases hmid : k.val + s • simpleRoot j ∈ S
  · rw [Finset.sum_eq_single ⟨k.val + s • simpleRoot j, hmid⟩]
    · simp only [DotAlgOfFinset.eDivElem, ↓reduceDIte, eqToHom_refl, Category.comp_id]
      split_ifs with h
      · rw [Functor.map_comp, Category.assoc]
      · simp
    · intro μ _ hμ
      have hne : μ.val ≠ k.val + s • simpleRoot j := fun h ↦ hμ (Subtype.ext h)
      simp only [DotAlgOfFinset.eDivElem, hne, ↓reduceDIte, Limits.zero_comp]
    · simp
  · rw [Finset.sum_eq_zero]
    · split_ifs with h
      · symm
        have hk_sum : weightSum (k.val + s • simpleRoot j) = c := by
          rw [weightSum_add, weightSum_nsmul, weightSum_simpleRoot, mul_zero, add_zero]
          exact ((hS k.val).mp k.property).right
        have hzero : (toDotSubQuot K q m P).map
            (𝟙 (DotUqGl.obj (k.val + s • simpleRoot j))) = 0 :=
          toDotSubQuot_map_id_eq_zero (fun hP ↦ hmid ((hS _).mpr ⟨hP, hk_sum⟩))
        rw [Functor.map_comp,
          ← Category.comp_id ((toDotSubQuot K q m P).map (DotUqGl.eDiv j s k.val)),
          ← (toDotSubQuot K q m P).map_id, hzero,
          Limits.comp_zero, Limits.zero_comp, Limits.zero_comp]
      · rfl
    · intro ν _
      have hne : ν.val ≠ k.val + s • simpleRoot j := fun h ↦ hmid (h ▸ ν.property)
      simp only [DotAlgOfFinset.eDivElem, hne, ↓reduceDIte, Limits.zero_comp]

private theorem ofFinset_fDiv_fDiv_apply {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    (i j : Fin (m - 1)) (r s : ℕ) (l k : S) :
    ((DotAlgOfFinset.fDivElem (K := K) (q := q) (P := P) (S := S) i r *
      DotAlgOfFinset.fDivElem j s : DotAlgOfFinset K q P S)) (l, k) =
    if h : l.val = k.val - s • simpleRoot j - r • simpleRoot i then
      (toDotSubQuot K q m P).map
        (DotUqGl.fDiv j s k.val ≫ DotUqGl.fDiv i r (k.val - s • simpleRoot j)) ≫
        eqToHom (by rw [h])
    else 0 := by
  rw [DotAlgOfFinset.mul_apply]
  by_cases hmid : k.val - s • simpleRoot j ∈ S
  · rw [Finset.sum_eq_single ⟨k.val - s • simpleRoot j, hmid⟩]
    · simp only [DotAlgOfFinset.fDivElem, ↓reduceDIte, eqToHom_refl, Category.comp_id]
      split_ifs with h
      · rw [Functor.map_comp, Category.assoc]
      · simp
    · intro μ _ hμ
      have hne : μ.val ≠ k.val - s • simpleRoot j := fun h ↦ hμ (Subtype.ext h)
      simp only [DotAlgOfFinset.fDivElem, hne, ↓reduceDIte, Limits.zero_comp]
    · simp
  · rw [Finset.sum_eq_zero]
    · split_ifs with h
      · symm
        have hk_sum : weightSum (k.val - s • simpleRoot j) = c := by
          rw [weightSum_sub, weightSum_nsmul, weightSum_simpleRoot, mul_zero, sub_zero]
          exact ((hS k.val).mp k.property).right
        have hzero : (toDotSubQuot K q m P).map
            (𝟙 (DotUqGl.obj (k.val - s • simpleRoot j))) = 0 :=
          toDotSubQuot_map_id_eq_zero (fun hP ↦ hmid ((hS _).mpr ⟨hP, hk_sum⟩))
        rw [Functor.map_comp,
          ← Category.comp_id ((toDotSubQuot K q m P).map (DotUqGl.fDiv j s k.val)),
          ← (toDotSubQuot K q m P).map_id, hzero,
          Limits.comp_zero, Limits.zero_comp, Limits.zero_comp]
      · rfl
    · intro ν _
      have hne : ν.val ≠ k.val - s • simpleRoot j := fun h ↦ hmid (h ▸ ν.property)
      simp only [DotAlgOfFinset.fDivElem, hne, ↓reduceDIte, Limits.zero_comp]

private theorem ofFinset_eDiv_mul_same {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    (i : Fin (m - 1)) (r s : ℕ) :
    DotAlgOfFinset.eDivElem (K := K) (q := q) (P := P) (S := S) i s *
      DotAlgOfFinset.eDivElem i r =
    qBinom q ((r + s : ℕ) : ℤ) r • DotAlgOfFinset.eDivElem i (r + s) := by
  funext ⟨l, k⟩
  rw [ofFinset_eDiv_eDiv_apply hS, DotAlgOfFinset.smul_apply]
  simp only [DotAlgOfFinset.eDivElem]
  have hadd : k.val + r • simpleRoot i + s • simpleRoot i = k.val + (r + s) • simpleRoot i := by
    rw [add_nsmul]; abel
  by_cases h : l.val = k.val + (r + s) • simpleRoot i
  · rw [dite_eq_left_of_eq_true (eq_true (h.trans hadd.symm)), dite_eq_left_of_eq_true (eq_true h)]
    have hrel := dotSubQuot_rel_zero P (DotRelPred.rel_div_E (K := K) (q := q) (m := m) i r s k.val)
    simp only [Functor.map_sub, Functor.map_comp, Functor.map_smul, sub_eq_zero] at hrel
    have hrel' : (toDotSubQuot K q m P).map
          (DotUqGl.eDiv i r k.val ≫ DotUqGl.eDiv i s (k.val + r • simpleRoot i)) =
        qBinom q ((r + s : ℕ) : ℤ) r •
          ((toDotSubQuot K q m P).map (DotUqGl.eDiv i (r + s) k.val) ≫
            eqToHom (by rw [hadd])) := by
      simpa [DotUqGl.eDiv, DotUqGl.obj, eqToHom_map, Functor.map_comp] using hrel
    rw [hrel', Linear.smul_comp, Category.assoc, eqToHom_trans]
  · rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦ h (h1.trans hadd)),
      dite_eq_right_of_eq_false (eq_false h),
      smul_zero]

private theorem ofFinset_fDiv_mul_same {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    (i : Fin (m - 1)) (r s : ℕ) :
    DotAlgOfFinset.fDivElem (K := K) (q := q) (P := P) (S := S) i s *
      DotAlgOfFinset.fDivElem i r =
    qBinom q ((r + s : ℕ) : ℤ) r • DotAlgOfFinset.fDivElem i (r + s) := by
  funext ⟨l, k⟩
  rw [ofFinset_fDiv_fDiv_apply hS, DotAlgOfFinset.smul_apply]
  simp only [DotAlgOfFinset.fDivElem]
  have hsub : k.val - r • simpleRoot i - s • simpleRoot i = k.val - (r + s) • simpleRoot i := by
    rw [add_nsmul]; abel
  by_cases h : l.val = k.val - (r + s) • simpleRoot i
  · rw [dite_eq_left_of_eq_true (eq_true (h.trans hsub.symm)), dite_eq_left_of_eq_true (eq_true h)]
    have hrel := dotSubQuot_rel_zero P (DotRelPred.rel_div_F (K := K) (q := q) (m := m) i r s k.val)
    simp only [Functor.map_sub, Functor.map_comp, Functor.map_smul, sub_eq_zero] at hrel
    have hrel' : (toDotSubQuot K q m P).map
          (DotUqGl.fDiv i r k.val ≫ DotUqGl.fDiv i s (k.val - r • simpleRoot i)) =
        qBinom q ((r + s : ℕ) : ℤ) r •
          ((toDotSubQuot K q m P).map (DotUqGl.fDiv i (r + s) k.val) ≫
            eqToHom (by rw [hsub])) := by
      simpa [DotUqGl.fDiv, DotUqGl.obj, eqToHom_map, Functor.map_comp] using hrel
    rw [hrel', Linear.smul_comp, Category.assoc, eqToHom_trans]
  · rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦ h (h1.trans hsub)),
      dite_eq_right_of_eq_false (eq_false h),
      smul_zero]

private theorem ofFinset_eDiv_mul_idemp {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} (i : Fin (m - 1)) (ν : S) :
    (DotAlgOfFinset.eDivElem (K := K) (q := q) (P := P) (S := S) i 1) *
        DotAlgOfFinset.idemp ν =
      if h : ν.val + simpleRoot i ∈ S then
        DotAlgOfFinset.idemp ⟨ν.val + simpleRoot i, h⟩ *
          DotAlgOfFinset.eDivElem i 1
      else 0 := by
  by_cases hmem : ν.val + simpleRoot i ∈ S
  · simp only [hmem, ↓reduceDIte]
    funext ⟨l, k⟩
    rw [DotAlgOfFinset.mul_apply, DotAlgOfFinset.mul_apply,
      Finset.sum_eq_single ν, Finset.sum_eq_single ⟨ν.val + simpleRoot i, hmem⟩]
    · simp only [DotAlgOfFinset.idemp, DotAlgOfFinset.eDivElem, one_smul]
      by_cases hlk : l = ⟨ν.val + simpleRoot i, hmem⟩ ∧ k = ν
      · rcases hlk with ⟨rfl, rfl⟩; simp
      · trans (0 : (toDotSubQuot K q m P).obj (DotUqGl.obj k.val) ⟶
            (toDotSubQuot K q m P).obj (DotUqGl.obj l.val))
        · by_cases hk : k = ν
          · have hl : l.val ≠ ν.val + simpleRoot i := fun h ↦ hlk ⟨Subtype.ext h, hk⟩
            simp only [hl, ↓reduceDIte, Limits.comp_zero]
          · simp only [hk, and_false, ↓reduceDIte, Limits.zero_comp]
        · symm
          by_cases hl : l = ⟨ν.val + simpleRoot i, hmem⟩
          · have hk : (⟨ν.val + simpleRoot i, hmem⟩ : S).val ≠ k.val + simpleRoot i :=
              fun h ↦ hlk ⟨hl, Subtype.ext (add_right_cancel h).symm⟩
            simp only [hk, ↓reduceDIte, Limits.zero_comp]
          · simp only [hl, false_and, ↓reduceDIte, Limits.comp_zero]
    · intro μ _ hμ
      simp only [DotAlgOfFinset.idemp, hμ, and_false, ↓reduceDIte, Limits.comp_zero]
    · simp
    · intro μ _ hμ
      simp only [DotAlgOfFinset.idemp, hμ, false_and, ↓reduceDIte, Limits.zero_comp]
    · simp
  · simp only [hmem, ↓reduceDIte]
    funext ⟨l, k⟩
    rw [DotAlgOfFinset.mul_apply, DotAlgOfFinset.zero_apply, Finset.sum_eq_single ν]
    · simp only [DotAlgOfFinset.idemp, DotAlgOfFinset.eDivElem, one_smul]
      have h1 : l.val ≠ ν.val + simpleRoot i := fun h ↦ hmem (h ▸ l.property)
      simp only [h1, ↓reduceDIte, Limits.comp_zero]
    · intro μ _ hμ
      simp only [DotAlgOfFinset.idemp, hμ, false_and, ↓reduceDIte, Limits.zero_comp]
    · simp

private theorem ofFinset_idemp_mul_eDiv {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} (i : Fin (m - 1)) (ν : S) :
    (DotAlgOfFinset.idemp (K := K) (q := q) (P := P) (S := S) ν) *
        DotAlgOfFinset.eDivElem i 1 =
      if h : ν.val - simpleRoot i ∈ S then
        DotAlgOfFinset.eDivElem i 1 *
          DotAlgOfFinset.idemp ⟨ν.val - simpleRoot i, h⟩
      else 0 := by
  by_cases hm : ν.val - simpleRoot i ∈ S
  · simp only [hm, ↓reduceDIte]
    have hsub : ν.val - simpleRoot i + simpleRoot i = ν.val := sub_add_cancel _ _
    have hm' : ν.val - simpleRoot i + simpleRoot i ∈ S := by rw [hsub]; exact ν.property
    rw [ofFinset_eDiv_mul_idemp i ⟨ν.val - simpleRoot i, hm⟩]
    simp only [hm', ↓reduceDIte]
    have hst : (⟨ν.val - simpleRoot i + simpleRoot i, hm'⟩ : S) = ν := Subtype.ext hsub
    rw [hst]
  · simp only [hm, ↓reduceDIte]
    funext ⟨l, k⟩
    rw [DotAlgOfFinset.mul_apply, DotAlgOfFinset.zero_apply, Finset.sum_eq_single ν]
    · simp only [DotAlgOfFinset.idemp, DotAlgOfFinset.eDivElem, one_smul]
      split_ifs with h1 h2
      · exfalso; apply hm
        have : ν.val - simpleRoot i = k.val := by rw [h1]; exact add_sub_cancel_right _ _
        exact this.symm ▸ k.property
      · simp
      · simp
      · simp
    · intro μ _ hμ
      simp only [DotAlgOfFinset.idemp, hμ, and_false, ↓reduceDIte, Limits.comp_zero]
    · simp

private theorem ofFinset_fDiv_mul_idemp {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} (i : Fin (m - 1)) (ν : S) :
    (DotAlgOfFinset.fDivElem (K := K) (q := q) (P := P) (S := S) i 1) *
        DotAlgOfFinset.idemp ν =
      if h : ν.val - simpleRoot i ∈ S then
        DotAlgOfFinset.idemp ⟨ν.val - simpleRoot i, h⟩ *
          DotAlgOfFinset.fDivElem i 1
      else 0 := by
  by_cases hmem : ν.val - simpleRoot i ∈ S
  · simp only [hmem, ↓reduceDIte]
    funext ⟨l, k⟩
    rw [DotAlgOfFinset.mul_apply, DotAlgOfFinset.mul_apply,
      Finset.sum_eq_single ν, Finset.sum_eq_single ⟨ν.val - simpleRoot i, hmem⟩]
    · simp only [DotAlgOfFinset.idemp, DotAlgOfFinset.fDivElem, one_smul]
      by_cases hlk : l = ⟨ν.val - simpleRoot i, hmem⟩ ∧ k = ν
      · rcases hlk with ⟨rfl, rfl⟩; simp
      · trans (0 : (toDotSubQuot K q m P).obj (DotUqGl.obj k.val) ⟶
            (toDotSubQuot K q m P).obj (DotUqGl.obj l.val))
        · by_cases hk : k = ν
          · have hl : l.val ≠ ν.val - simpleRoot i := fun h ↦ hlk ⟨Subtype.ext h, hk⟩
            simp only [hl, ↓reduceDIte, Limits.comp_zero]
          · simp only [hk, and_false, ↓reduceDIte, Limits.zero_comp]
        · symm
          by_cases hl : l = ⟨ν.val - simpleRoot i, hmem⟩
          · have hk : (⟨ν.val - simpleRoot i, hmem⟩ : S).val ≠ k.val - simpleRoot i :=
              fun h ↦ hlk ⟨hl, Subtype.ext (sub_left_inj.mp h).symm⟩
            simp only [hk, ↓reduceDIte, Limits.zero_comp]
          · simp only [hl, false_and, ↓reduceDIte, Limits.comp_zero]
    · intro μ _ hμ
      simp only [DotAlgOfFinset.idemp, hμ, and_false, ↓reduceDIte, Limits.comp_zero]
    · simp
    · intro μ _ hμ
      simp only [DotAlgOfFinset.idemp, hμ, false_and, ↓reduceDIte, Limits.zero_comp]
    · simp
  · simp only [hmem, ↓reduceDIte]
    funext ⟨l, k⟩
    rw [DotAlgOfFinset.mul_apply, DotAlgOfFinset.zero_apply, Finset.sum_eq_single ν]
    · simp only [DotAlgOfFinset.idemp, DotAlgOfFinset.fDivElem, one_smul]
      have h1 : l.val ≠ ν.val - simpleRoot i := fun h ↦ hmem (h ▸ l.property)
      simp only [h1, ↓reduceDIte, Limits.comp_zero]
    · intro μ _ hμ
      simp only [DotAlgOfFinset.idemp, hμ, false_and, ↓reduceDIte, Limits.zero_comp]
    · simp

private theorem ofFinset_idemp_mul_fDiv {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} (i : Fin (m - 1)) (ν : S) :
    (DotAlgOfFinset.idemp (K := K) (q := q) (P := P) (S := S) ν) *
        DotAlgOfFinset.fDivElem i 1 =
      if h : ν.val + simpleRoot i ∈ S then
        DotAlgOfFinset.fDivElem i 1 *
          DotAlgOfFinset.idemp ⟨ν.val + simpleRoot i, h⟩
      else 0 := by
  by_cases hm : ν.val + simpleRoot i ∈ S
  · simp only [hm, ↓reduceDIte]
    have hadd : ν.val + simpleRoot i - simpleRoot i = ν.val := add_sub_cancel_right _ _
    have hm' : ν.val + simpleRoot i - simpleRoot i ∈ S := by rw [hadd]; exact ν.property
    rw [ofFinset_fDiv_mul_idemp i ⟨ν.val + simpleRoot i, hm⟩]
    simp only [hm', ↓reduceDIte]
    have hst : (⟨ν.val + simpleRoot i - simpleRoot i, hm'⟩ : S) = ν := Subtype.ext hadd
    rw [hst]
  · simp only [hm, ↓reduceDIte]
    funext ⟨l, k⟩
    rw [DotAlgOfFinset.mul_apply, DotAlgOfFinset.zero_apply, Finset.sum_eq_single ν]
    · simp only [DotAlgOfFinset.idemp, DotAlgOfFinset.fDivElem, one_smul]
      split_ifs with h1 h2
      · exfalso; apply hm
        have : ν.val + simpleRoot i = k.val := by rw [h1]; exact sub_add_cancel _ _
        exact this.symm ▸ k.property
      · simp
      · simp
      · simp
    · intro μ _ hμ
      simp only [DotAlgOfFinset.idemp, hμ, and_false, ↓reduceDIte, Limits.comp_zero]
    · simp

private theorem ofFinset_ef_same {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c) (i : Fin (m - 1)) :
    (DotAlgOfFinset.eDivElem (K := K) (q := (u : K)) (P := P) (S := S) i 1) *
        DotAlgOfFinset.fDivElem i 1 -
      DotAlgOfFinset.fDivElem i 1 * DotAlgOfFinset.eDivElem i 1 =
      ∑ ν : S, ringQInt u (weightPairing ν.val i) • DotAlgOfFinset.idemp ν := by
  let q : K := u
  let fE : Fin (m - 1) → DotAlgOfFinset K q P S := fun r ↦ DotAlgOfFinset.eDivElem r 1
  let fF : Fin (m - 1) → DotAlgOfFinset K q P S := fun r ↦ DotAlgOfFinset.fDivElem r 1
  funext ⟨l, k⟩
  -- Unfold pointwise subtraction on `DotAlgOfFinset`.
  change (fE i * fF i) (l, k) - (fF i * fE i) (l, k) = _
  rw [DotAlgOfFinset.sum_apply, ofFinset_eDiv_fDiv_apply hS, ofFinset_fDiv_eDiv_apply hS]
  have h1 : k.val - 1 • simpleRoot i + 1 • simpleRoot i = k.val := by ext j; simp
  have h2 : k.val + 1 • simpleRoot i - 1 • simpleRoot i = k.val := by ext j; simp
  have hrhs : ∑ ν : S, (ringQInt u (weightPairing ν.val i) •
        DotAlgOfFinset.idemp (K := K) (q := q) (P := P) (S := S) ν) (l, k) =
      if h : l = k then
        quantumInteger q (weightPairing k.val i) • eqToHom (by rw [h])
      else 0 := by
    rw [Finset.sum_eq_single k]
    · simp only [DotAlgOfFinset.smul_apply, DotAlgOfFinset.idemp]
      by_cases hlk : l = k
      · subst hlk; simp [ringQInt_eq_quantumInteger u hq.sub_inv_ne_zero, q]
      · simp [hlk]
    · intro ν _ hν; simp [DotAlgOfFinset.smul_apply, DotAlgOfFinset.idemp, hν.symm]
    · simp
  rw [hrhs]
  by_cases hlk : l = k
  · subst hlk
    rw [dite_eq_left_of_eq_true (eq_true h1.symm), dite_eq_left_of_eq_true (eq_true h2.symm),
      dite_eq_left_of_eq_true (eq_true rfl)]
    have hrel := dotSubQuot_rel_zero P
      (DotRelPred.rel_switch (K := K) (q := q) (m := m) i 1 1 l.val)
    simp only [min_self, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, qBinom_zero_right, one_smul, Nat.zero_le, le_refl, and_self,
      ↓reduceDIte, Functor.map_sub, Functor.map_add, Functor.map_comp, Functor.map_smul,
      sub_eq_zero] at hrel
    rw [show weightPairing l.val i + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) =
          weightPairing l.val i by simp,
      qBinom_one_right hq.sub_inv_ne_zero] at hrel
    have hrel' : (toDotSubQuot K q m P).map
          (DotUqGl.fDiv i 1 l.val ≫ DotUqGl.eDiv i 1 (l.val - 1 • simpleRoot i)) =
        (toDotSubQuot K q m P).map
          (DotUqGl.eDiv i 1 l.val ≫ DotUqGl.fDiv i 1 (l.val + 1 • simpleRoot i)) ≫
          eqToHom (by rw [h1, h2]) +
        quantumInteger q (weightPairing l.val i) •
          ((toDotSubQuot K q m P).map (DotUqGl.eDiv i 0 l.val) ≫
            (toDotSubQuot K q m P).map (DotUqGl.fDiv i 0 (l.val + 0 • simpleRoot i)) ≫
            eqToHom (by rw [h1]; simp)) := by
      simpa [DotUqGl.eDiv, DotUqGl.fDiv, DotUqGl.obj, eqToHom_map, Functor.map_comp,
        Category.assoc] using hrel
    have h0 : (toDotSubQuot K q m P).map (DotUqGl.eDiv i 0 l.val) ≫
        (toDotSubQuot K q m P).map (DotUqGl.fDiv i 0 (l.val + 0 • simpleRoot i)) ≫
        eqToHom (Y := (toDotSubQuot K q m P).obj (DotUqGl.obj l.val)) (by simp) =
        𝟙 ((toDotSubQuot K q m P).obj (DotUqGl.obj l.val)) := by
      have hha := dotSubQuot_eDiv_zero (K := K) (q := q) P i l.val
      have hhb := dotSubQuot_fDiv_zero (K := K) (q := q) P i (l.val + 0 • simpleRoot i)
      have hhb' : (toDotSubQuot K q m P).map (DotUqGl.fDiv i 0 (l.val + 0 • simpleRoot i)) ≫
          eqToHom (Y := (toDotSubQuot K q m P).obj (DotUqGl.obj l.val)) (by simp) =
          eqToHom (by simp) := by
        rw [← Category.id_comp (eqToHom (X := (toDotSubQuot K q m P).obj
              (DotUqGl.obj (l.val + 0 • simpleRoot i))) (by simp)),
          ← hhb, Category.assoc, eqToHom_trans]
      rw [hhb', hha]
    rw [hrel', Preadditive.add_comp, Linear.smul_comp, Category.assoc, eqToHom_trans,
      Category.assoc, Category.assoc, eqToHom_trans, h0]
    simp
  · have hne : l.val ≠ k.val := fun h ↦ hlk (Subtype.ext h)
    have hne1 : l.val ≠ k.val - 1 • simpleRoot i + 1 • simpleRoot i := by rw [h1]; exact hne
    have hne2 : l.val ≠ k.val + 1 • simpleRoot i - 1 • simpleRoot i := by rw [h2]; exact hne
    simp only [hne1, hne2, hlk, ↓reduceDIte, sub_self]

private theorem ofFinset_ef_ne {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    {i j : Fin (m - 1)} (hij : i ≠ j) :
    (DotAlgOfFinset.eDivElem (K := K) (q := q) (P := P) (S := S) i 1) *
        DotAlgOfFinset.fDivElem j 1 =
      DotAlgOfFinset.fDivElem j 1 * DotAlgOfFinset.eDivElem i 1 := by
  funext ⟨l, k⟩
  rw [ofFinset_eDiv_fDiv_apply hS, ofFinset_fDiv_eDiv_apply hS]
  have heq : k.val - 1 • simpleRoot j + 1 • simpleRoot i =
      k.val + 1 • simpleRoot i - 1 • simpleRoot j := by abel
  by_cases h : l.val = k.val + 1 • simpleRoot i - 1 • simpleRoot j
  · rw [dite_eq_left_of_eq_true (eq_true (h.trans heq.symm)), dite_eq_left_of_eq_true (eq_true h)]
    have hrel := dotSubQuot_rel_zero P
      (DotRelPred.rel_comm_EF (K := K) (q := q) (m := m) hij 1 1 k.val)
    simp only [Functor.map_sub, Functor.map_comp, sub_eq_zero] at hrel
    have hrel' : (toDotSubQuot K q m P).map
          (DotUqGl.fDiv j 1 k.val ≫ DotUqGl.eDiv i 1 (k.val - 1 • simpleRoot j)) =
        (toDotSubQuot K q m P).map
          (DotUqGl.eDiv i 1 k.val ≫ DotUqGl.fDiv j 1 (k.val + 1 • simpleRoot i)) ≫
          eqToHom (by rw [heq]) := by
      simpa [DotUqGl.eDiv, DotUqGl.fDiv, DotUqGl.obj, eqToHom_map,
        Functor.map_comp] using hrel
    rw [hrel', Category.assoc, eqToHom_trans]
  · rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦ h (h1.trans heq)),
      dite_eq_right_of_eq_false (eq_false h)]

private theorem ofFinset_serre_e {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    let fE := fun r ↦ DotAlgOfFinset.eDivElem (K := K) (q := (u : K)) (P := P) (S := S) r 1
    fE i * fE i * fE j + fE j * fE i * fE i =
      ((u : K) + ((u⁻¹ : Kˣ) : K)) • (fE i * fE j * fE i) := by
  let q : K := u
  let fE : Fin (m - 1) → DotAlgOfFinset K q P S := fun r ↦ DotAlgOfFinset.eDivElem r 1
  have hkill_notS : ∀ {k : GlWeight m}, k ∉ S → weightSum k = c →
      (toDotSubQuot K q m P).map (𝟙 (DotUqGl.obj k)) = 0 := fun hk hsum ↦
    toDotSubQuot_map_id_eq_zero (fun hP ↦ hk ((hS _).mpr ⟨hP, hsum⟩))
  have hq2 : qBinom q 2 1 = (u : K) + ((u⁻¹ : Kˣ) : K) := by
    rw [qBinom_one_right hq.sub_inv_ne_zero]; exact qInt_two_eq u hq.sub_inv_ne_zero
  have he2 : fE i * fE i = ((u : K) + ((u⁻¹ : Kˣ) : K)) •
      DotAlgOfFinset.eDivElem (K := K) (q := q) (P := P) (S := S) i 2 := by
    have hm := ofFinset_eDiv_mul_same (K := K) (q := q) hS i 1 1
    simpa only [fE, show ((1 + 1 : ℕ) : ℤ) = 2 by rfl, hq2] using hm
  dsimp only
  rw [he2, smul_mul_assoc, mul_assoc (fE j), he2, mul_smul_comm, ← smul_add]
  congr 1
  funext ⟨l, k⟩
  rw [DotAlgOfFinset.add_apply, ofFinset_eDiv_eDiv_apply hS, ofFinset_eDiv_eDiv_apply hS]
  have htriple : ((fE i * fE j * fE i : DotAlgOfFinset K q P S)) (l, k) =
      if h : l.val = k.val + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i then
        (toDotSubQuot K q m P).map
          (DotUqGl.eDiv i 1 k.val ≫ DotUqGl.eDiv j 1 (k.val + 1 • simpleRoot i) ≫
            DotUqGl.eDiv i 1 (k.val + 1 • simpleRoot i + 1 • simpleRoot j)) ≫
          eqToHom (by rw [h])
      else 0 := by
    rw [DotAlgOfFinset.mul_apply]
    by_cases hmid : k.val + 1 • simpleRoot i ∈ S
    · rw [Finset.sum_eq_single ⟨k.val + 1 • simpleRoot i, hmid⟩]
      · rw [ofFinset_eDiv_eDiv_apply hS]
        simp only [fE, DotAlgOfFinset.eDivElem, ↓reduceDIte, eqToHom_refl, Category.comp_id]
        split_ifs with h
        · simp only [Functor.map_comp, Category.assoc]
        · simp
      · intro μ _ hμ
        have hne : μ.val ≠ k.val + 1 • simpleRoot i := fun h ↦ hμ (Subtype.ext h)
        simp only [fE, DotAlgOfFinset.eDivElem, hne, ↓reduceDIte, Limits.zero_comp]
      · simp
    · rw [Finset.sum_eq_zero]
      · split_ifs with h
        · symm
          have hk_sum : weightSum (k.val + 1 • simpleRoot i) = c := by
            rw [weightSum_add, weightSum_nsmul, weightSum_simpleRoot, mul_zero, add_zero]
            exact ((hS k.val).mp k.property).right
          have hzero := hkill_notS hmid hk_sum
          rw [Functor.map_comp,
            ← Category.comp_id ((toDotSubQuot K q m P).map (DotUqGl.eDiv i 1 k.val)),
            ← (toDotSubQuot K q m P).map_id, hzero,
            Limits.comp_zero, Limits.zero_comp, Limits.zero_comp]
        · rfl
      · intro ν _
        have hne : ν.val ≠ k.val + 1 • simpleRoot i := fun h ↦ hmid (h ▸ ν.property)
        simp only [fE, DotAlgOfFinset.eDivElem, hne, ↓reduceDIte, Limits.zero_comp]
  rw [htriple]
  have ha1 : k.val + 1 • simpleRoot j + 2 • simpleRoot i =
      k.val + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i := by abel
  have ha2 : k.val + 2 • simpleRoot i + 1 • simpleRoot j =
      k.val + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i := by abel
  by_cases h : l.val = k.val + 1 • simpleRoot i + 1 • simpleRoot j + 1 • simpleRoot i
  · rw [dite_eq_left_of_eq_true (eq_true (h.trans ha1.symm)),
      dite_eq_left_of_eq_true (eq_true (h.trans ha2.symm)), dite_eq_left_of_eq_true (eq_true h)]
    have hrel := dotSubQuot_rel_zero P
      (DotRelPred.rel_serre_E (K := K) (q := q) (m := m) hadj k.val)
    simp only [Functor.map_sub, Functor.map_add, Functor.map_comp, sub_eq_zero] at hrel
    have hrel' : (toDotSubQuot K q m P).map
          (DotUqGl.eDiv i 1 k.val ≫ DotUqGl.eDiv j 1 (k.val + 1 • simpleRoot i) ≫
            DotUqGl.eDiv i 1 (k.val + 1 • simpleRoot i + 1 • simpleRoot j)) =
        (toDotSubQuot K q m P).map
          (DotUqGl.eDiv j 1 k.val ≫ DotUqGl.eDiv i 2 (k.val + 1 • simpleRoot j)) ≫
          eqToHom (by rw [ha1]) +
        (toDotSubQuot K q m P).map
          (DotUqGl.eDiv i 2 k.val ≫ DotUqGl.eDiv j 1 (k.val + 2 • simpleRoot i)) ≫
          eqToHom (by rw [ha2]) := by
      simpa [DotUqGl.eDiv, DotUqGl.obj, eqToHom_map, Functor.map_comp,
        Category.assoc] using hrel
    rw [hrel', Preadditive.add_comp, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans]
  · rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦ h (h1.trans ha1)),
      dite_eq_right_of_eq_false (eq_false fun h2 ↦ h (h2.trans ha2)),
      dite_eq_right_of_eq_false (eq_false h), add_zero]

private theorem ofFinset_serre_f {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    let fF := fun r ↦ DotAlgOfFinset.fDivElem (K := K) (q := (u : K)) (P := P) (S := S) r 1
    fF i * fF i * fF j + fF j * fF i * fF i =
      ((u : K) + ((u⁻¹ : Kˣ) : K)) • (fF i * fF j * fF i) := by
  let q : K := u
  let fF : Fin (m - 1) → DotAlgOfFinset K q P S := fun r ↦ DotAlgOfFinset.fDivElem r 1
  have hkill_notS : ∀ {k : GlWeight m}, k ∉ S → weightSum k = c →
      (toDotSubQuot K q m P).map (𝟙 (DotUqGl.obj k)) = 0 := fun hk hsum ↦
    toDotSubQuot_map_id_eq_zero (fun hP ↦ hk ((hS _).mpr ⟨hP, hsum⟩))
  have hq2 : qBinom q 2 1 = (u : K) + ((u⁻¹ : Kˣ) : K) := by
    rw [qBinom_one_right hq.sub_inv_ne_zero]; exact qInt_two_eq u hq.sub_inv_ne_zero
  have hf2 : fF i * fF i = ((u : K) + ((u⁻¹ : Kˣ) : K)) •
      DotAlgOfFinset.fDivElem (K := K) (q := q) (P := P) (S := S) i 2 := by
    have hm := ofFinset_fDiv_mul_same (K := K) (q := q) hS i 1 1
    simpa only [fF, show ((1 + 1 : ℕ) : ℤ) = 2 by rfl, hq2] using hm
  dsimp only
  rw [hf2, smul_mul_assoc, mul_assoc (fF j), hf2, mul_smul_comm, ← smul_add]
  congr 1
  funext ⟨l, k⟩
  rw [DotAlgOfFinset.add_apply, ofFinset_fDiv_fDiv_apply hS, ofFinset_fDiv_fDiv_apply hS]
  have htriple : ((fF i * fF j * fF i : DotAlgOfFinset K q P S)) (l, k) =
      if h : l.val = k.val - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i then
        (toDotSubQuot K q m P).map
          (DotUqGl.fDiv i 1 k.val ≫ DotUqGl.fDiv j 1 (k.val - 1 • simpleRoot i) ≫
            DotUqGl.fDiv i 1 (k.val - 1 • simpleRoot i - 1 • simpleRoot j)) ≫
          eqToHom (by rw [h])
      else 0 := by
    rw [DotAlgOfFinset.mul_apply]
    by_cases hmid : k.val - 1 • simpleRoot i ∈ S
    · rw [Finset.sum_eq_single ⟨k.val - 1 • simpleRoot i, hmid⟩]
      · rw [ofFinset_fDiv_fDiv_apply hS]
        simp only [fF, DotAlgOfFinset.fDivElem, ↓reduceDIte, eqToHom_refl, Category.comp_id]
        split_ifs with h
        · simp only [Functor.map_comp, Category.assoc]
        · simp
      · intro μ _ hμ
        have hne : μ.val ≠ k.val - 1 • simpleRoot i := fun h ↦ hμ (Subtype.ext h)
        simp only [fF, DotAlgOfFinset.fDivElem, hne, ↓reduceDIte, Limits.zero_comp]
      · simp
    · rw [Finset.sum_eq_zero]
      · split_ifs with h
        · symm
          have hk_sum : weightSum (k.val - 1 • simpleRoot i) = c := by
            rw [weightSum_sub, weightSum_nsmul, weightSum_simpleRoot, mul_zero, sub_zero]
            exact ((hS k.val).mp k.property).right
          have hzero := hkill_notS hmid hk_sum
          rw [Functor.map_comp,
            ← Category.comp_id ((toDotSubQuot K q m P).map (DotUqGl.fDiv i 1 k.val)),
            ← (toDotSubQuot K q m P).map_id, hzero,
            Limits.comp_zero, Limits.zero_comp, Limits.zero_comp]
        · rfl
      · intro ν _
        have hne : ν.val ≠ k.val - 1 • simpleRoot i := fun h ↦ hmid (h ▸ ν.property)
        simp only [fF, DotAlgOfFinset.fDivElem, hne, ↓reduceDIte, Limits.zero_comp]
  rw [htriple]
  have ha1 : k.val - 1 • simpleRoot j - 2 • simpleRoot i =
      k.val - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i := by abel
  have ha2 : k.val - 2 • simpleRoot i - 1 • simpleRoot j =
      k.val - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i := by abel
  by_cases h : l.val = k.val - 1 • simpleRoot i - 1 • simpleRoot j - 1 • simpleRoot i
  · rw [dite_eq_left_of_eq_true (eq_true (h.trans ha1.symm)),
      dite_eq_left_of_eq_true (eq_true (h.trans ha2.symm)), dite_eq_left_of_eq_true (eq_true h)]
    have hrel := dotSubQuot_rel_zero P
      (DotRelPred.rel_serre_F (K := K) (q := q) (m := m) hadj k.val)
    simp only [Functor.map_sub, Functor.map_add, Functor.map_comp, sub_eq_zero] at hrel
    have hrel' : (toDotSubQuot K q m P).map
          (DotUqGl.fDiv i 1 k.val ≫ DotUqGl.fDiv j 1 (k.val - 1 • simpleRoot i) ≫
            DotUqGl.fDiv i 1 (k.val - 1 • simpleRoot i - 1 • simpleRoot j)) =
        (toDotSubQuot K q m P).map
          (DotUqGl.fDiv j 1 k.val ≫ DotUqGl.fDiv i 2 (k.val - 1 • simpleRoot j)) ≫
          eqToHom (by rw [ha1]) +
        (toDotSubQuot K q m P).map
          (DotUqGl.fDiv i 2 k.val ≫ DotUqGl.fDiv j 1 (k.val - 2 • simpleRoot i)) ≫
          eqToHom (by rw [ha2]) := by
      simpa [DotUqGl.fDiv, DotUqGl.obj, eqToHom_map, Functor.map_comp,
        Category.assoc] using hrel
    rw [hrel', Preadditive.add_comp, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans]
  · rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦ h (h1.trans ha1)),
      dite_eq_right_of_eq_false (eq_false fun h2 ↦ h (h2.trans ha2)),
      dite_eq_right_of_eq_false (eq_false h), add_zero]

private theorem ofFinset_ee_comm {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    (DotAlgOfFinset.eDivElem (K := K) (q := q) (P := P) (S := S) i 1) *
        DotAlgOfFinset.eDivElem j 1 =
      DotAlgOfFinset.eDivElem j 1 * DotAlgOfFinset.eDivElem i 1 := by
  funext ⟨l, k⟩
  rw [ofFinset_eDiv_eDiv_apply hS, ofFinset_eDiv_eDiv_apply hS]
  have heq : k.val + 1 • simpleRoot j + 1 • simpleRoot i =
      k.val + 1 • simpleRoot i + 1 • simpleRoot j := by abel
  by_cases h : l.val = k.val + 1 • simpleRoot i + 1 • simpleRoot j
  · rw [dite_eq_left_of_eq_true (eq_true (h.trans heq.symm)), dite_eq_left_of_eq_true (eq_true h)]
    have hrel := dotSubQuot_rel_zero P
      (DotRelPred.rel_comm_E (K := K) (q := q) (m := m) hfar 1 1 k.val)
    simp only [Functor.map_sub, Functor.map_comp, sub_eq_zero] at hrel
    have hrel' : (toDotSubQuot K q m P).map
          (DotUqGl.eDiv j 1 k.val ≫ DotUqGl.eDiv i 1 (k.val + 1 • simpleRoot j)) =
        (toDotSubQuot K q m P).map
          (DotUqGl.eDiv i 1 k.val ≫ DotUqGl.eDiv j 1 (k.val + 1 • simpleRoot i)) ≫
          eqToHom (by rw [heq]) := by
      simpa [DotUqGl.eDiv, DotUqGl.obj, eqToHom_map, Functor.map_comp] using hrel
    rw [hrel', Category.assoc, eqToHom_trans]
  · rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦ h (h1.trans heq)),
      dite_eq_right_of_eq_false (eq_false h)]

private theorem ofFinset_ff_comm {K : Type u} [Field K] {q : K} {m : ℕ}
    {P : GlWeight m → Prop} {S : Finset (GlWeight m)} {c : ℤ}
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    (DotAlgOfFinset.fDivElem (K := K) (q := q) (P := P) (S := S) i 1) *
        DotAlgOfFinset.fDivElem j 1 =
      DotAlgOfFinset.fDivElem j 1 * DotAlgOfFinset.fDivElem i 1 := by
  funext ⟨l, k⟩
  rw [ofFinset_fDiv_fDiv_apply hS, ofFinset_fDiv_fDiv_apply hS]
  have heq : k.val - 1 • simpleRoot j - 1 • simpleRoot i =
      k.val - 1 • simpleRoot i - 1 • simpleRoot j := by abel
  by_cases h : l.val = k.val - 1 • simpleRoot i - 1 • simpleRoot j
  · rw [dite_eq_left_of_eq_true (eq_true (h.trans heq.symm)), dite_eq_left_of_eq_true (eq_true h)]
    have hrel := dotSubQuot_rel_zero P
      (DotRelPred.rel_comm_F (K := K) (q := q) (m := m) hfar 1 1 k.val)
    simp only [Functor.map_sub, Functor.map_comp, sub_eq_zero] at hrel
    have hrel' : (toDotSubQuot K q m P).map
          (DotUqGl.fDiv j 1 k.val ≫ DotUqGl.fDiv i 1 (k.val - 1 • simpleRoot j)) =
        (toDotSubQuot K q m P).map
          (DotUqGl.fDiv i 1 k.val ≫ DotUqGl.fDiv j 1 (k.val - 1 • simpleRoot i)) ≫
          eqToHom (by rw [heq]) := by
      simpa [DotUqGl.fDiv, DotUqGl.obj, eqToHom_map, Functor.map_comp] using hrel
    rw [hrel', Category.assoc, eqToHom_trans]
  · rw [dite_eq_right_of_eq_false (eq_false fun h1 ↦ h (h1.trans heq)),
      dite_eq_right_of_eq_false (eq_false h)]

/-- Canonical $K$-algebra homomorphism from the ring presentation `DotAlgRing K u S` to the
categorical matrix algebra `DotAlgOfFinset K (u : K) P S`. -/
def dotAlgToOfFinset {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    (P : GlWeight m → Prop) (S : Finset (GlWeight m)) (c : ℤ)
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c) :
    DotAlgRing K u S →ₐ[K] DotAlgOfFinset K (u : K) P S :=
  DotAlgRing.lift (u := u) DotAlgOfFinset.idemp (fun i ↦ DotAlgOfFinset.eDivElem i 1)
    (fun i ↦ DotAlgOfFinset.fDivElem i 1) DotAlgOfFinset.idemp_mul_idemp
    DotAlgOfFinset.sum_idemp ofFinset_eDiv_mul_idemp ofFinset_idemp_mul_eDiv
    ofFinset_fDiv_mul_idemp ofFinset_idemp_mul_fDiv (ofFinset_ef_same hq hS)
    (fun hij ↦ ofFinset_ef_ne hS hij) (fun hadj ↦ ofFinset_serre_e hq hS hadj)
    (fun hadj ↦ ofFinset_serre_f hq hS hadj) (fun hfar ↦ ofFinset_ee_comm hS hfar)
    (fun hfar ↦ ofFinset_ff_comm hS hfar)

@[simp]
theorem dotAlgToOfFinset_idemp {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    (P : GlWeight m → Prop) (S : Finset (GlWeight m)) (c : ℤ)
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c) (ν : S) :
    dotAlgToOfFinset hq P S c hS (DotAlgRing.idemp u ν) = DotAlgOfFinset.idemp ν := by
  unfold dotAlgToOfFinset; exact DotAlgRing.lift_idemp ..

@[simp]
theorem dotAlgToOfFinset_genE {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    (P : GlWeight m → Prop) (S : Finset (GlWeight m)) (c : ℤ)
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c) (i : Fin (m - 1)) :
    dotAlgToOfFinset hq P S c hS (DotAlgRing.genE u i) = DotAlgOfFinset.eDivElem i 1 := by
  unfold dotAlgToOfFinset; exact DotAlgRing.lift_genE ..

@[simp]
theorem dotAlgToOfFinset_genF {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    (P : GlWeight m → Prop) (S : Finset (GlWeight m)) (c : ℤ)
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c) (i : Fin (m - 1)) :
    dotAlgToOfFinset hq P S c hS (DotAlgRing.genF u i) = DotAlgOfFinset.fDivElem i 1 := by
  unfold dotAlgToOfFinset; exact DotAlgRing.lift_genF ..

theorem dotAlgToOfFinset_eDiv {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    (P : GlWeight m → Prop) (S : Finset (GlWeight m)) (c : ℤ)
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    (i : Fin (m - 1)) (r : ℕ) :
    dotAlgToOfFinset hq P S c hS (dotAlgEDiv i r) = DotAlgOfFinset.eDivElem i r := by
  induction r with
  | zero =>
    rw [dotAlgEDiv_zero, map_one]
    funext ⟨l, k⟩
    rw [DotAlgOfFinset.one_apply]
    simp only [DotAlgOfFinset.eDivElem, zero_smul, add_zero]
    by_cases hlk : l = k
    · subst hlk; simp only [↓reduceDIte, eqToHom_refl]
      exact (dotSubQuot_eDiv_zero (K := K) (q := (u : K)) P i l.val).symm
    · have hne : l.val ≠ k.val := fun h ↦ hlk (Subtype.ext h)
      simp only [hlk, hne, ↓reduceDIte]
  | succ r ih =>
    have hqi : quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) ≠ 0 :=
      quantumInteger_ne_zero hq (by omega)
    apply smul_right_injective _ hqi
    dsimp only
    rw [← map_smul, ← dotAlgEDiv_succ hq i r, map_mul, dotAlgToOfFinset_genE, ih]
    have hmul := ofFinset_eDiv_mul_same (K := K) (q := (u : K)) hS i r 1
    rw [qBinom_natCast hq (r + 1) r, ← TauCeti.quantumBinomial_symm (u : K) (Nat.le_succ r),
      Nat.add_sub_cancel_left r 1, ← qBinom_natCast hq (r + 1) 1,
      qBinom_one_right hq.sub_inv_ne_zero] at hmul
    exact hmul

theorem dotAlgToOfFinset_fDiv {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    (P : GlWeight m → Prop) (S : Finset (GlWeight m)) (c : ℤ)
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c)
    (i : Fin (m - 1)) (r : ℕ) :
    dotAlgToOfFinset hq P S c hS (dotAlgFDiv i r) = DotAlgOfFinset.fDivElem i r := by
  induction r with
  | zero =>
    rw [dotAlgFDiv_zero, map_one]
    funext ⟨l, k⟩
    rw [DotAlgOfFinset.one_apply]
    simp only [DotAlgOfFinset.fDivElem, zero_smul, sub_zero]
    by_cases hlk : l = k
    · subst hlk; simp only [↓reduceDIte, eqToHom_refl]
      exact (dotSubQuot_fDiv_zero (K := K) (q := (u : K)) P i l.val).symm
    · have hne : l.val ≠ k.val := fun h ↦ hlk (Subtype.ext h)
      simp only [hlk, hne, ↓reduceDIte]
  | succ r ih =>
    have hqi : quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) ≠ 0 :=
      quantumInteger_ne_zero hq (by omega)
    apply smul_right_injective _ hqi
    dsimp only
    rw [← map_smul, ← dotAlgFDiv_succ_right hq i r, map_mul, dotAlgToOfFinset_genF, ih]
    have hmul := ofFinset_fDiv_mul_same (K := K) (q := (u : K)) hS i 1 r
    rw [add_comm 1 r, qBinom_one_right hq.sub_inv_ne_zero] at hmul
    exact hmul

theorem dotAlgToOfFinset_surjective {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ}
    (P : GlWeight m → Prop) (S : Finset (GlWeight m)) (c : ℤ)
    (hS : ∀ ν : GlWeight m, ν ∈ S ↔ P ν ∧ weightSum ν = c) :
    Function.Surjective (dotAlgToOfFinset hq P S c hS) := by
  let q : K := u
  let toCat := dotAlgToOfFinset hq P S c hS
  have hkill_notS : ∀ {k : GlWeight m}, k ∉ S → weightSum k = c →
      (toDotSubQuot K q m P).map (𝟙 (DotUqGl.obj k)) = 0 := fun hk hsum ↦
    toDotSubQuot_map_id_eq_zero (fun hP ↦ hk ((hS _).mpr ⟨hP, hsum⟩))
  have hpath : ∀ {X Y : DotVertex m} (p : Quiver.Path X Y) (hX : X.weight ∈ S) (hY : Y.weight ∈ S),
      ∃ x : DotAlgRing K u S,
        ∀ l k' : S, toCat x (l, k') =
          if h : l = ⟨Y.weight, hY⟩ ∧ k' = ⟨X.weight, hX⟩ then
            eqToHom (by rw [h.right]) ≫
              (toDotSubQuot K q m P).map ((toDotUqGl K q m).map
                (FreeDotUqGl.ofPath (X := ⟨X⟩) (Y := ⟨Y⟩) p)) ≫
              eqToHom (by rw [h.left])
          else 0 := by
    intro X Y p
    induction p with
    | nil =>
      intro hX _
      refine ⟨DotAlgRing.idemp u ⟨X.weight, hX⟩, fun l k' ↦ ?_⟩
      rw [dotAlgToOfFinset_idemp]
      simp only [DotAlgOfFinset.idemp]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [FreeDotUqGl.ofPath_nil, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      · rfl
    | @cons Y Z p a ih =>
      intro hX hZ
      by_cases hY : Y.weight ∈ S
      · obtain ⟨x, hx⟩ := ih hX hY
        rcases Y with ⟨k⟩; rcases Z with ⟨lZ⟩
        cases a with
        | genE i r _ =>
          refine ⟨DotAlgRing.idemp u ⟨k + r • simpleRoot i, hZ⟩ * dotAlgEDiv i r * x,
            fun l k' ↦ ?_⟩
          rw [map_mul, map_mul, dotAlgToOfFinset_idemp, dotAlgToOfFinset_eDiv,
            DotAlgOfFinset.mul_apply, Finset.sum_eq_single ⟨k, hY⟩]
          · rw [DotAlgOfFinset.mul_apply, Finset.sum_eq_single ⟨k + r • simpleRoot i, hZ⟩]
            · rw [hx]
              simp only [DotAlgOfFinset.idemp, DotAlgOfFinset.eDivElem, ↓reduceDIte]
              by_cases hpair : l = ⟨k + r • simpleRoot i, hZ⟩ ∧ k' = ⟨X.weight, hX⟩
              · rcases hpair with ⟨rfl, rfl⟩
                simp only [and_self, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
                have hpath_eq :
                    FreeDotUqGl.ofPath (K := K) (X := ⟨X⟩) (Y := ⟨⟨k + r • simpleRoot i⟩⟩)
                      (p.cons (DotArrow.genE i r k)) =
                    FreeDotUqGl.ofPath (K := K) (X := ⟨X⟩) (Y := ⟨⟨k⟩⟩) p ≫
                      FreeDotUqGl.eDiv i r k :=
                  FreeDotUqGl.ofPath_comp (K := K) (X := ⟨X⟩) (Y := ⟨⟨k⟩⟩)
                    (Z := ⟨⟨k + r • simpleRoot i⟩⟩) p (Quiver.Hom.toPath (DotArrow.genE i r k))
                rw [hpath_eq, Functor.map_comp, Functor.map_comp,
                  dite_eq_left_of_eq_true (eq_true ⟨rfl, trivial⟩)]
                rfl
              · have hpair' : ¬ (l = ⟨fun i_1 ↦ k i_1 + (r • simpleRoot i) i_1, hZ⟩ ∧
                    k' = ⟨X.weight, hX⟩) := hpair
                rw [dite_eq_right_of_eq_false (eq_false hpair')]
                by_cases hl : l = ⟨k + r • simpleRoot i, hZ⟩
                · have hk' : k' ≠ ⟨X.weight, hX⟩ := fun h ↦ hpair ⟨hl, h⟩
                  simp only [hk', and_false, ↓reduceDIte, Limits.zero_comp]
                · simp only [hl, false_and, ↓reduceDIte, Limits.comp_zero]
            · intro μ _ hμ
              simp only [DotAlgOfFinset.idemp, hμ, and_false, ↓reduceDIte, Limits.comp_zero]
            · simp
          · intro μ _ hμ; rw [hx]; simp only [hμ, false_and, ↓reduceDIte, Limits.zero_comp]
          · simp
        | genF i r _ =>
          refine ⟨DotAlgRing.idemp u ⟨k - r • simpleRoot i, hZ⟩ * dotAlgFDiv i r * x,
            fun l k' ↦ ?_⟩
          rw [map_mul, map_mul, dotAlgToOfFinset_idemp, dotAlgToOfFinset_fDiv,
            DotAlgOfFinset.mul_apply, Finset.sum_eq_single ⟨k, hY⟩]
          · rw [DotAlgOfFinset.mul_apply, Finset.sum_eq_single ⟨k - r • simpleRoot i, hZ⟩]
            · rw [hx]
              simp only [DotAlgOfFinset.idemp, DotAlgOfFinset.fDivElem, ↓reduceDIte]
              by_cases hpair : l = ⟨k - r • simpleRoot i, hZ⟩ ∧ k' = ⟨X.weight, hX⟩
              · rcases hpair with ⟨rfl, rfl⟩
                simp only [and_self, ↓reduceDIte, eqToHom_refl, Category.id_comp, Category.comp_id]
                have hpath_eq :
                    FreeDotUqGl.ofPath (K := K) (X := ⟨X⟩) (Y := ⟨⟨k - r • simpleRoot i⟩⟩)
                      (p.cons (DotArrow.genF i r k)) =
                    FreeDotUqGl.ofPath (K := K) (X := ⟨X⟩) (Y := ⟨⟨k⟩⟩) p ≫
                      FreeDotUqGl.fDiv i r k :=
                  FreeDotUqGl.ofPath_comp (K := K) (X := ⟨X⟩) (Y := ⟨⟨k⟩⟩)
                    (Z := ⟨⟨k - r • simpleRoot i⟩⟩) p (Quiver.Hom.toPath (DotArrow.genF i r k))
                rw [hpath_eq, Functor.map_comp, Functor.map_comp,
                  dite_eq_left_of_eq_true (eq_true ⟨rfl, trivial⟩)]
                rfl
              · have hpair' : ¬ (l = ⟨fun i_1 ↦ k i_1 - (r • simpleRoot i) i_1, hZ⟩ ∧
                    k' = ⟨X.weight, hX⟩) := hpair
                rw [dite_eq_right_of_eq_false (eq_false hpair')]
                by_cases hl : l = ⟨k - r • simpleRoot i, hZ⟩
                · have hk' : k' ≠ ⟨X.weight, hX⟩ := fun h ↦ hpair ⟨hl, h⟩
                  simp only [hk', and_false, ↓reduceDIte, Limits.zero_comp]
                · simp only [hl, false_and, ↓reduceDIte, Limits.comp_zero]
            · intro μ _ hμ
              simp only [DotAlgOfFinset.idemp, hμ, and_false, ↓reduceDIte, Limits.comp_zero]
            · simp
          · intro μ _ hμ; rw [hx]; simp only [hμ, false_and, ↓reduceDIte, Limits.zero_comp]
          · simp
      · refine ⟨0, fun l k' ↦ ?_⟩
        rw [map_zero, DotAlgOfFinset.zero_apply]
        split_ifs with hpair
        · symm
          have hYsum : weightSum Y.weight = c :=
            (dotPath_weightSum_eq p).trans ((hS X.weight).mp hX).right
          have hzero : (toDotSubQuot K q m P).map (𝟙 ((toDotUqGl K q m).obj ⟨Y⟩)) = 0 :=
            hkill_notS hY hYsum
          have hpath_eq :
              FreeDotUqGl.ofPath (K := K) (X := ⟨X⟩) (Y := ⟨Z⟩) (p.cons a) =
              FreeDotUqGl.ofPath (K := K) (X := ⟨X⟩) (Y := ⟨Y⟩) p ≫
                FreeDotUqGl.ofPath (K := K) (X := ⟨Y⟩) (Y := ⟨Z⟩) a.toPath :=
            FreeDotUqGl.ofPath_comp (K := K) p a.toPath
          rw [hpath_eq, Functor.map_comp, Functor.map_comp,
            ← Category.comp_id
              ((toDotSubQuot K q m P).map ((toDotUqGl K q m).map (FreeDotUqGl.ofPath p))),
            ← (toDotSubQuot K q m P).map_id, hzero,
            Limits.comp_zero, Limits.zero_comp, Limits.zero_comp,
            Limits.comp_zero]
        · rfl
  intro a
  have hentry : ∀ (l k : S), ∃ x : DotAlgRing K u S,
      ∀ (l' k' : S), toCat x (l', k') =
        if h : l' = l ∧ k' = k then
          eqToHom (by rw [h.right]) ≫ a (l, k) ≫ eqToHom (by rw [h.left])
        else 0 := by
    intro l k
    obtain ⟨f₁, hf₁⟩ := (toDotSubQuot K q m P).map_surjective (a (l, k))
    obtain ⟨f₀, hf₀⟩ := (toDotUqGl K q m).map_surjective f₁
    rw [← hf₁, ← hf₀]
    clear hf₁ hf₀ f₁
    induction f₀ using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, fun l' k' ↦ ?_⟩; rw [map_zero, DotAlgOfFinset.zero_apply]; split_ifs <;> simp
    | add g₁ g₂ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁⟩ := ih₁
      obtain ⟨x₂, hx₂⟩ := ih₂
      refine ⟨x₁ + x₂, fun l' k' ↦ ?_⟩
      rw [map_add, DotAlgOfFinset.add_apply, hx₁, hx₂]
      split_ifs
      · rw [Functor.map_add, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
      · simp
    | single p r =>
      obtain ⟨x, hx⟩ := hpath p k.property l.property
      refine ⟨r • x, fun l' k' ↦ ?_⟩
      rw [map_smul, DotAlgOfFinset.smul_apply, hx]
      have hsr : (Finsupp.single p r :
          FreeDotUqGl.ofWeight k.val ⟶ FreeDotUqGl.ofWeight l.val) =
          r • FreeDotUqGl.ofPath p := by
        dsimp only [FreeDotUqGl.ofPath]
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      split_ifs with h
      · rw [hsr, Functor.map_smul, Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
      · simp
  choose xEntry hxEntry using hentry
  refine ⟨∑ l : S, ∑ k : S, xEntry l k, ?_⟩
  funext ⟨l₀, k₀⟩
  rw [map_sum, DotAlgOfFinset.sum_apply]
  rw [Finset.sum_eq_single l₀]
  · rw [map_sum, DotAlgOfFinset.sum_apply, Finset.sum_eq_single k₀]
    · rw [hxEntry]; simp
    · intro k _ hk; rw [hxEntry]; simp [Ne.symm hk]
    · simp
  · intro l _ hl
    rw [map_sum, DotAlgOfFinset.sum_apply]
    apply Finset.sum_eq_zero; intro k _; rw [hxEntry]; simp [Ne.symm hl]
  · simp

end ForwardHom

end Papers.arxiv_1210_6437

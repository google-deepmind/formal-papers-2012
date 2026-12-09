/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweDeriv

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Lemma 4.2.3 (`lem:Eaction`) and Commuting `DotAlgRing` Bimodule Action on `QExtNMDeg`

Computes the exact action of $E_p, F_p, K_p \in U_q(\mathfrak{gl}_m)$ on the ordered monomial
basis `bzTuple q S` (**Lemma 4.2.3**, `webs.tex` lines 1066–1069), proves that it coincides with
`qExtNMLadderE` and `qExtNMLadderF` under `bzExtAlgDegEquiv`, and constructs the
`DotAlgRing K u (nBoundedSumFinset m n K_deg)`-representation `qExtNMDegDotAlgRep` on
`QExtNMDeg K n m K_deg`.
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### 3. Lemma 4.2.3 (`lem:Eaction`) and Commuting `DotAlgRing` Representations -/

section Lemma43

variable {K : Type u} [Field K]

/-- Right multiplication of `bzCol q S j` by `bzGen q r j`: equals `0` if `r ∈ S`, else
`(-q)^(invCount S {r}) • bzCol q (insert r S) j`. -/
theorem bzCol_mul_bzGen (q : K) {n m : ℕ} (S : Finset (Fin n)) (r : Fin n) (j : Fin m) :
    bzCol (K := K) q S j * bzGen q r j =
      if r ∈ S then 0
      else (-q) ^ (invCount S {r}) • bzCol q (insert r S) j := by
  induction hn : S.card using Nat.strongRecOn generalizing S with
  | ind k ih =>
    by_cases hE : S = ∅
    · subst hE
      have h1 : bzCol (K := K) q {r} j = bzGen q r j := by
        simpa [bzCol_empty] using bzCol_insert_max (K := K) (S := ∅) (a := r) q (by simp) j
      simp [bzCol_empty, h1]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      let a := S.max' hne
      let S' := S.erase a
      have haS : a ∈ S := Finset.max'_mem S hne
      have hanot : a ∉ S' := Finset.notMem_erase a S
      have hmax : ∀ x ∈ S', x < a := fun x hx ↦
        lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      have hS_eq : S = insert a S' := (Finset.insert_erase haS).symm
      have hcard' : S'.card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem haS
      rw [hS_eq, bzCol_insert_max q hmax j, mul_assoc, ih S'.card hcard' S' rfl]
      by_cases hra : r = a
      · subst hra
        have hmem : a ∈ insert a S' := Finset.mem_insert_self a S'
        simp only [hanot, hmem, ↓reduceIte, mul_smul_comm]
        rw [bzGen_mul_bzCol]
        simp
      · by_cases hrS' : r ∈ S'
        · have hmem : r ∈ insert a S' := Finset.mem_insert_of_mem hrS'
          simp [hrS', hmem]
        · have hnot : r ∉ insert a S' := by simp [hra, hrS']
          simp only [hrS', hnot, ↓reduceIte, mul_smul_comm]
          by_cases hlt : r < a
          · have hmax2 : ∀ x ∈ insert r S', x < a := fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hlt
              · exact hmax x hx'
            rw [← bzCol_insert_max q hmax2 j, Finset.insert_comm a r S']
            congr 1
            have hinv : invCount (insert a S') {r} = invCount S' {r} := by
              rw [invCount_singleton_right, invCount_singleton_right]
              congr 1; ext x
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hx, hxr⟩
                · exact (lt_asymm hlt hxr).elim
                · exact ⟨hx, hxr⟩
              · rintro ⟨hx, hxr⟩; exact ⟨Or.inr hx, hxr⟩
            rw [hinv]
          · have hgt : a < r := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hra)
            have hmax_r : ∀ x ∈ S', x < r := fun x hx ↦ lt_trans (hmax x hx) hgt
            have hmax_ar : ∀ x ∈ insert a S', x < r := fun x hx ↦ by
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact hgt
              · exact hmax_r x hx'
            rw [bzCol_insert_max q hmax_r j, ← mul_assoc, bzGen_same_col q hgt j,
              smul_mul_assoc, mul_assoc, ← bzCol_insert_max q hmax j,
              ← bzCol_insert_max q hmax_ar j, smul_smul]
            congr 1
            have hinv : invCount (insert a S') {r} = invCount S' {r} + 1 := by
              rw [invCount_singleton_right, invCount_singleton_right]
              have hfilt : (insert a S').filter (· < r) = insert a (S'.filter (· < r)) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | hx, hxr⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hx, hxr⟩
                · rintro (rfl | ⟨hx, hxr⟩)
                  · exact ⟨Or.inl rfl, hgt⟩
                  · exact ⟨Or.inr hx, hxr⟩
              have hnot_a : a ∉ S'.filter (· < r) := fun h ↦ hanot (Finset.mem_filter.mp h).left
              rw [hfilt, Finset.card_insert_of_notMem hnot_a]
            rw [hinv, pow_succ]

/-- Action of $K_p$ on a single column monomial `bzCol q S c`. -/
theorem bzActK_bzCol (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzActK q hq0 p (bzCol q S c) = (bzKScale q p c) ^ S.card • bzCol q S c := by
  induction hn : S.card using Nat.strongRecOn generalizing S with
  | ind k ih =>
    by_cases hE : S = ∅
    · subst hE; subst hn; simp [bzCol_empty]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      let a := S.max' hne
      let S' := S.erase a
      have haS : a ∈ S := Finset.max'_mem S hne
      have hanot : a ∉ S' := Finset.notMem_erase a S
      have hmax : ∀ x ∈ S', x < a := fun x hx ↦
        lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      have hS_eq : S = insert a S' := (Finset.insert_erase haS).symm
      have hcard' : S'.card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem haS
      rw [← hn, hS_eq, bzCol_insert_max q hmax c, map_mul, bzActK_bzGen,
        ih S'.card hcard' S' rfl, smul_mul_assoc, mul_smul_comm, smul_smul,
        Finset.card_insert_of_notMem hanot, pow_succ']

/-- Action of $K_p^{-1}$ on a single column monomial `bzCol q S c`. -/
theorem bzActKInv_bzCol (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzActKInv q hq0 p (bzCol q S c) = ((bzKScale q p c)⁻¹) ^ S.card • bzCol q S c := by
  induction hn : S.card using Nat.strongRecOn generalizing S with
  | ind k ih =>
    by_cases hE : S = ∅
    · subst hE; subst hn; simp [bzCol_empty]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      let a := S.max' hne
      let S' := S.erase a
      have haS : a ∈ S := Finset.max'_mem S hne
      have hanot : a ∉ S' := Finset.notMem_erase a S
      have hmax : ∀ x ∈ S', x < a := fun x hx ↦
        lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      have hS_eq : S = insert a S' := (Finset.insert_erase haS).symm
      have hcard' : S'.card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem haS
      rw [← hn, hS_eq, bzCol_insert_max q hmax c, map_mul, bzActKInv_bzGen,
        ih S'.card hcard' S' rfl, smul_mul_assoc, mul_smul_comm, smul_smul,
        Finset.card_insert_of_notMem hanot, pow_succ']

/-- Action of $K_p$ on a tuple monomial `bzTuple q S`: eigenvalue $q^{|S_p| - |S_{p+1}|}$. -/
theorem bzActK_bzTuple (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) :
    bzActK q hq0 p (bzTuple q S) =
      (q ^ (((S ⟨p.val, by omega⟩).card : ℤ) - ((S ⟨p.val + 1, by omega⟩).card : ℤ))) •
        bzTuple q S := by
  have hprod : ∀ L : List (Fin m),
      bzActK q hq0 p ((L.map fun c ↦ bzCol q (S c) c).prod) =
        (L.map fun c ↦ (bzKScale q p c) ^ (S c).card).prod •
          (L.map fun c ↦ bzCol q (S c) c).prod := by
    intro L
    induction L with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, bzActK_bzCol, ih, smul_mul_assoc,
        mul_smul_comm, smul_smul]
      rw [mul_comm]
  rw [bzTuple_eq, hprod]
  congr 1
  have hfin : ((List.finRange m).map fun c ↦ (bzKScale q p c) ^ (S c).card).prod =
      ∏ c : Fin m, (bzKScale q p c) ^ (S c).card := by
    rw [← Fin.prod_univ_def]
  rw [hfin]
  let p0 : Fin m := ⟨p.val, by omega⟩
  let p1 : Fin m := ⟨p.val + 1, by omega⟩
  have hne : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  have hp0 : p0 ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hp1 : p1 ∈ (Finset.univ : Finset (Fin m)).erase p0 :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hp0, ← Finset.mul_prod_erase _ _ hp1]
  have hrest : (∏ c ∈ (Finset.univ.erase p0).erase p1, (bzKScale q p c) ^ (S c).card) = 1 := by
    refine Finset.prod_eq_one fun c hc ↦ ?_
    have hc1 : c ≠ p1 := (Finset.mem_erase.mp hc).left
    have hc0 : c ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).right).left
    have hv0 : c.val ≠ p.val := fun h ↦ hc0 (Fin.ext h)
    have hv1 : c.val ≠ p.val + 1 := fun h ↦ hc1 (Fin.ext h)
    rw [bzKScale_other q p c hv0 hv1, one_pow]
  rw [hrest, mul_one]
  have hk0 : bzKScale q p p0 = q := bzKScale_left q p
  have hk1 : bzKScale q p p1 = q⁻¹ := bzKScale_right q p
  rw [hk0, hk1, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0,
    sub_eq_add_neg]

/-- Action of $K_p^{-1}$ on a tuple monomial `bzTuple q S`. -/
theorem bzActKInv_bzTuple (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) :
    bzActKInv q hq0 p (bzTuple q S) =
      (q ^ (-(((S ⟨p.val, by omega⟩).card : ℤ) - ((S ⟨p.val + 1, by omega⟩).card : ℤ)))) •
        bzTuple q S := by
  have hprod : ∀ L : List (Fin m),
      bzActKInv q hq0 p ((L.map fun c ↦ bzCol q (S c) c).prod) =
        (L.map fun c ↦ ((bzKScale q p c)⁻¹) ^ (S c).card).prod •
          (L.map fun c ↦ bzCol q (S c) c).prod := by
    intro L
    induction L with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, bzActKInv_bzCol, ih, smul_mul_assoc,
        mul_smul_comm, smul_smul]
      rw [mul_comm]
  rw [bzTuple_eq, hprod]
  congr 1
  have hfin : ((List.finRange m).map fun c ↦ ((bzKScale q p c)⁻¹) ^ (S c).card).prod =
      ∏ c : Fin m, ((bzKScale q p c)⁻¹) ^ (S c).card := by
    rw [← Fin.prod_univ_def]
  rw [hfin]
  let p0 : Fin m := ⟨p.val, by omega⟩
  let p1 : Fin m := ⟨p.val + 1, by omega⟩
  have hne : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  have hp0 : p0 ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hp1 : p1 ∈ (Finset.univ : Finset (Fin m)).erase p0 :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ hp0, ← Finset.mul_prod_erase _ _ hp1]
  have hrest :
      (∏ c ∈ (Finset.univ.erase p0).erase p1, ((bzKScale q p c)⁻¹) ^ (S c).card) = 1 := by
    refine Finset.prod_eq_one fun c hc ↦ ?_
    have hc1 : c ≠ p1 := (Finset.mem_erase.mp hc).left
    have hc0 : c ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).right).left
    have hv0 : c.val ≠ p.val := fun h ↦ hc0 (Fin.ext h)
    have hv1 : c.val ≠ p.val + 1 := fun h ↦ hc1 (Fin.ext h)
    rw [bzKScale_other q p c hv0 hv1, inv_one, one_pow]
  rw [hrest, mul_one]
  have hk0 : (bzKScale q p p0)⁻¹ = q⁻¹ := by rw [bzKScale_left]
  have hk1 : (bzKScale q p p1)⁻¹ = q := by rw [bzKScale_right, inv_inv]
  rw [hk0, hk1, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0]
  congr 1; ring

/-- Action of $E_p$ on a single column monomial `bzCol q S c`. -/
theorem bzActE_bzCol (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzActE q hq0 p (bzCol q S c) =
      if c = ⟨p.val + 1, by omega⟩ then
        ((-1 : K) ^ (S.card + 1)) •
          ∑ r ∈ S, ((-q) ^ (-((S.filter (· < r)).card : ℤ))) •
            (bzGen q r ⟨p.val, by omega⟩ * bzCol q (S.erase r) ⟨p.val + 1, by omega⟩)
      else 0 := by
  let p0 : Fin m := ⟨p.val, by omega⟩
  let p1 : Fin m := ⟨p.val + 1, by omega⟩
  have hp01 : p0 < p1 := Fin.mk_lt_mk.mpr (by omega)
  induction hn : S.card using Nat.strongRecOn generalizing S with
  | ind k ih =>
    by_cases hE : S = ∅
    · subst hE; simp [bzCol_empty]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      let a := S.max' hne
      let S' := S.erase a
      have haS : a ∈ S := Finset.max'_mem S hne
      have hanot : a ∉ S' := Finset.notMem_erase a S
      have hmax : ∀ x ∈ S', x < a := fun x hx ↦
        lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      have hS_eq : S = insert a S' := (Finset.insert_erase haS).symm
      have hcardS : S.card = S'.card + 1 := by rw [hS_eq, Finset.card_insert_of_notMem hanot]
      have hcard' : S'.card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem haS
      rw [← hn, hS_eq, bzCol_insert_max q hmax c, bzActE_mul, bzActE_bzGen, bzActK_bzCol,
        ih S'.card hcard' S' rfl]
      by_cases hc : c = p1
      · subst hc
        have hkp1 : bzKScale q p p1 = q⁻¹ := bzKScale_right q p
        simp only [hkp1, p1, ↓reduceIte, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
        rw [Finset.sum_insert hanot, Finset.card_insert_of_notMem hanot]
        have ht_a :
            (q⁻¹ ^ S'.card) • (bzGen (K := K) q a p0 * bzCol q S' p1) =
            ((-1 : K) ^ (S'.card + 1 + 1) *
              (-q) ^ (-(((insert a S').filter (· < a)).card : ℤ))) •
              (bzGen q a p0 * bzCol q ((insert a S').erase a) p1) := by
          have hfa : (insert a S').filter (· < a) = S' := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxa⟩
              · exact (lt_irrefl a hxa).elim
              · exact hx
            · intro hx; exact ⟨Or.inr hx, hmax x hx⟩
          rw [Finset.erase_insert hanot, hfa]
          congr 1
          rw [zpow_neg, zpow_natCast, neg_pow q S'.card, mul_inv_rev, ← inv_pow, ← inv_pow,
            inv_neg_one, Nat.add_assoc S'.card 1 1, pow_add, pow_two]
          have hsq : (-1 : K) ^ S'.card * (-1 : K) ^ S'.card = 1 := by
            rw [← mul_pow]; simp
          calc q⁻¹ ^ S'.card
              = 1 * q⁻¹ ^ S'.card := (one_mul _).symm
            _ = (-1 : K) ^ S'.card * (-1 : K) ^ S'.card * q⁻¹ ^ S'.card := by rw [hsq]
            _ = (-1 : K) ^ S'.card * (-1 * -1) * (q⁻¹ ^ S'.card * (-1) ^ S'.card) := by ring
        have ht_sum :
            (∑ r ∈ S',
              ((-1 : K) ^ (S'.card + 1) * (-q) ^ (-((S'.filter (· < r)).card : ℤ))) •
                (bzGen (K := K) q a p1 * (bzGen q r p0 * bzCol q (S'.erase r) p1))) =
            ∑ r ∈ S',
              ((-1 : K) ^ (S'.card + 1 + 1) *
                (-q) ^ (-(((insert a S').filter (· < r)).card : ℤ))) •
                (bzGen q r p0 * bzCol q ((insert a S').erase r) p1) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hra : r < a := hmax r hr
          have hne_ra : r ≠ a := ne_of_lt hra
          have hcomm : bzGen (K := K) q a p1 * bzGen q r p0 = -(bzGen q r p0 * bzGen q a p1) := by
            have h := bzGen_lt_lt (K := K) q hra hp01
            rw [h, neg_neg]
          have hmax_er : ∀ x ∈ S'.erase r, x < a := fun x hx ↦
            hmax x (Finset.mem_of_mem_erase hx)
          have her : (insert a S').erase r = insert a (S'.erase r) :=
            Finset.erase_insert_of_ne hne_ra.symm
          have hfr : (insert a S').filter (· < r) = S'.filter (· < r) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxr⟩
              · exact (lt_asymm hra hxr).elim
              · exact ⟨hx, hxr⟩
            · rintro ⟨hx, hxr⟩; exact ⟨Or.inr hx, hxr⟩
          rw [← mul_assoc, hcomm, neg_mul, mul_assoc, ← bzCol_insert_max q hmax_er p1, ← her,
            hfr, smul_neg, ← neg_smul]
          congr 1; rw [pow_succ]; ring
        simp_rw [smul_smul]
        rw [ht_a, ht_sum]
      · dsimp only [p1] at hc
        simp [hc]

/-- Action of $F_p$ on a single column monomial `bzCol q S c`. -/
theorem bzActF_bzCol (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzActF q hq0 p (bzCol q S c) =
      if c = ⟨p.val, by omega⟩ then
        ((-1 : K) ^ (S.card + 1)) •
          ∑ r ∈ S, ((-q) ^ (-((S.filter (r < ·)).card : ℤ))) •
            (bzCol q (S.erase r) ⟨p.val, by omega⟩ * bzGen q r ⟨p.val + 1, by omega⟩)
      else 0 := by
  let p0 : Fin m := ⟨p.val, by omega⟩
  let p1 : Fin m := ⟨p.val + 1, by omega⟩
  have hp01 : p0 < p1 := Fin.mk_lt_mk.mpr (by omega)
  induction hn : S.card using Nat.strongRecOn generalizing S with
  | ind k ih =>
    by_cases hE : S = ∅
    · subst hE; simp [bzCol_empty]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      let a := S.max' hne
      let S' := S.erase a
      have haS : a ∈ S := Finset.max'_mem S hne
      have hanot : a ∉ S' := Finset.notMem_erase a S
      have hmax : ∀ x ∈ S', x < a := fun x hx ↦
        lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      have hS_eq : S = insert a S' := (Finset.insert_erase haS).symm
      have hcard' : S'.card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem haS
      rw [← hn, hS_eq, bzCol_insert_max q hmax c, bzActF_mul, bzActF_bzGen, bzActKInv_bzGen,
        ih S'.card hcard' S' rfl]
      by_cases hc : c = p0
      · subst hc
        have hkp0 : (bzKScale q p p0)⁻¹ = q⁻¹ := by rw [bzKScale_left]
        simp only [hkp0, p0, ↓reduceIte, smul_mul_assoc, mul_smul_comm, Finset.mul_sum,
          Finset.smul_sum]
        rw [Finset.sum_insert hanot, Finset.card_insert_of_notMem hanot]
        simp_rw [smul_smul]
        have hpass_a : bzGen (K := K) q a p1 * bzCol q S' p0 =
            (-1 : K) ^ S'.card • (bzCol q S' p0 * bzGen q a p1) := by
          rw [bzGen_mul_bzCol_of_lt q hq0 a S' hp01]
          have hanot' : a ∉ S' := hanot
          have hfilt : S'.filter (a < ·) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hmax x hx))
          simp [crossCol_eq, hanot', hfilt]
        have ht_a :
            bzGen (K := K) q a p1 * bzCol q S' p0 =
            ((-1 : K) ^ (S'.card + 1 + 1) *
              (-q) ^ (-(((insert a S').filter (a < ·)).card : ℤ))) •
              (bzCol q ((insert a S').erase a) p0 * bzGen q a p1) := by
          have hfa : (insert a S').filter (a < ·) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact lt_irrefl a
            · exact not_lt.mpr (le_of_lt (hmax x hx'))
          rw [hpass_a, Finset.erase_insert hanot, hfa, Finset.card_empty]
          congr 1; simp [pow_add]
        have ht_sum :
            (∑ r ∈ S',
              ((-1 : K) ^ (S'.card + 1) * ((-q) ^ (-((S'.filter (r < ·)).card : ℤ)) * q⁻¹)) •
                (bzGen (K := K) q a p0 * (bzCol q (S'.erase r) p0 * bzGen q r p1))) =
            ∑ r ∈ S',
              ((-1 : K) ^ (S'.card + 1 + 1) *
                (-q) ^ (-(((insert a S').filter (r < ·)).card : ℤ))) •
                (bzCol q ((insert a S').erase r) p0 * bzGen q r p1) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hra : r < a := hmax r hr
          have hne_ra : r ≠ a := ne_of_lt hra
          have hmax_er : ∀ x ∈ S'.erase r, x < a := fun x hx ↦
            hmax x (Finset.mem_of_mem_erase hx)
          have her : (insert a S').erase r = insert a (S'.erase r) :=
            Finset.erase_insert_of_ne hne_ra.symm
          have hfr : (insert a S').filter (r < ·) = insert a (S'.filter (r < ·)) := by
            ext x; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hrx⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hrx⟩
            · rintro (rfl | ⟨hx, hrx⟩)
              · exact ⟨Or.inl rfl, hra⟩
              · exact ⟨Or.inr hx, hrx⟩
          have hanot_f : a ∉ S'.filter (r < ·) := fun h ↦ hanot (Finset.mem_filter.mp h).left
          rw [← mul_assoc (bzGen (K := K) q a p0), ← bzCol_insert_max q hmax_er p0, ← her, hfr,
            Finset.card_insert_of_notMem hanot_f]
          congr 1
          have hnq : (-q) ≠ 0 := neg_ne_zero.mpr hq0
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hnq, zpow_neg_one,
            inv_neg, pow_succ]
          ring
        rw [ht_a, ht_sum]
      · dsimp only [p0] at hc
        simp [hc]

/-- **Lemma 4.2.3 (`lem:Eaction`, Eq. 1067 of `webs.tex`)**: action of
$E_p \in U_q(\mathfrak{gl}_m)$
on the ordered basis `bzTuple q S` in `BZExtAlg K q n m`. -/
theorem bzActE_bzTuple (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) :
    let p0 : Fin m := ⟨p.val, by omega⟩
    let p1 : Fin m := ⟨p.val + 1, by omega⟩
    bzActE q hq0 p (bzTuple q S) =
      ((-1 : K) ^ ((S p1).card + 1)) •
        ∑ r ∈ S p1,
          if r ∈ S p0 then 0
          else
            ((-q) ^ (-(((S p1).filter (· < r)).card : ℤ)) * (-q) ^ (invCount (S p0) {r})) •
              bzTuple q (Function.update (Function.update S p0 (insert r (S p0)))
                p1 ((S p1).erase r)) := by
  intro p0 p1
  have hne : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  have hlist : List.finRange m =
      (List.finRange m).take p.val ++ [p0, p1] ++ (List.finRange m).drop (p.val + 2) := by
    have h1 : p.val < (List.finRange m).length := by rw [List.length_finRange]; omega
    have h2 : p.val + 1 < (List.finRange m).length := by rw [List.length_finRange]; omega
    have hd1 : (List.finRange m).drop p.val = p0 :: (List.finRange m).drop (p.val + 1) := by
      rw [← List.cons_getElem_drop_succ (h := h1)]; simp [p0]
    have hd2 : (List.finRange m).drop (p.val + 1) = p1 :: (List.finRange m).drop (p.val + 2) := by
      rw [← List.cons_getElem_drop_succ (h := h2)]; simp [p1]
    conv_lhs => rw [← List.take_append_drop p.val (List.finRange m), hd1, hd2]
    simp
  have hprefE : bzActE q hq0 p
      ((((List.finRange m).take p.val).map fun c ↦ bzCol q (S c) c).prod) = 0 := by
    have haux : ∀ L : List (Fin m), (∀ c ∈ L, c ≠ p1) →
        bzActE q hq0 p ((L.map fun c ↦ bzCol q (S c) c).prod) = 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        have hne_c : c ≠ ⟨p.val + 1, by omega⟩ := hL c List.mem_cons_self
        rw [List.map_cons, List.prod_cons, bzActE_mul, bzActE_bzCol]
        simp only [hne_c, ↓reduceIte, zero_mul, zero_add]
        rw [ih (fun x hx ↦ hL x (List.mem_cons_of_mem c hx)), mul_zero]
    refine haux _ fun c hc hcp1 ↦ ?_
    subst hcp1
    obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
    have hlt : idx < p.val := by
      have := hidx; rw [List.length_take, List.length_finRange] at this; omega
    have hval := congrArg Fin.val hEq
    rw [List.getElem_take, List.getElem_finRange] at hval
    dsimp [p1] at hval; omega
  have hsuffE : bzActE q hq0 p
      ((((List.finRange m).drop (p.val + 2)).map fun c ↦ bzCol q (S c) c).prod) = 0 := by
    have haux : ∀ L : List (Fin m), (∀ c ∈ L, c ≠ p1) →
        bzActE q hq0 p ((L.map fun c ↦ bzCol q (S c) c).prod) = 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        have hne_c : c ≠ ⟨p.val + 1, by omega⟩ := hL c List.mem_cons_self
        rw [List.map_cons, List.prod_cons, bzActE_mul, bzActE_bzCol]
        simp only [hne_c, ↓reduceIte, zero_mul, zero_add]
        rw [ih (fun x hx ↦ hL x (List.mem_cons_of_mem c hx)), mul_zero]
    refine haux _ fun c hc hcp1 ↦ ?_
    subst hcp1
    obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
    have hval := congrArg Fin.val hEq
    rw [List.getElem_drop, List.getElem_finRange] at hval
    dsimp [p1] at hval; omega
  have hsuffK : bzActK q hq0 p
      ((((List.finRange m).drop (p.val + 2)).map fun c ↦ bzCol q (S c) c).prod) =
      (((List.finRange m).drop (p.val + 2)).map fun c ↦ bzCol q (S c) c).prod := by
    have haux : ∀ L : List (Fin m), (∀ c ∈ L, c ≠ p0 ∧ c ≠ p1) →
        bzActK q hq0 p ((L.map fun c ↦ bzCol q (S c) c).prod) =
          (L.map fun c ↦ bzCol q (S c) c).prod := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        rw [List.map_cons, List.prod_cons, map_mul, bzActK_bzCol,
          ih (fun x hx ↦ hL x (List.mem_cons_of_mem c hx))]
        have h0 : c.val ≠ p.val := fun h ↦ (hL c List.mem_cons_self).left (Fin.ext h)
        have h1 : c.val ≠ p.val + 1 := fun h ↦ (hL c List.mem_cons_self).right (Fin.ext h)
        rw [bzKScale_other q p c h0 h1, one_pow, one_smul]
    refine haux _ fun c hc ↦ ?_
    obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
    have hval := congrArg Fin.val hEq
    rw [List.getElem_drop, List.getElem_finRange] at hval
    dsimp at hval
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [p0] at this; omega,
      fun h ↦ by have := congrArg Fin.val h; dsimp [p1] at this; omega⟩
  set P := (((List.finRange m).take p.val).map fun c ↦ bzCol q (S c) c).prod
  set Q := (((List.finRange m).drop (p.val + 2)).map fun c ↦ bzCol q (S c) c).prod
  have hTup : bzTuple q S = P * (bzCol q (S p0) p0 * bzCol q (S p1) p1) * Q := by
    rw [bzTuple_eq, hlist, List.map_append, List.map_append, List.prod_append, List.prod_append]
    simp [P, Q]
  have hne' : p0 ≠ ⟨p.val + 1, by omega⟩ := hne
  rw [hTup, bzActE_mul, hsuffE, mul_zero, add_zero, hsuffK, bzActE_mul, hprefE, zero_mul,
    zero_add, bzActE_mul, bzActE_bzCol, bzActE_bzCol]
  simp only [hne', ↓reduceIte, zero_mul, zero_add]
  dsimp only [p1]
  simp only [↓reduceIte, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc (bzCol q (S p0) p0), bzCol_mul_bzGen]
  by_cases hr : r ∈ S p0
  · simp [hr]
  · simp only [hr, ↓reduceIte, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    set S' := Function.update (Function.update S p0 (insert r (S p0))) p1 ((S p1).erase r)
    have htake : (((List.finRange m).take p.val).map fun c ↦ bzCol q (S' c) c) =
        (((List.finRange m).take p.val).map fun c ↦ bzCol q (S c) c) := by
      refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
      have hlt : idx < p.val := by
        have := hidx; rw [List.length_take, List.length_finRange] at this; omega
      have hval := congrArg Fin.val hEq
      rw [List.getElem_take, List.getElem_finRange] at hval; dsimp at hval
      have h0 : c ≠ p0 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0] at this; omega
      have h1 : c ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p1] at this; omega
      simp [S', Function.update_of_ne h1, Function.update_of_ne h0]
    have hdrop : (((List.finRange m).drop (p.val + 2)).map fun c ↦ bzCol q (S' c) c) =
        (((List.finRange m).drop (p.val + 2)).map fun c ↦ bzCol q (S c) c) := by
      refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
      have hval := congrArg Fin.val hEq
      rw [List.getElem_drop, List.getElem_finRange] at hval; dsimp at hval
      have h0 : c ≠ p0 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0] at this; omega
      have h1 : c ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p1] at this; omega
      simp [S', Function.update_of_ne h1, Function.update_of_ne h0]
    have hTup' : bzTuple q S' =
        P * (bzCol q (insert r (S p0)) p0 * bzCol q ((S p1).erase r) p1) * Q := by
      rw [bzTuple_eq, hlist, List.map_append, List.map_append, List.prod_append, List.prod_append,
        htake, hdrop]
      simp [P, Q, S', Function.update_of_ne hne]
    rw [hTup']

/-- **Lemma 4.2.3 (`lem:Eaction`, Eq. 1069 of `webs.tex`)**: action of
$F_p \in U_q(\mathfrak{gl}_m)$
on the ordered basis `bzTuple q S` in `BZExtAlg K q n m`. -/
theorem bzActF_bzTuple (q : K) (hq0 : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) :
    let p0 : Fin m := ⟨p.val, by omega⟩
    let p1 : Fin m := ⟨p.val + 1, by omega⟩
    bzActF q hq0 p (bzTuple q S) =
      ((-1 : K) ^ ((S p0).card + 1)) •
        ∑ r ∈ S p0,
          if r ∈ S p1 then 0
          else
            ((-q) ^ (-(((S p0).filter (r < ·)).card : ℤ)) * (-q) ^ (invCount {r} (S p1))) •
              bzTuple q (Function.update (Function.update S p0 ((S p0).erase r))
                p1 (insert r (S p1))) := by
  intro p0 p1
  have hne : p0 ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  have hlist : List.finRange m =
      (List.finRange m).take p.val ++ [p0, p1] ++ (List.finRange m).drop (p.val + 2) := by
    have h1 : p.val < (List.finRange m).length := by rw [List.length_finRange]; omega
    have h2 : p.val + 1 < (List.finRange m).length := by rw [List.length_finRange]; omega
    have hd1 : (List.finRange m).drop p.val = p0 :: (List.finRange m).drop (p.val + 1) := by
      rw [← List.cons_getElem_drop_succ (h := h1)]; simp [p0]
    have hd2 : (List.finRange m).drop (p.val + 1) = p1 :: (List.finRange m).drop (p.val + 2) := by
      rw [← List.cons_getElem_drop_succ (h := h2)]; simp [p1]
    conv_lhs => rw [← List.take_append_drop p.val (List.finRange m), hd1, hd2]
    simp
  have hprefF : bzActF q hq0 p
      ((((List.finRange m).take p.val).map fun c ↦ bzCol q (S c) c).prod) = 0 := by
    have haux : ∀ L : List (Fin m), (∀ c ∈ L, c ≠ p0) →
        bzActF q hq0 p ((L.map fun c ↦ bzCol q (S c) c).prod) = 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        have hne_c : c ≠ ⟨p.val, by omega⟩ := hL c List.mem_cons_self
        rw [List.map_cons, List.prod_cons, bzActF_mul, bzActF_bzCol]
        simp only [hne_c, ↓reduceIte, zero_mul, zero_add]
        rw [ih (fun x hx ↦ hL x (List.mem_cons_of_mem c hx)), mul_zero]
    refine haux _ fun c hc hcp0 ↦ ?_
    subst hcp0
    obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
    have hlt : idx < p.val := by
      have := hidx; rw [List.length_take, List.length_finRange] at this; omega
    have hval := congrArg Fin.val hEq
    rw [List.getElem_take, List.getElem_finRange] at hval
    dsimp [p0] at hval; omega
  have hsuffF : bzActF q hq0 p
      ((((List.finRange m).drop (p.val + 2)).map fun c ↦ bzCol q (S c) c).prod) = 0 := by
    have haux : ∀ L : List (Fin m), (∀ c ∈ L, c ≠ p0) →
        bzActF q hq0 p ((L.map fun c ↦ bzCol q (S c) c).prod) = 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        have hne_c : c ≠ ⟨p.val, by omega⟩ := hL c List.mem_cons_self
        rw [List.map_cons, List.prod_cons, bzActF_mul, bzActF_bzCol]
        simp only [hne_c, ↓reduceIte, zero_mul, zero_add]
        rw [ih (fun x hx ↦ hL x (List.mem_cons_of_mem c hx)), mul_zero]
    refine haux _ fun c hc hcp0 ↦ ?_
    subst hcp0
    obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
    have hval := congrArg Fin.val hEq
    rw [List.getElem_drop, List.getElem_finRange] at hval
    dsimp [p0] at hval; omega
  have hprefKI : bzActKInv q hq0 p
      ((((List.finRange m).take p.val).map fun c ↦ bzCol q (S c) c).prod) =
      (((List.finRange m).take p.val).map fun c ↦ bzCol q (S c) c).prod := by
    have haux : ∀ L : List (Fin m), (∀ c ∈ L, c ≠ p0 ∧ c ≠ p1) →
        bzActKInv q hq0 p ((L.map fun c ↦ bzCol q (S c) c).prod) =
          (L.map fun c ↦ bzCol q (S c) c).prod := by
      intro L hL
      induction L with
      | nil => simp
      | cons c cs ih =>
        rw [List.map_cons, List.prod_cons, map_mul, bzActKInv_bzCol,
          ih (fun x hx ↦ hL x (List.mem_cons_of_mem c hx))]
        have h0 : c.val ≠ p.val := fun h ↦ (hL c List.mem_cons_self).left (Fin.ext h)
        have h1 : c.val ≠ p.val + 1 := fun h ↦ (hL c List.mem_cons_self).right (Fin.ext h)
        rw [bzKScale_other q p c h0 h1, inv_one, one_pow, one_smul]
    refine haux _ fun c hc ↦ ?_
    obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
    have hlt : idx < p.val := by
      have := hidx; rw [List.length_take, List.length_finRange] at this; omega
    have hval := congrArg Fin.val hEq
    rw [List.getElem_take, List.getElem_finRange] at hval; dsimp at hval
    exact ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [p0] at this; omega,
      fun h ↦ by have := congrArg Fin.val h; dsimp [p1] at this; omega⟩
  set P := (((List.finRange m).take p.val).map fun c ↦ bzCol q (S c) c).prod
  set Q := (((List.finRange m).drop (p.val + 2)).map fun c ↦ bzCol q (S c) c).prod
  have hTup : bzTuple q S = P * (bzCol q (S p0) p0 * bzCol q (S p1) p1) * Q := by
    rw [bzTuple_eq, hlist, List.map_append, List.map_append, List.prod_append, List.prod_append]
    simp [P, Q]
  have hne' : p1 ≠ ⟨p.val, by omega⟩ := hne.symm
  rw [hTup, bzActF_mul, hsuffF, mul_zero, add_zero, bzActF_mul, hprefF, zero_mul, zero_add,
    hprefKI, bzActF_mul, bzActF_bzCol, bzActF_bzCol]
  simp only [hne', ↓reduceIte, mul_zero, add_zero]
  dsimp only [p0]
  simp only [↓reduceIte, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [mul_assoc (bzCol q ((S p0).erase r) p0), bzGen_mul_bzCol]
  by_cases hr : r ∈ S p1
  · simp [hr]
  · simp only [hr, ↓reduceIte, mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [← invCount_singleton_left r (S p1)]
    congr 1
    set S' := Function.update (Function.update S p0 ((S p0).erase r)) p1 (insert r (S p1))
    have htake : (((List.finRange m).take p.val).map fun c ↦ bzCol q (S' c) c) =
        (((List.finRange m).take p.val).map fun c ↦ bzCol q (S c) c) := by
      refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
      have hlt : idx < p.val := by
        have := hidx; rw [List.length_take, List.length_finRange] at this; omega
      have hval := congrArg Fin.val hEq
      rw [List.getElem_take, List.getElem_finRange] at hval; dsimp at hval
      have h0 : c ≠ p0 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0] at this; omega
      have h1 : c ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p1] at this; omega
      simp [S', Function.update_of_ne h1, Function.update_of_ne h0]
    have hdrop : (((List.finRange m).drop (p.val + 2)).map fun c ↦ bzCol q (S' c) c) =
        (((List.finRange m).drop (p.val + 2)).map fun c ↦ bzCol q (S c) c) := by
      refine List.map_congr_left fun c hc ↦ ?_
      obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hc
      have hval := congrArg Fin.val hEq
      rw [List.getElem_drop, List.getElem_finRange] at hval; dsimp at hval
      have h0 : c ≠ p0 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0] at this; omega
      have h1 : c ≠ p1 := fun h ↦ by have := congrArg Fin.val h; dsimp [p1] at this; omega
      simp [S', Function.update_of_ne h1, Function.update_of_ne h0]
    have hTup' : bzTuple q S' =
        P * (bzCol q ((S p0).erase r) p0 * bzCol q (insert r (S p1)) p1) * Q := by
      rw [bzTuple_eq, hlist, List.map_append, List.map_append, List.prod_append, List.prod_append,
        htake, hdrop]
      simp [P, Q, S', Function.update_of_ne hne]
    rw [hTup']

/-- Exact conjugation: `bzActE` preserves `BZExtAlgDeg` and intertwines `bzExtAlgDegEquiv` with
`qExtNMLadderE`. -/
theorem bzExtAlgDegEquiv_bzActE (q : K) (hq0 : q ≠ 0) {n m K_deg : ℕ} (p : Fin (m - 1))
    (v : QExtNMDeg K n m K_deg) :
    bzActE q hq0 p ((bzExtAlgDegEquiv q hq0 n m K_deg).symm v).val =
      ((bzExtAlgDegEquiv q hq0 n m K_deg).symm (qExtNMLadderE q p v)).val := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single S c =>
    have hsmul : Finsupp.single S c = c • Finsupp.single S (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, map_smul]
    simp only [Submodule.coe_smul_of_tower, map_smul]
    congr 1
    rw [bzExtAlgDegEquiv_symm_single, bzActE_bzTuple q hq0 p S.val, qExtNMLadderE_single]
    simp only [map_smul, Submodule.coe_smul_of_tower, map_sum, Submodule.coe_sum]
    congr 1
    rw [← Finset.sum_attach (S.val ⟨p.val + 1, by omega⟩)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · simp
    · simp only [map_smul, Submodule.coe_smul_of_tower, bzExtAlgDegEquiv_symm_single]

/-- Exact conjugation: `bzActF` preserves `BZExtAlgDeg` and intertwines `bzExtAlgDegEquiv` with
`qExtNMLadderF`. -/
theorem bzExtAlgDegEquiv_bzActF (q : K) (hq0 : q ≠ 0) {n m K_deg : ℕ} (p : Fin (m - 1))
    (v : QExtNMDeg K n m K_deg) :
    bzActF q hq0 p ((bzExtAlgDegEquiv q hq0 n m K_deg).symm v).val =
      ((bzExtAlgDegEquiv q hq0 n m K_deg).symm (qExtNMLadderF q p v)).val := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single S c =>
    have hsmul : Finsupp.single S c = c • Finsupp.single S (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, map_smul]
    simp only [Submodule.coe_smul_of_tower, map_smul]
    congr 1
    rw [bzExtAlgDegEquiv_symm_single, bzActF_bzTuple q hq0 p S.val, qExtNMLadderF_single]
    simp only [map_smul, Submodule.coe_smul_of_tower, map_sum, Submodule.coe_sum]
    congr 1
    rw [← Finset.sum_attach (S.val ⟨p.val, by omega⟩)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · simp
    · simp only [map_smul, Submodule.coe_smul_of_tower, bzExtAlgDegEquiv_symm_single]

private theorem weight_update_E {n m : ℕ} (S : Fin m → Finset (Fin n)) (p : Fin (m - 1))
    {r : Fin n} (hr1 : r ∈ S ⟨p.val + 1, by omega⟩) (hr0 : r ∉ S ⟨p.val, by omega⟩) :
    (fun j : Fin m ↦
      ((Function.update (Function.update S ⟨p.val, by omega⟩ (insert r (S ⟨p.val, by omega⟩)))
        ⟨p.val + 1, by omega⟩ ((S ⟨p.val + 1, by omega⟩).erase r) j).card : ℤ)) =
    (fun j : Fin m ↦ ((S j).card : ℤ)) + simpleRoot p := by
  funext j
  simp only [Pi.add_apply, simpleRoot]
  by_cases hj1 : j = ⟨p.val + 1, by omega⟩
  · subst hj1
    have hpos : 1 ≤ (S ⟨p.val + 1, by omega⟩).card := Finset.card_pos.mpr ⟨r, hr1⟩
    have hne : p.val + 1 ≠ p.val := by omega
    simp only [Function.update_self, Finset.card_erase_of_mem hr1, hne, ↓reduceIte]
    omega
  · by_cases hj0 : j = ⟨p.val, by omega⟩
    · subst hj0
      simp only [Function.update_of_ne hj1, Function.update_self,
        Finset.card_insert_of_notMem hr0, ↓reduceIte]
      omega
    · have hv0 : j.val ≠ p.val := fun h ↦ hj0 (Fin.ext h)
      have hv1 : j.val ≠ p.val + 1 := fun h ↦ hj1 (Fin.ext h)
      simp [Function.update_of_ne hj1, Function.update_of_ne hj0, hv0, hv1]

private theorem weight_update_F {n m : ℕ} (S : Fin m → Finset (Fin n)) (p : Fin (m - 1))
    {r : Fin n} (hr0 : r ∈ S ⟨p.val, by omega⟩) (hr1 : r ∉ S ⟨p.val + 1, by omega⟩) :
    (fun j : Fin m ↦
      ((Function.update (Function.update S ⟨p.val, by omega⟩ ((S ⟨p.val, by omega⟩).erase r))
        ⟨p.val + 1, by omega⟩ (insert r (S ⟨p.val + 1, by omega⟩)) j).card : ℤ)) =
    (fun j : Fin m ↦ ((S j).card : ℤ)) - simpleRoot p := by
  funext j
  simp only [Pi.sub_apply, simpleRoot]
  by_cases hj1 : j = ⟨p.val + 1, by omega⟩
  · subst hj1
    have hne : p.val + 1 ≠ p.val := by omega
    simp only [Function.update_self, Finset.card_insert_of_notMem hr1, hne, ↓reduceIte]
    omega
  · by_cases hj0 : j = ⟨p.val, by omega⟩
    · subst hj0
      have hpos : 1 ≤ (S ⟨p.val, by omega⟩).card := Finset.card_pos.mpr ⟨r, hr0⟩
      simp only [Function.update_of_ne hj1, Function.update_self,
        Finset.card_erase_of_mem hr0, ↓reduceIte]
      omega
    · have hv0 : j.val ≠ p.val := fun h ↦ hj0 (Fin.ext h)
      have hv1 : j.val ≠ p.val + 1 := fun h ↦ hj1 (Fin.ext h)
      simp [Function.update_of_ne hj1, Function.update_of_ne hj0, hv0, hv1]

private theorem qExtNM_weight_mem {n m K_deg : ℕ}
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    (fun j : Fin m ↦ ((S.val j).card : ℤ)) ∈ nBoundedSumFinset m n K_deg := by
  rw [mem_nBoundedSumFinset]
  refine ⟨fun j ↦ ⟨Nat.cast_nonneg _, ?_⟩, ?_⟩
  · exact Int.ofNat_le.mpr ((Finset.card_le_univ (S.val j)).trans_eq (Fintype.card_fin n))
  · rw [weightSum, ← Nat.cast_sum, S.property]

private theorem qExtNMWeightProj_mul {n m K_deg : ℕ}
    (ν ν' : nBoundedSumFinset m n K_deg) :
    (qExtNMWeightProj (K := K) (n := n) (m := m) (K_deg := K_deg) ν.val) *
      qExtNMWeightProj ν'.val =
      if ν = ν' then qExtNMWeightProj ν.val else 0 := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Finsupp.lsingle_apply,
    qExtNMWeightProj_single]
  by_cases h1 : (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν'.val
  · simp only [h1, ↓reduceIte, qExtNMWeightProj_single]
    by_cases h2 : ν = ν'
    · subst h2; simp [qExtNMWeightProj_single, h1]
    · simp [h2, Ne.symm h2]
  · simp only [h1, ↓reduceIte, map_zero]
    split_ifs with h2
    · subst h2; simp [qExtNMWeightProj_single, h1]
    · rfl

private theorem qExtNMWeightProj_sum (n m K_deg : ℕ) :
    (∑ ν : nBoundedSumFinset m n K_deg,
      qExtNMWeightProj (K := K) (n := n) (m := m) (K_deg := K_deg) ν.val) = 1 := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, Module.End.one_eq_id,
    LinearMap.id_apply, Finsupp.lsingle_apply]
  rw [Finset.sum_eq_single ⟨fun j : Fin m ↦ ((S.val j).card : ℤ), qExtNM_weight_mem S⟩]
  · simp [qExtNMWeightProj_single]
  · intro ν _ hne
    have hne' : (fun j : Fin m ↦ ((S.val j).card : ℤ)) ≠ ν.val := fun h ↦
      hne (Subtype.ext h.symm)
    simp [qExtNMWeightProj_single, hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem qExtNMLadderE_mul_weightProj (q : K) {n m K_deg : ℕ}
    (p : Fin (m - 1)) (ν : nBoundedSumFinset m n K_deg) :
    qExtNMLadderE (K := K) (n := n) (m := m) (K_deg := K_deg) q p * qExtNMWeightProj ν.val =
      if h : ν.val + simpleRoot p ∈ nBoundedSumFinset m n K_deg then
        qExtNMWeightProj (⟨ν.val + simpleRoot p, h⟩ : nBoundedSumFinset m n K_deg).val *
          qExtNMLadderE q p
      else 0 := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Finsupp.lsingle_apply,
    qExtNMWeightProj_single]
  by_cases hS : (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν.val
  · simp only [hS, ↓reduceIte, qExtNMLadderE_single]
    split_ifs with hmem
    · simp only [LinearMap.comp_apply, map_smul, map_sum, qExtNMLadderE_single]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hr
      · simp
      · simp only [map_smul, qExtNMWeightProj_single, weight_update_E S.val p r.property hr, hS,
          ↓reduceIte]
    · simp only [LinearMap.zero_apply]
      rw [smul_eq_zero]; right
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr
      · rfl
      · exfalso; apply hmem
        rw [← hS, ← weight_update_E S.val p r.property hr, mem_nBoundedSumFinset]
        refine ⟨fun j ↦ ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩, ?_⟩
        rw [weight_update_E S.val p r.property hr, hS, weightSum_add,
          weightSum_simpleRoot, add_zero, (mem_nBoundedSumFinset.mp ν.property).right]
  · simp only [hS, ↓reduceIte, map_zero]
    split_ifs with hmem
    · simp only [LinearMap.comp_apply, qExtNMLadderE_single, map_smul, map_sum]
      symm; rw [smul_eq_zero]; right
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr
      · simp
      · simp only [map_smul, qExtNMWeightProj_single, weight_update_E S.val p r.property hr]
        have hne_w : (fun j : Fin m ↦ ((S.val j).card : ℤ)) + simpleRoot p ≠
            ν.val + simpleRoot p := fun h ↦ hS (add_right_cancel h)
        simp [hne_w]
    · rfl

private theorem qExtNMWeightProj_mul_ladderE (q : K) {n m K_deg : ℕ}
    (p : Fin (m - 1)) (ν : nBoundedSumFinset m n K_deg) :
    qExtNMWeightProj (K := K) (n := n) (m := m) (K_deg := K_deg) ν.val * qExtNMLadderE q p =
      if h : ν.val - simpleRoot p ∈ nBoundedSumFinset m n K_deg then
        qExtNMLadderE q p *
          qExtNMWeightProj (⟨ν.val - simpleRoot p, h⟩ : nBoundedSumFinset m n K_deg).val
      else 0 := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hS : (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν.val - simpleRoot p
  · have hmem : ν.val - simpleRoot p ∈ nBoundedSumFinset m n K_deg := by
      rw [← hS]; exact qExtNM_weight_mem S
    simp only [hmem, ↓reduceDIte, LinearMap.comp_apply, qExtNMWeightProj_single, hS,
      ↓reduceIte, qExtNMLadderE_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · simp
    · simp only [map_smul, qExtNMWeightProj_single, weight_update_E S.val p r.property hr, hS,
        sub_add_cancel, ↓reduceIte]
  · split_ifs with hmem
    · simp only [LinearMap.comp_apply, qExtNMWeightProj_single, hS, ↓reduceIte, map_zero,
        qExtNMLadderE_single, map_smul, map_sum]
      rw [smul_eq_zero]; right
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr
      · simp
      · simp only [map_smul, qExtNMWeightProj_single, weight_update_E S.val p r.property hr]
        have hne_w : (fun j : Fin m ↦ ((S.val j).card : ℤ)) + simpleRoot p ≠ ν.val := fun h ↦
          hS (eq_sub_of_add_eq h)
        simp [hne_w]
    · simp only [LinearMap.zero_apply, qExtNMLadderE_single, map_smul, map_sum]
      rw [smul_eq_zero]; right
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr
      · simp
      · simp only [map_smul, qExtNMWeightProj_single, weight_update_E S.val p r.property hr]
        have hne_w : (fun j : Fin m ↦ ((S.val j).card : ℤ)) + simpleRoot p ≠ ν.val := fun h ↦
          hS (eq_sub_of_add_eq h)
        simp [hne_w]

private theorem qExtNMLadderF_mul_weightProj (q : K) {n m K_deg : ℕ}
    (p : Fin (m - 1)) (ν : nBoundedSumFinset m n K_deg) :
    qExtNMLadderF (K := K) (n := n) (m := m) (K_deg := K_deg) q p * qExtNMWeightProj ν.val =
      if h : ν.val - simpleRoot p ∈ nBoundedSumFinset m n K_deg then
        qExtNMWeightProj (⟨ν.val - simpleRoot p, h⟩ : nBoundedSumFinset m n K_deg).val *
          qExtNMLadderF q p
      else 0 := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Finsupp.lsingle_apply,
    qExtNMWeightProj_single]
  by_cases hS : (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν.val
  · simp only [hS, ↓reduceIte, qExtNMLadderF_single]
    split_ifs with hmem
    · simp only [LinearMap.comp_apply, map_smul, map_sum, qExtNMLadderF_single]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs with hr
      · simp
      · simp only [map_smul, qExtNMWeightProj_single, weight_update_F S.val p r.property hr, hS,
          ↓reduceIte]
    · simp only [LinearMap.zero_apply]
      rw [smul_eq_zero]; right
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr
      · rfl
      · exfalso; apply hmem
        rw [← hS, ← weight_update_F S.val p r.property hr, mem_nBoundedSumFinset]
        refine ⟨fun j ↦ ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))⟩, ?_⟩
        rw [weight_update_F S.val p r.property hr, hS, weightSum_sub,
          weightSum_simpleRoot, sub_zero, (mem_nBoundedSumFinset.mp ν.property).right]
  · simp only [hS, ↓reduceIte, map_zero]
    split_ifs with hmem
    · simp only [LinearMap.comp_apply, qExtNMLadderF_single, map_smul, map_sum]
      symm; rw [smul_eq_zero]; right
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr
      · simp
      · simp only [map_smul, qExtNMWeightProj_single, weight_update_F S.val p r.property hr]
        have hne_w : (fun j : Fin m ↦ ((S.val j).card : ℤ)) - simpleRoot p ≠
            ν.val - simpleRoot p := fun h ↦ hS (sub_left_inj.mp h)
        simp [hne_w]
    · rfl

private theorem qExtNMWeightProj_mul_ladderF (q : K) {n m K_deg : ℕ}
    (p : Fin (m - 1)) (ν : nBoundedSumFinset m n K_deg) :
    qExtNMWeightProj (K := K) (n := n) (m := m) (K_deg := K_deg) ν.val * qExtNMLadderF q p =
      if h : ν.val + simpleRoot p ∈ nBoundedSumFinset m n K_deg then
        qExtNMLadderF q p *
          qExtNMWeightProj (⟨ν.val + simpleRoot p, h⟩ : nBoundedSumFinset m n K_deg).val
      else 0 := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hS : (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν.val + simpleRoot p
  · have hmem : ν.val + simpleRoot p ∈ nBoundedSumFinset m n K_deg := by
      rw [← hS]; exact qExtNM_weight_mem S
    simp only [hmem, ↓reduceDIte, LinearMap.comp_apply, qExtNMWeightProj_single, hS,
      ↓reduceIte, qExtNMLadderF_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · simp
    · simp only [map_smul, qExtNMWeightProj_single, weight_update_F S.val p r.property hr, hS,
        add_sub_cancel_right, ↓reduceIte]
  · split_ifs with hmem
    · simp only [LinearMap.comp_apply, qExtNMWeightProj_single, hS, ↓reduceIte, map_zero,
        qExtNMLadderF_single, map_smul, map_sum]
      rw [smul_eq_zero]; right
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr
      · simp
      · simp only [map_smul, qExtNMWeightProj_single, weight_update_F S.val p r.property hr]
        have hne_w : (fun j : Fin m ↦ ((S.val j).card : ℤ)) - simpleRoot p ≠ ν.val := fun h ↦
          hS (eq_add_of_sub_eq h)
        simp [hne_w]
    · simp only [LinearMap.zero_apply, qExtNMLadderF_single, map_smul, map_sum]
      rw [smul_eq_zero]; right
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with hr
      · simp
      · simp only [map_smul, qExtNMWeightProj_single, weight_update_F S.val p r.property hr]
        have hne_w : (fun j : Fin m ↦ ((S.val j).card : ℤ)) - simpleRoot p ≠ ν.val := fun h ↦
          hS (eq_add_of_sub_eq h)
        simp [hne_w]

private theorem qExtNMLadderE_comm_ladderF_same {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {n m K_deg : ℕ} (p : Fin (m - 1)) :
    qExtNMLadderE (K := K) (n := n) (m := m) (K_deg := K_deg) (u : K) p *
        qExtNMLadderF (u : K) p -
      qExtNMLadderF (u : K) p * qExtNMLadderE (u : K) p =
      ∑ ν : nBoundedSumFinset m n K_deg,
        ringQInt u (weightPairing ν.val p) • qExtNMWeightProj ν.val := by
  let e := bzExtAlgDegEquiv (K := K) (u : K) u.ne_zero n m K_deg
  have hinj : Function.Injective fun v : QExtNMDeg K n m K_deg ↦ (e.symm v).val := fun _ _ h ↦
    e.symm.injective (Subtype.ext h)
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  apply hinj
  simp only [LinearMap.sub_apply, Module.End.mul_eq_comp, LinearMap.comp_apply,
    Finsupp.lsingle_apply, map_sub, Submodule.coe_sub]
  rw [← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzActF,
    ← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzActE]
  have hcomm := LinearMap.congr_fun (bzActE_comm_bzActF (u : K) hq p p)
    (e.symm (Finsupp.single S (1 : K))).val
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, ↓reduceIte, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply] at hcomm
  rw [hcomm]
  have hsymm_S : (e.symm (Finsupp.single S (1 : K))).val = bzTuple (u : K) S.val :=
    bzExtAlgDegEquiv_symm_single (u : K) u.ne_zero n m K_deg S
  rw [hsymm_S, bzActK_bzTuple, bzActKInv_bzTuple, ← sub_smul, smul_smul, LinearMap.sum_apply,
    map_sum, Submodule.coe_sum]
  rw [Finset.sum_eq_single ⟨fun j : Fin m ↦ ((S.val j).card : ℤ), qExtNM_weight_mem S⟩]
  · simp only [LinearMap.smul_apply, qExtNMWeightProj_single, ↓reduceIte, map_smul,
      Submodule.coe_smul_of_tower, hsymm_S]
    congr 1
    rw [ringQInt_eq_inv_mul_zpow_sub hq, weightPairing]
    simp only [Units.val_zpow_eq_zpow_val]
  · intro ν _ hne
    have hne' : (fun j : Fin m ↦ ((S.val j).card : ℤ)) ≠ ν.val := fun h ↦ hne (Subtype.ext h.symm)
    simp [qExtNMWeightProj_single, hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem qExtNMLadderE_comm_ladderF_ne {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {n m K_deg : ℕ} {p r : Fin (m - 1)} (hpr : p ≠ r) :
    qExtNMLadderE (K := K) (n := n) (m := m) (K_deg := K_deg) (u : K) p *
        qExtNMLadderF (u : K) r =
      qExtNMLadderF (u : K) r * qExtNMLadderE (u : K) p := by
  let e := bzExtAlgDegEquiv (K := K) (u : K) u.ne_zero n m K_deg
  refine LinearMap.ext fun v ↦ e.symm.injective (Subtype.ext ?_)
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
  rw [← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzActF,
    ← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzActE]
  have hcomm := LinearMap.congr_fun (bzActE_comm_bzActF (u : K) hq p r) (e.symm v).val
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hpr, ↓reduceIte,
    LinearMap.zero_apply] at hcomm
  exact sub_eq_zero.mp hcomm

private theorem qExtNMLadderE_serre {u : Kˣ} {n m K_deg : ℕ} {p r : Fin (m - 1)}
    (hadj : p.val + 1 = r.val ∨ r.val + 1 = p.val) :
    qExtNMLadderE (K := K) (n := n) (m := m) (K_deg := K_deg) (u : K) p *
        qExtNMLadderE (u : K) p * qExtNMLadderE (u : K) r +
      qExtNMLadderE (u : K) r * qExtNMLadderE (u : K) p * qExtNMLadderE (u : K) p =
      ((u : K) + (u⁻¹ : Kˣ)) •
        (qExtNMLadderE (u : K) p * qExtNMLadderE (u : K) r * qExtNMLadderE (u : K) p) := by
  let e := bzExtAlgDegEquiv (K := K) (u : K) u.ne_zero n m K_deg
  refine LinearMap.ext fun v ↦ e.symm.injective (Subtype.ext ?_)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_eq_comp,
    LinearMap.comp_apply, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower]
  rw [← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzActE,
    ← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzActE,
    ← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzActE]
  have hser := LinearMap.congr_fun (bzActE_serre (u : K) u.ne_zero hadj) (e.symm v).val
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Units.val_inv_eq_inv_val] using hser

private theorem qExtNMLadderF_serre {u : Kˣ} {n m K_deg : ℕ} {p r : Fin (m - 1)}
    (hadj : p.val + 1 = r.val ∨ r.val + 1 = p.val) :
    qExtNMLadderF (K := K) (n := n) (m := m) (K_deg := K_deg) (u : K) p *
        qExtNMLadderF (u : K) p * qExtNMLadderF (u : K) r +
      qExtNMLadderF (u : K) r * qExtNMLadderF (u : K) p * qExtNMLadderF (u : K) p =
      ((u : K) + (u⁻¹ : Kˣ)) •
        (qExtNMLadderF (u : K) p * qExtNMLadderF (u : K) r * qExtNMLadderF (u : K) p) := by
  let e := bzExtAlgDegEquiv (K := K) (u : K) u.ne_zero n m K_deg
  refine LinearMap.ext fun v ↦ e.symm.injective (Subtype.ext ?_)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_eq_comp,
    LinearMap.comp_apply, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower]
  rw [← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzActF,
    ← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzActF,
    ← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzActF]
  have hser := LinearMap.congr_fun (bzActF_serre (u : K) u.ne_zero hadj) (e.symm v).val
  simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    Units.val_inv_eq_inv_val] using hser

private theorem qExtNMLadderE_comm_far {u : Kˣ} {n m K_deg : ℕ} {p r : Fin (m - 1)}
    (hfar : p.val + 1 < r.val ∨ r.val + 1 < p.val) :
    qExtNMLadderE (K := K) (n := n) (m := m) (K_deg := K_deg) (u : K) p *
        qExtNMLadderE (u : K) r =
      qExtNMLadderE (u : K) r * qExtNMLadderE (u : K) p := by
  let e := bzExtAlgDegEquiv (K := K) (u : K) u.ne_zero n m K_deg
  refine LinearMap.ext fun v ↦ e.symm.injective (Subtype.ext ?_)
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
  rw [← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzActE,
    ← bzExtAlgDegEquiv_bzActE, ← bzExtAlgDegEquiv_bzActE]
  exact LinearMap.congr_fun (bzActE_comm_of_far (u : K) u.ne_zero hfar) (e.symm v).val

private theorem qExtNMLadderF_comm_far {u : Kˣ} {n m K_deg : ℕ} {p r : Fin (m - 1)}
    (hfar : p.val + 1 < r.val ∨ r.val + 1 < p.val) :
    qExtNMLadderF (K := K) (n := n) (m := m) (K_deg := K_deg) (u : K) p *
        qExtNMLadderF (u : K) r =
      qExtNMLadderF (u : K) r * qExtNMLadderF (u : K) p := by
  let e := bzExtAlgDegEquiv (K := K) (u : K) u.ne_zero n m K_deg
  refine LinearMap.ext fun v ↦ e.symm.injective (Subtype.ext ?_)
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
  rw [← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzActF,
    ← bzExtAlgDegEquiv_bzActF, ← bzExtAlgDegEquiv_bzActF]
  exact LinearMap.congr_fun (bzActF_comm_of_far (u : K) u.ne_zero hfar) (e.symm v).val

/-- `qExtNMDegDotAlgRep`: the `DotAlgRing K u (nBoundedSumFinset m n K_deg)`-representation on
`QExtNMDeg K n m K_deg` sending `idemp ν ↦ qExtNMWeightProj ν`, `genE p ↦ qExtNMLadderE u p`,
`genF p ↦ qExtNMLadderF u p`. -/
def qExtNMDegDotAlgRep {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (n m K_deg : ℕ) :
    DotAlgRing K u (nBoundedSumFinset m n K_deg) →ₐ[K]
      Module.End K (QExtNMDeg K n m K_deg) :=
  DotAlgRing.lift
    (fun ν ↦ qExtNMWeightProj ν.val)
    (fun p ↦ qExtNMLadderE (u : K) p)
    (fun p ↦ qExtNMLadderF (u : K) p)
    (fun ν ν' ↦ qExtNMWeightProj_mul ν ν')
    (qExtNMWeightProj_sum n m K_deg)
    (fun p ν ↦ qExtNMLadderE_mul_weightProj (u : K) p ν)
    (fun p ν ↦ qExtNMWeightProj_mul_ladderE (u : K) p ν)
    (fun p ν ↦ qExtNMLadderF_mul_weightProj (u : K) p ν)
    (fun p ν ↦ qExtNMWeightProj_mul_ladderF (u : K) p ν)
    (fun p ↦ qExtNMLadderE_comm_ladderF_same hq p)
    (qExtNMLadderE_comm_ladderF_ne hq)
    qExtNMLadderE_serre
    qExtNMLadderF_serre
    qExtNMLadderE_comm_far
    qExtNMLadderF_comm_far

@[simp] theorem qExtNMDegDotAlgRep_idemp {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (ν : nBoundedSumFinset m n K_deg) :
    qExtNMDegDotAlgRep hq n m K_deg (DotAlgRing.idemp u ν) = qExtNMWeightProj ν.val := by
  simp [qExtNMDegDotAlgRep]

@[simp] theorem qExtNMDegDotAlgRep_genE {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (p : Fin (m - 1)) :
    qExtNMDegDotAlgRep hq n m K_deg (DotAlgRing.genE u p) = qExtNMLadderE (u : K) p := by
  simp [qExtNMDegDotAlgRep]

@[simp] theorem qExtNMDegDotAlgRep_genF {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (p : Fin (m - 1)) :
    qExtNMDegDotAlgRep hq n m K_deg (DotAlgRing.genF u p) = qExtNMLadderF (u : K) p := by
  simp [qExtNMDegDotAlgRep]

end Lemma43

end Papers.arxiv_1210_6437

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
# Lemma 4.2.3: the action of $U_q(\mathfrak{gl}_m)$ on the monomial basis

Computes the action of $E_p$, $F_p$, $K_p$ on the ordered monomials `bzTuple q S` of
`BZExtAlg K q n m` (Lemma 4.2.3 of Cautis–Kamnitzer–Morrison, `arXiv:1210.6437v4`):
`bzActK_bzTuple`, `bzActE_bzTuple`, `bzActF_bzTuple`. The formula for $F_p$ follows from the one
for $E_p$ by the anti-involution `bzRev`, which sends the monomial of a tuple to the monomial of
the tuple with rows and columns reversed.

Under `bzExtAlgDegEquiv` these operators are `qExtNMLadderE` and `qExtNMLadderF`
(`bzExtAlgDegEquiv_bzActE`, `bzExtAlgDegEquiv_bzActF`), which gives the representation
`qExtNMDegDotAlgRep` of `DotAlgRing K u (nBoundedSumFinset m n d)` on `QExtNMDeg K n m d`.
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

/-! ### Lemma 4.2.3 and the representation of `DotAlgRing` -/

section Lemma43

variable {K : Type u} [Field K]

/-- Reversing a subset of `Fin n` twice gives back the subset. -/
private theorem image_rev_image_rev {n : ℕ} (S : Finset (Fin n)) :
    (S.image Fin.rev).image Fin.rev = S := by
  rw [Finset.image_image, Fin.rev_involutive.comp_self, Finset.image_id]

private theorem rev_mem_image_rev {n : ℕ} {S : Finset (Fin n)} {r : Fin n} :
    r.rev ∈ S.image Fin.rev ↔ r ∈ S :=
  Fin.rev_injective.mem_finset_image

/-- Reversal exchanges the elements of a subset above `r` with those below `r.rev`. -/
private theorem card_filter_lt_rev {n : ℕ} (S : Finset (Fin n)) (r : Fin n) :
    ((S.image Fin.rev).filter (· < r.rev)).card = (S.filter (r < ·)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ Fin.rev_injective]
  simp only [Fin.rev_lt_rev]

/-- Reversal exchanges the elements of a subset below `r` with those above `r.rev`. -/
private theorem card_filter_rev_lt {n : ℕ} (S : Finset (Fin n)) (r : Fin n) :
    ((S.image Fin.rev).filter (r.rev < ·)).card = (S.filter (· < r)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ Fin.rev_injective]
  simp only [Fin.rev_lt_rev]

/-- The tuple of subsets with columns and subsets reversed: the anti-involution `bzRev` sends
the monomial of `S` to the monomial of `revTuple S`. -/
private def revTuple {n m : ℕ} (S : Fin m → Finset (Fin n)) : Fin m → Finset (Fin n) :=
  fun j ↦ (S j.rev).image Fin.rev

private theorem bzRev_bzTuple_eq (q : K) {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    bzRev q (bzTuple q S) = bzTuple q (revTuple S) :=
  bzRev_bzTuple q S

private theorem revTuple_revTuple {n m : ℕ} (S : Fin m → Finset (Fin n)) :
    revTuple (revTuple S) = S := by
  funext j
  simp only [revTuple, image_rev_image_rev, Fin.rev_rev]

private theorem revTuple_update {n m : ℕ} (S : Fin m → Finset (Fin n)) (j : Fin m)
    (A : Finset (Fin n)) :
    revTuple (Function.update S j A) = Function.update (revTuple S) j.rev (A.image Fin.rev) := by
  funext c
  by_cases h : c = j.rev
  · subst h
    simp [revTuple]
  · have h' : c.rev ≠ j := fun h' ↦ h (Fin.rev_eq_iff.mp h')
    simp [revTuple, h, h']

/-- Right multiplication of `bzCol q S j` by `bzGen q r j`: equals `0` if `r ∈ S`, else
`(-q)^(invCount S {r}) • bzCol q (insert r S) j`. -/
theorem bzCol_mul_bzGen (q : K) {n m : ℕ} (S : Finset (Fin n)) (r : Fin n) (j : Fin m) :
    bzCol (K := K) q S j * bzGen q r j =
      if r ∈ S then 0
      else (-q) ^ (invCount S {r}) • bzCol q (insert r S) j := by
  rw [← bzRev_bzRev q (bzCol q S j * bzGen q r j), bzRev_mul, bzRev_bzGen, bzRev_bzCol,
    bzGen_mul_bzCol]
  simp only [rev_mem_image_rev, card_filter_rev_lt, invCount_singleton_right]
  split_ifs
  · exact map_zero _
  · rw [map_smul, bzRev_bzCol, Finset.image_insert, image_rev_image_rev, Fin.rev_rev,
      Fin.rev_rev]

/-- The rescaling $z_{i,j} \mapsto a_i b_j z_{i,j}$ multiplies the column monomial
`bzCol q S c` by $b_c^{|S|} \prod_{i \in S} a_i$. -/
theorem bzScale_bzCol (q : K) {n m : ℕ} (a : Fin n → K) (b : Fin m → K) (S : Finset (Fin n))
    (c : Fin m) :
    bzScale q a b (bzCol q S c) = ((∏ i ∈ S, a i) * b c ^ S.card) • bzCol q S c := by
  have h : (bzScale q a b ∘ fun i ↦ bzGen q i c) = fun i ↦ (a i * b c) • bzGen q i c :=
    funext fun i ↦ bzScale_bzGen q a b i c
  rw [bzCol_eq, map_list_prod, List.map_map, h, list_prod_map_smul, List.prod_map_mul,
    List.map_const', List.prod_replicate, Finset.length_sort, Finset.prod_eq_multiset_prod,
    ← Finset.sort_eq S (· ≥ ·), Multiset.map_coe, Multiset.prod_coe]

/-- The rescaling $z_{i,j} \mapsto a_i b_j z_{i,j}$ acts diagonally on the monomial basis. -/
theorem bzScale_bzTuple (q : K) {n m : ℕ} (a : Fin n → K) (b : Fin m → K)
    (S : Fin m → Finset (Fin n)) :
    bzScale q a b (bzTuple q S) =
      (∏ c, ((∏ i ∈ S c, a i) * b c ^ (S c).card)) • bzTuple q S := by
  have h : (bzScale q a b ∘ fun c ↦ bzCol q (S c) c) =
      fun c ↦ ((∏ i ∈ S c, a i) * b c ^ (S c).card) • bzCol q (S c) c :=
    funext fun c ↦ bzScale_bzCol q a b (S c) c
  rw [bzTuple_eq, map_list_prod, List.map_map, h, list_prod_map_smul, ← Fin.prod_univ_def]

/-- Action of $K_p$ on a single column monomial `bzCol q S c`. -/
theorem bzActK_bzCol (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzActK q hq p (bzCol q S c) = (bzKScale q p c) ^ S.card • bzCol q S c := by
  simp [bzActK_apply, bzScale_bzCol]

/-- Action of $K_p^{-1}$ on a single column monomial `bzCol q S c`. -/
theorem bzActKInv_bzCol (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzActKInv q hq p (bzCol q S c) = ((bzKScale q p c)⁻¹) ^ S.card • bzCol q S c := by
  simp [bzActKInv_apply, bzScale_bzCol]

/-- The product of the scalars of $K_p$ over a tuple of columns is $q^{|S_p| - |S_{p+1}|}$. -/
private theorem prod_bzKScale_pow (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) :
    ∏ c, bzKScale q p c ^ (S c).card =
      q ^ (((S ⟨p.val, by omega⟩).card : ℤ) - ((S ⟨p.val + 1, by omega⟩).card : ℤ)) := by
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
  rw [hk0, hk1, inv_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq,
    sub_eq_add_neg]

/-- Action of $K_p$ on a tuple monomial `bzTuple q S`: eigenvalue $q^{|S_p| - |S_{p+1}|}$. -/
theorem bzActK_bzTuple (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) :
    bzActK q hq p (bzTuple q S) =
      (q ^ (((S ⟨p.val, by omega⟩).card : ℤ) - ((S ⟨p.val + 1, by omega⟩).card : ℤ))) •
        bzTuple q S := by
  simp only [bzActK_apply, bzScale_bzTuple, Pi.one_apply, Finset.prod_const_one, one_mul,
    prod_bzKScale_pow q hq]

/-- Action of $K_p^{-1}$ on a tuple monomial `bzTuple q S`. -/
theorem bzActKInv_bzTuple (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) :
    bzActKInv q hq p (bzTuple q S) =
      (q ^ (-(((S ⟨p.val, by omega⟩).card : ℤ) - ((S ⟨p.val + 1, by omega⟩).card : ℤ)))) •
        bzTuple q S := by
  simp only [bzActKInv_apply, bzScale_bzTuple, Pi.one_apply, Finset.prod_const_one, one_mul,
    Pi.inv_apply, inv_pow, Finset.prod_inv_distrib, prod_bzKScale_pow q hq, zpow_neg]

/-- Action of $E_p$ on a single column monomial `bzCol q S c`. -/
theorem bzActE_bzCol (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzActE q hq p (bzCol q S c) =
      if c = ⟨p.val + 1, by omega⟩ then
        ((-1 : K) ^ (S.card + 1)) •
          ∑ r ∈ S, ((-q) ^ (-((S.filter (· < r)).card : ℤ))) •
            (bzGen q r ⟨p.val, by omega⟩ * bzCol q (S.erase r) ⟨p.val + 1, by omega⟩)
      else 0 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have hanot : a ∉ S := fun h ↦ lt_irrefl a (hmax a h)
    rw [bzCol_insert_max q hmax c, bzActE_mul, bzActE_bzGen, bzActK_bzCol, ih]
    split_ifs with hc
    · subst hc
      have hp01 : (⟨p.val, by omega⟩ : Fin m) < ⟨p.val + 1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
      have hterm : ∀ r ∈ S, bzGen (K := K) (m := m) q a ⟨p.val + 1, by omega⟩ *
          (bzGen q r ⟨p.val, by omega⟩ * bzCol q (S.erase r) ⟨p.val + 1, by omega⟩) =
          -(bzGen q r ⟨p.val, by omega⟩ *
            bzCol q ((insert a S).erase r) ⟨p.val + 1, by omega⟩) := fun r hr ↦ by
        rw [Finset.erase_insert_of_ne (hmax r hr).ne',
          bzCol_insert_max q (fun x hx ↦ hmax x (Finset.mem_of_mem_erase hx)), ← mul_assoc,
          ← mul_assoc, bzGen_lt_lt q (hmax r hr) hp01, neg_mul, neg_neg]
      have hfilt : ∀ r ∈ S, (insert a S).filter (· < r) = S.filter (· < r) := fun r hr ↦ by
        simp [Finset.filter_insert, (hmax r hr).not_gt]
      have hfa : (insert a S).filter (· < a) = S := by
        simp [Finset.filter_insert, Finset.filter_true_of_mem hmax]
      have hscal : q⁻¹ ^ S.card = (-1 : K) ^ (S.card + 1 + 1) * (-q) ^ (-(S.card : ℤ)) := by
        rw [zpow_neg, zpow_natCast, neg_pow q, mul_inv, ← inv_pow, ← inv_pow, inv_neg_one,
          ← mul_assoc, ← pow_add,
          Even.neg_one_pow (n := S.card + 1 + 1 + S.card) ⟨S.card + 1, by omega⟩, one_mul]
      rw [bzKScale_right, mul_smul_comm, mul_smul_comm, Finset.mul_sum, Finset.sum_insert hanot,
        Finset.card_insert_of_notMem hanot, hfa, Finset.erase_insert hanot, smul_add, smul_smul,
        ← hscal, Finset.smul_sum, Finset.smul_sum]
      refine congrArg _ (Finset.sum_congr rfl fun r hr ↦ ?_)
      rw [mul_smul_comm, hterm r hr, hfilt r hr, smul_smul, smul_smul, smul_neg, ← neg_smul,
        pow_succ (-1 : K) (S.card + 1)]
      congr 1
      ring
    · simp

/-- Action of $F_p$ on a single column monomial `bzCol q S c`. -/
theorem bzActF_bzCol (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Finset (Fin n)) (c : Fin m) :
    bzActF q hq p (bzCol q S c) =
      if c = ⟨p.val, by omega⟩ then
        ((-1 : K) ^ (S.card + 1)) •
          ∑ r ∈ S, ((-q) ^ (-((S.filter (r < ·)).card : ℤ))) •
            (bzCol q (S.erase r) ⟨p.val, by omega⟩ * bzGen q r ⟨p.val + 1, by omega⟩)
      else 0 := by
  have hc : c.rev = ⟨p.rev.val + 1, by omega⟩ ↔ c = ⟨p.val, by omega⟩ := by
    rw [Fin.rev_eq_iff, rev_rev_succ]
  rw [bzActF_apply, bzRev_bzCol, bzActE_bzCol]
  simp only [hc]
  split_ifs
  · simp only [map_smul, map_sum, Finset.card_image_of_injective _ Fin.rev_injective,
      Finset.sum_image (fun _ _ _ _ h ↦ Fin.rev_injective h), bzRev_mul, bzRev_bzGen,
      bzRev_bzCol, ← Finset.image_erase Fin.rev_injective, image_rev_image_rev,
      card_filter_lt_rev, Fin.rev_rev, rev_rev_succ, rev_rev_castSucc]
  · exact map_zero _

/-- $E_p$ kills the part of a monomial before column $p + 1$. -/
private theorem bzActE_bzPrefix (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) {k : ℕ} (hk : k ≤ p.val + 1) :
    bzActE q hq p (bzPrefix q S k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : (⟨k, by omega⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h
      simp only at this
      omega
    rw [bzPrefix_succ q S (by omega), bzActE_mul, ih (by omega), bzActE_bzCol]
    simp only [hc, ↓reduceIte, zero_mul, mul_zero, add_zero]

/-- $E_p$ kills, and $K_p$ fixes, the part of a monomial from column $p + 2$ on. -/
private theorem bzActE_bzSuffix (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) {k : ℕ} (hk : p.val + 2 ≤ k) :
    bzActE q hq p (bzSuffix q S k) = 0 ∧ bzActK q hq p (bzSuffix q S k) = bzSuffix q S k := by
  induction hd : m - k generalizing k with
  | zero =>
    rw [bzSuffix_of_le q S (by omega)]
    simp
  | succ d ih =>
    have hkm : k < m := by omega
    obtain ⟨hE, hK⟩ := ih (k := k + 1) (by omega) (by omega)
    have hc : (⟨k, hkm⟩ : Fin m) ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h
      simp only at this
      omega
    rw [bzSuffix_eq_mul q S hkm, bzActE_mul, map_mul, hE, hK, bzActE_bzCol, bzActK_bzCol,
      bzKScale_other q p ⟨k, hkm⟩ (by simp only; omega) (by simp only; omega)]
    simp only [hc, ↓reduceIte, zero_mul, mul_zero, add_zero, one_pow, one_smul, and_self]

/-- The monomial of a tuple factors as $P \cdot z_{A,p} z_{B,p+1} \cdot Q$, where `A`, `B` are
its subsets in columns $p$, $p + 1$ and the outer factors do not depend on `A` and `B`, are
killed by $E_p$, and `Q` is fixed by $K_p$. -/
private theorem exists_bzTuple_eq_mul (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1))
    (S : Fin m → Finset (Fin n)) :
    ∃ P Q : BZExtAlg K q n m, bzActE q hq p P = 0 ∧ bzActE q hq p Q = 0 ∧
      bzActK q hq p Q = Q ∧ ∀ A B : Finset (Fin n),
        bzTuple q (Function.update (Function.update S ⟨p.val, by omega⟩ A)
            ⟨p.val + 1, by omega⟩ B) =
          P * (bzCol q A ⟨p.val, by omega⟩ * bzCol q B ⟨p.val + 1, by omega⟩) * Q := by
  refine ⟨bzPrefix q S p.val, bzSuffix q S (p.val + 2), bzActE_bzPrefix q hq p S (by omega),
    (bzActE_bzSuffix q hq p S le_rfl).left, (bzActE_bzSuffix q hq p S le_rfl).right,
    fun A B ↦ ?_⟩
  rw [← bzPrefix_mul_bzSuffix q _ p.val, bzSuffix_eq_mul q _ (show p.val < m by omega),
    bzSuffix_eq_mul q _ (show p.val + 1 < m by omega),
    bzPrefix_update q _ (c := ⟨p.val + 1, by omega⟩) (Nat.le_succ _),
    bzPrefix_update q _ (c := ⟨p.val, by omega⟩) le_rfl,
    bzSuffix_update q _ (c := ⟨p.val + 1, by omega⟩) (Nat.lt_succ_self _),
    bzSuffix_update q _ (c := ⟨p.val, by omega⟩) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))]
  simp only [Function.update_self, Function.update_of_ne (fin_castSucc_ne_succ p), mul_assoc]

/-- **Lemma 4.2.3 (`lem:Eaction`), first formula**: action of $E_p \in U_q(\mathfrak{gl}_m)$ on
the ordered basis `bzTuple q S` in `BZExtAlg K q n m`. -/
theorem bzActE_bzTuple (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) {p0 p1 : Fin m}
    (h0 : p0.val = p.val) (h1 : p1.val = p.val + 1) (S : Fin m → Finset (Fin n)) :
    bzActE q hq p (bzTuple q S) =
      ((-1 : K) ^ ((S p1).card + 1)) •
        ∑ r ∈ S p1,
          if r ∈ S p0 then 0
          else
            ((-q) ^ (-(((S p1).filter (· < r)).card : ℤ)) * (-q) ^ (invCount (S p0) {r})) •
              bzTuple q (Function.update (Function.update S p0 (insert r (S p0)))
                p1 ((S p1).erase r)) := by
  obtain ⟨a, ha⟩ := p0
  obtain ⟨b, hb⟩ := p1
  obtain rfl : a = p.val := h0
  obtain rfl : b = p.val + 1 := h1
  set p0 : Fin m := ⟨p.val, by omega⟩
  set p1 : Fin m := ⟨p.val + 1, by omega⟩
  obtain ⟨P, Q, hP, hQ, hKQ, hT⟩ := exists_bzTuple_eq_mul q hq p S
  have hS : bzTuple q S = P * (bzCol q (S p0) p0 * bzCol q (S p1) p1) * Q := by
    simpa only [Function.update_eq_self] using
      hT (S ⟨p.val, by omega⟩) (S ⟨p.val + 1, by omega⟩)
  have hne : p0 ≠ ⟨p.val + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp [p0] at this
  rw [hS, bzActE_mul, hQ, mul_zero, add_zero, hKQ, bzActE_mul, hP, zero_mul, zero_add,
    bzActE_mul, bzActE_bzCol, bzActE_bzCol]
  simp only [hne, p1, ↓reduceIte, zero_mul, zero_add, mul_smul_comm, smul_mul_assoc,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← mul_assoc (bzCol q (S p0) p0), bzCol_mul_bzGen]
  split_ifs with hr
  · simp
  · rw [hT, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]

/-- **Lemma 4.2.3 (`lem:Eaction`), second formula**: action of $F_p \in U_q(\mathfrak{gl}_m)$ on
the ordered basis `bzTuple q S` in `BZExtAlg K q n m`. -/
theorem bzActF_bzTuple (q : K) (hq : q ≠ 0) {n m : ℕ} (p : Fin (m - 1)) {p0 p1 : Fin m}
    (h0 : p0.val = p.val) (h1 : p1.val = p.val + 1) (S : Fin m → Finset (Fin n)) :
    bzActF q hq p (bzTuple q S) =
      ((-1 : K) ^ ((S p0).card + 1)) •
        ∑ r ∈ S p0,
          if r ∈ S p1 then 0
          else
            ((-q) ^ (-(((S p0).filter (r < ·)).card : ℤ)) * (-q) ^ (invCount {r} (S p1))) •
              bzTuple q (Function.update (Function.update S p0 ((S p0).erase r))
                p1 (insert r (S p1))) := by
  obtain ⟨a, ha⟩ := p0
  obtain ⟨b, hb⟩ := p1
  obtain rfl : a = p.val := h0
  obtain rfl : b = p.val + 1 := h1
  set p0 : Fin m := ⟨p.val, by omega⟩
  set p1 : Fin m := ⟨p.val + 1, by omega⟩
  have hne : p1 ≠ p0 := fun h ↦ by have := congrArg Fin.val h; dsimp [p0, p1] at this; omega
  have hS0 : revTuple S ⟨p.rev.val, by omega⟩ = (S p1).image Fin.rev := by
    rw [revTuple, rev_rev_castSucc]
  have hS1 : revTuple S ⟨p.rev.val + 1, by omega⟩ = (S p0).image Fin.rev := by
    rw [revTuple, rev_rev_succ]
  rw [bzActF_apply, bzRev_bzTuple_eq, bzActE_bzTuple q hq p.rev (p0 := ⟨p.rev.val, by omega⟩)
    (p1 := ⟨p.rev.val + 1, by omega⟩) rfl rfl]
  simp only [hS0, hS1, map_smul, map_sum, Finset.card_image_of_injective _ Fin.rev_injective,
    Finset.sum_image (fun _ _ _ _ h ↦ Fin.rev_injective h), rev_mem_image_rev]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs
  · exact map_zero _
  · rw [map_smul, bzRev_bzTuple_eq, revTuple_update, revTuple_update, revTuple_revTuple,
      rev_rev_succ, rev_rev_castSucc, Finset.image_insert, Fin.rev_rev,
      ← Finset.image_erase Fin.rev_injective, image_rev_image_rev, image_rev_image_rev,
      Function.update_comm hne, card_filter_lt_rev, invCount_singleton_right, card_filter_lt_rev,
      invCount_singleton_left]

/-- Exact conjugation: `bzActE` preserves `BZExtAlgDeg` and intertwines `bzExtAlgDegEquiv` with
`qExtNMLadderE`. -/
theorem bzExtAlgDegEquiv_bzActE (q : K) (hq : q ≠ 0) {n m K_deg : ℕ} (p : Fin (m - 1))
    (v : QExtNMDeg K n m K_deg) :
    bzActE q hq p ((bzExtAlgDegEquiv q hq n m K_deg).symm v).val =
      ((bzExtAlgDegEquiv q hq n m K_deg).symm (qExtNMLadderE q p v)).val := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single S c =>
    have hsmul : Finsupp.single S c = c • Finsupp.single S (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, map_smul]
    simp only [Submodule.coe_smul_of_tower, map_smul]
    congr 1
    rw [bzExtAlgDegEquiv_symm_single,
      bzActE_bzTuple q hq p (p0 := ⟨p.val, by omega⟩) (p1 := ⟨p.val + 1, by omega⟩) rfl rfl S.val,
      qExtNMLadderE_single q p (p0 := ⟨p.val, by omega⟩) (p1 := ⟨p.val + 1, by omega⟩) rfl rfl]
    simp only [map_smul, Submodule.coe_smul_of_tower, map_sum, Submodule.coe_sum]
    congr 1
    rw [← Finset.sum_attach (S.val ⟨p.val + 1, by omega⟩)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · simp
    · simp only [map_smul, Submodule.coe_smul_of_tower, bzExtAlgDegEquiv_symm_single]

/-- Exact conjugation: `bzActF` preserves `BZExtAlgDeg` and intertwines `bzExtAlgDegEquiv` with
`qExtNMLadderF`. -/
theorem bzExtAlgDegEquiv_bzActF (q : K) (hq : q ≠ 0) {n m K_deg : ℕ} (p : Fin (m - 1))
    (v : QExtNMDeg K n m K_deg) :
    bzActF q hq p ((bzExtAlgDegEquiv q hq n m K_deg).symm v).val =
      ((bzExtAlgDegEquiv q hq n m K_deg).symm (qExtNMLadderF q p v)).val := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single S c =>
    have hsmul : Finsupp.single S c = c • Finsupp.single S (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, map_smul]
    simp only [Submodule.coe_smul_of_tower, map_smul]
    congr 1
    rw [bzExtAlgDegEquiv_symm_single,
      bzActF_bzTuple q hq p (p0 := ⟨p.val, by omega⟩) (p1 := ⟨p.val + 1, by omega⟩) rfl rfl S.val,
      qExtNMLadderF_single q p (p0 := ⟨p.val, by omega⟩) (p1 := ⟨p.val + 1, by omega⟩) rfl rfl]
    simp only [map_smul, Submodule.coe_smul_of_tower, map_sum, Submodule.coe_sum]
    congr 1
    rw [← Finset.sum_attach (S.val ⟨p.val, by omega⟩)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    split_ifs with hr
    · simp
    · simp only [map_smul, Submodule.coe_smul_of_tower, bzExtAlgDegEquiv_symm_single]

/-- Moving `r` from column `p + 1` to column `p` adds the simple root `α_p` to the weight. -/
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

/-- Moving `r` from column `p` to column `p + 1` subtracts the simple root `α_p` from the
weight. -/
private theorem weight_update_F {n m : ℕ} (S : Fin m → Finset (Fin n)) (p : Fin (m - 1))
    {r : Fin n} (hr0 : r ∈ S ⟨p.val, by omega⟩) (hr1 : r ∉ S ⟨p.val + 1, by omega⟩) :
    (fun j : Fin m ↦
      ((Function.update (Function.update S ⟨p.val, by omega⟩ ((S ⟨p.val, by omega⟩).erase r))
        ⟨p.val + 1, by omega⟩ (insert r (S ⟨p.val + 1, by omega⟩)) j).card : ℤ)) =
    (fun j : Fin m ↦ ((S j).card : ℤ)) + -simpleRoot p := by
  rw [← sub_eq_add_neg, eq_sub_iff_add_eq, ← weight_update_E _ p (r := r) (by simp) (by simp)]
  funext j
  by_cases h1 : j = ⟨p.val + 1, by omega⟩
  · subst h1
    simp [Finset.erase_insert hr1]
  · by_cases h0 : j = ⟨p.val, by omega⟩
    · subst h0
      simp [Finset.insert_erase hr0]
    · simp [Function.update_of_ne h1, Function.update_of_ne h0]

/-- The weight $(|S_1|, \dots, |S_m|)$ of a basis vector of
$\bigwedge_q^K(\mathbb{C}_q^n \otimes \mathbb{C}_q^m)$ is $n$-bounded of coordinate sum $K$. -/
theorem qExtNM_weight_mem {n m K_deg : ℕ}
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) :
    (fun j : Fin m ↦ ((S.val j).card : ℤ)) ∈ nBoundedSumFinset m n K_deg := by
  rw [mem_nBoundedSumFinset]
  refine ⟨fun j ↦ ⟨Nat.cast_nonneg _, ?_⟩, ?_⟩
  · exact Int.ofNat_le.mpr ((Finset.card_le_univ (S.val j)).trans_eq (Fintype.card_fin n))
  · rw [weightSum, ← Nat.cast_sum, S.property]

/-- The weight projection for a weight that no basis vector has is zero. -/
private theorem qExtNMWeightProj_eq_zero {n m K_deg : ℕ} {μ : GlWeight m}
    (hμ : μ ∉ nBoundedSumFinset m n K_deg) :
    qExtNMWeightProj (K := K) (n := n) (K_deg := K_deg) μ = 0 := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  have hS : (fun j : Fin m ↦ ((S.val j).card : ℤ)) ≠ μ := fun h ↦ hμ (h ▸ qExtNM_weight_mem S)
  simp [qExtNMWeightProj_single, hS]

/-- An endomorphism of `QExtNMDeg K n m d` sending every basis vector of weight `μ` to a vector
of weight `μ + α` intertwines the weight projections for `ν` and `ν + α`. -/
private theorem weightProj_shift {n m K_deg : ℕ} (T : Module.End K (QExtNMDeg K n m K_deg))
    (α : GlWeight m)
    (hT : ∀ S μ, qExtNMWeightProj μ (T (Finsupp.single S 1)) =
      if (fun j : Fin m ↦ ((S.val j).card : ℤ)) + α = μ then T (Finsupp.single S 1) else 0)
    (ν : nBoundedSumFinset m n K_deg) :
    (T * qExtNMWeightProj ν.val =
      if ν.val + α ∈ nBoundedSumFinset m n K_deg then qExtNMWeightProj (ν.val + α) * T else 0) ∧
    (qExtNMWeightProj ν.val * T =
      if ν.val - α ∈ nBoundedSumFinset m n K_deg then T * qExtNMWeightProj (ν.val - α) else 0) := by
  constructor
  · refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
    by_cases hS : (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν.val
    · have h := hT S (ν.val + α)
      rw [hS] at h
      split_ifs with hmem
      · simpa [qExtNMWeightProj_single, hS] using h.symm
      · simpa [qExtNMWeightProj_single, hS, qExtNMWeightProj_eq_zero hmem] using h.symm
    · split_ifs <;> simp [qExtNMWeightProj_single, hS, hT]
  · refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
    by_cases hS : (fun j : Fin m ↦ ((S.val j).card : ℤ)) = ν.val - α
    · have hmem : ν.val - α ∈ nBoundedSumFinset m n K_deg := hS ▸ qExtNM_weight_mem S
      simp [qExtNMWeightProj_single, hS, hT, hmem]
    · have hS' : (fun j : Fin m ↦ ((S.val j).card : ℤ)) + α ≠ ν.val := fun h ↦
        hS (eq_sub_of_add_eq h)
      split_ifs <;> simp [qExtNMWeightProj_single, hS, hS', hT]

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

/-- `qExtNMLadderE q p` raises weights by the simple root `α_p`. -/
private theorem qExtNMWeightProj_ladderE_single (q : K) {n m K_deg : ℕ} (p : Fin (m - 1))
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) (μ : GlWeight m) :
    qExtNMWeightProj μ (qExtNMLadderE q p (Finsupp.single S (1 : K))) =
      if (fun j : Fin m ↦ ((S.val j).card : ℤ)) + simpleRoot p = μ then
        qExtNMLadderE q p (Finsupp.single S 1) else 0 := by
  rw [qExtNMLadderE_single q p (p0 := ⟨p.val, by omega⟩) (p1 := ⟨p.val + 1, by omega⟩) rfl rfl]
  simp only [map_smul, map_sum]
  split_ifs with hμ
  · refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
    split_ifs with hr
    · simp
    · simp only [map_smul, qExtNMWeightProj_single, weight_update_E S.val p r.property hr, hμ,
        ↓reduceIte]
  · rw [smul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun r _ ↦ ?_)
    split_ifs with hr
    · simp
    · simp only [map_smul, qExtNMWeightProj_single, weight_update_E S.val p r.property hr, hμ,
        ↓reduceIte, smul_zero]

/-- `qExtNMLadderF q p` lowers weights by the simple root `α_p`. -/
private theorem qExtNMWeightProj_ladderF_single (q : K) {n m K_deg : ℕ} (p : Fin (m - 1))
    (S : {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg}) (μ : GlWeight m) :
    qExtNMWeightProj μ (qExtNMLadderF q p (Finsupp.single S (1 : K))) =
      if (fun j : Fin m ↦ ((S.val j).card : ℤ)) + -simpleRoot p = μ then
        qExtNMLadderF q p (Finsupp.single S 1) else 0 := by
  rw [qExtNMLadderF_single q p (p0 := ⟨p.val, by omega⟩) (p1 := ⟨p.val + 1, by omega⟩) rfl rfl]
  simp only [map_smul, map_sum]
  split_ifs with hμ
  · refine congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_)
    split_ifs with hr
    · simp
    · simp only [map_smul, qExtNMWeightProj_single, weight_update_F S.val p r.property hr, hμ,
        ↓reduceIte]
  · rw [smul_eq_zero]
    refine Or.inr (Finset.sum_eq_zero fun r _ ↦ ?_)
    split_ifs with hr
    · simp
    · simp only [map_smul, qExtNMWeightProj_single, weight_update_F S.val p r.property hr, hμ,
        ↓reduceIte, smul_zero]

private theorem qExtNMLadderE_mul_weightProj (q : K) {n m K_deg : ℕ}
    (p : Fin (m - 1)) (ν : nBoundedSumFinset m n K_deg) :
    qExtNMLadderE (K := K) (n := n) (m := m) (K_deg := K_deg) q p * qExtNMWeightProj ν.val =
      if h : ν.val + simpleRoot p ∈ nBoundedSumFinset m n K_deg then
        qExtNMWeightProj (⟨ν.val + simpleRoot p, h⟩ : nBoundedSumFinset m n K_deg).val *
          qExtNMLadderE q p
      else 0 := by
  simpa only [dite_eq_ite] using
    (weightProj_shift _ _ (qExtNMWeightProj_ladderE_single q p) ν).left

private theorem qExtNMWeightProj_mul_ladderE (q : K) {n m K_deg : ℕ}
    (p : Fin (m - 1)) (ν : nBoundedSumFinset m n K_deg) :
    qExtNMWeightProj (K := K) (n := n) (m := m) (K_deg := K_deg) ν.val * qExtNMLadderE q p =
      if h : ν.val - simpleRoot p ∈ nBoundedSumFinset m n K_deg then
        qExtNMLadderE q p *
          qExtNMWeightProj (⟨ν.val - simpleRoot p, h⟩ : nBoundedSumFinset m n K_deg).val
      else 0 := by
  simpa only [dite_eq_ite] using
    (weightProj_shift _ _ (qExtNMWeightProj_ladderE_single q p) ν).right

private theorem qExtNMLadderF_mul_weightProj (q : K) {n m K_deg : ℕ}
    (p : Fin (m - 1)) (ν : nBoundedSumFinset m n K_deg) :
    qExtNMLadderF (K := K) (n := n) (m := m) (K_deg := K_deg) q p * qExtNMWeightProj ν.val =
      if h : ν.val - simpleRoot p ∈ nBoundedSumFinset m n K_deg then
        qExtNMWeightProj (⟨ν.val - simpleRoot p, h⟩ : nBoundedSumFinset m n K_deg).val *
          qExtNMLadderF q p
      else 0 := by
  simpa only [dite_eq_ite, sub_eq_add_neg] using
    (weightProj_shift _ _ (qExtNMWeightProj_ladderF_single q p) ν).left

private theorem qExtNMWeightProj_mul_ladderF (q : K) {n m K_deg : ℕ}
    (p : Fin (m - 1)) (ν : nBoundedSumFinset m n K_deg) :
    qExtNMWeightProj (K := K) (n := n) (m := m) (K_deg := K_deg) ν.val * qExtNMLadderF q p =
      if h : ν.val + simpleRoot p ∈ nBoundedSumFinset m n K_deg then
        qExtNMLadderF q p *
          qExtNMWeightProj (⟨ν.val + simpleRoot p, h⟩ : nBoundedSumFinset m n K_deg).val
      else 0 := by
  simpa only [dite_eq_ite, sub_neg_eq_add] using
    (weightProj_shift _ _ (qExtNMWeightProj_ladderF_single q p) ν).right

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
  have hcomm := LinearMap.congr_fun (bzActE_comm_bzActF (u : K) u.ne_zero hq p p)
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
  have hcomm := LinearMap.congr_fun (bzActE_comm_bzActF (u : K) u.ne_zero hq p r) (e.symm v).val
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

/-- The idempotent $1_\lambda$ acts on `QExtNMDeg K n m d` by the weight projection. -/
@[simp] theorem qExtNMDegDotAlgRep_idemp {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (ν : nBoundedSumFinset m n K_deg) :
    qExtNMDegDotAlgRep hq n m K_deg (DotAlgRing.idemp u ν) = qExtNMWeightProj ν.val := by
  simp [qExtNMDegDotAlgRep]

/-- The generator $E_i 1_\lambda$ acts on `QExtNMDeg K n m d` by `qExtNMLadderE` after the weight
projection. -/
@[simp] theorem qExtNMDegDotAlgRep_genE {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (p : Fin (m - 1)) :
    qExtNMDegDotAlgRep hq n m K_deg (DotAlgRing.genE u p) = qExtNMLadderE (u : K) p := by
  simp [qExtNMDegDotAlgRep]

/-- The generator $F_i 1_\lambda$ acts on `QExtNMDeg K n m d` by `qExtNMLadderF` after the weight
projection. -/
@[simp] theorem qExtNMDegDotAlgRep_genF {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (n m K_deg : ℕ) (p : Fin (m - 1)) :
    qExtNMDegDotAlgRep hq n m K_deg (DotAlgRing.genF u p) = qExtNMLadderF (u : K) p := by
  simp [qExtNMDegDotAlgRep]

end Lemma43

end Papers.arxiv_1210_6437

/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweAlg

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Signed Jimbo Crossing and Column Yang–Baxter Relations

Establishes the Yang–Baxter equation for the signed Jimbo crossing $\sigma$, the exterior
relations for `leftInsertCol`, compatibility `(L2)` between `crossCol` and `leftInsertCol`,
and the column Yang–Baxter relation `(L3)` for `crossCol`.
-/

public noncomputable section

open scoped BigOperators
open Finset

namespace Papers.arxiv_1210_6437

universe u

section SigmaBZ

variable {K : Type u} [Field K]

theorem finsupp_sum_smul {α M : Type*} [AddCommMonoid M] [Module K M]
    (c : K) (f : α →₀ K) (g : α → M) :
    (c • f).sum (fun x d ↦ d • g x) = c • f.sum (fun x d ↦ d • g x) := by
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
  refine Finsupp.sum_congr fun x _ ↦ ?_
  rw [smul_eq_mul, mul_smul]

theorem finsupp_lsum_toSpan {α M : Type*} [AddCommMonoid M] [Module K M]
    (g : α → M) (f : α →₀ K) :
    Finsupp.lsum K (fun x ↦ LinearMap.toSpanSingleton K M (g x)) f =
      f.sum fun x c ↦ c • g x := by
  simp only [Finsupp.lsum_apply]
  refine Finsupp.sum_congr fun _ _ ↦ rfl

theorem linearMap_finsuppSum_apply {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Module K M] [Module K N] (f : α →₀ K) (g : α → K → M →ₗ[K] N) (x : M) :
    (f.sum g) x = f.sum fun a c ↦ g a c x := by
  simp [Finsupp.sum, LinearMap.sum_apply]

/-! #### Signed Jimbo Crossing $\sigma$, Yang–Baxter Equation, and Flatness (`bzExtAlgEquiv`) -/

/-- Signed Jimbo $R$-matrix $\sigma(e_i \otimes e_l)$ on `(Fin n × Fin n) →₀ K` governing
cross-column commutations in `BZExtAlg K q n m`. -/
def sigmaBZPair (q : K) {n : ℕ} (i l : Fin n) : (Fin n × Fin n) →₀ K :=
  if i = l then (-q⁻¹) • Finsupp.single (i, i) 1
  else if i < l then -Finsupp.single (l, i) 1 + (q - q⁻¹) • Finsupp.single (i, l) 1
  else -Finsupp.single (l, i) 1

theorem sigmaBZPair_eq (q : K) {n : ℕ} (i : Fin n) :
    sigmaBZPair q i i = (-q⁻¹) • Finsupp.single (i, i) 1 := by
  simp [sigmaBZPair]

theorem sigmaBZPair_lt (q : K) {n : ℕ} {i l : Fin n} (h : i < l) :
    sigmaBZPair q i l = -Finsupp.single (l, i) 1 + (q - q⁻¹) • Finsupp.single (i, l) 1 := by
  simp [sigmaBZPair, ne_of_lt h, h]

theorem sigmaBZPair_gt (q : K) {n : ℕ} {i l : Fin n} (h : l < i) :
    sigmaBZPair q i l = -Finsupp.single (l, i) 1 := by
  simp [sigmaBZPair, ne_of_gt h, not_lt.mpr (le_of_lt h)]

/-- Linear endomorphism $\sigma$ on `(Fin n × Fin n) →₀ K`. -/
def sigmaBZ (q : K) {n : ℕ} : Module.End K ((Fin n × Fin n) →₀ K) :=
  Finsupp.lsum K fun p ↦ LinearMap.toSpanSingleton K _ (sigmaBZPair q p.1 p.2)

@[simp] theorem sigmaBZ_single (q : K) {n : ℕ} (i l : Fin n) (c : K) :
    sigmaBZ q (Finsupp.single (i, l) c) = c • sigmaBZPair q i l := by
  simp [sigmaBZ]

theorem sigmaBZ_eq (q : K) {n : ℕ} :
    sigmaBZ q (n := n) =
      Finsupp.lsum K fun p ↦ LinearMap.toSpanSingleton K _ (sigmaBZPair q p.1 p.2) := by rfl

/-- Action of $\sigma$ on slots `(1, 2)` of `(Fin n × Fin n × Fin n) →₀ K`. -/
def sigmaBZ12 (q : K) {n : ℕ} : Module.End K ((Fin n × Fin n × Fin n) →₀ K) :=
  Finsupp.lsum K fun t ↦ LinearMap.toSpanSingleton K _ <|
    (sigmaBZPair q t.1 t.2.1).sum fun ab c ↦ c • Finsupp.single (ab.1, ab.2, t.2.2) 1

/-- Action of $\sigma$ on slots `(2, 3)` of `(Fin n × Fin n × Fin n) →₀ K`. -/
def sigmaBZ23 (q : K) {n : ℕ} : Module.End K ((Fin n × Fin n × Fin n) →₀ K) :=
  Finsupp.lsum K fun t ↦ LinearMap.toSpanSingleton K _ <|
    (sigmaBZPair q t.2.1 t.2.2).sum fun bc c ↦ c • Finsupp.single (t.1, bc.1, bc.2) 1

theorem sigmaBZ12_single_eq (q : K) {n : ℕ} (i k : Fin n) :
    sigmaBZ12 q (Finsupp.single (i, i, k) 1) = (-q⁻¹) • Finsupp.single (i, i, k) 1 := by
  simp only [sigmaBZ12, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
    sigmaBZPair_eq]
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_single_index (by simp)]
  simp

theorem sigmaBZ12_single_lt (q : K) {n : ℕ} {i j : Fin n} (h : i < j) (k : Fin n) :
    sigmaBZ12 q (Finsupp.single (i, j, k) 1) =
      -Finsupp.single (j, i, k) 1 + (q - q⁻¹) • Finsupp.single (i, j, k) 1 := by
  simp only [sigmaBZ12, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
    sigmaBZPair_lt q h]
  rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _),
    Finsupp.sum_neg_index (by simp), Finsupp.sum_smul_index' (by simp),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp

theorem sigmaBZ12_single_gt (q : K) {n : ℕ} {i j : Fin n} (h : j < i) (k : Fin n) :
    sigmaBZ12 q (Finsupp.single (i, j, k) 1) = -Finsupp.single (j, i, k) 1 := by
  simp only [sigmaBZ12, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
    sigmaBZPair_gt q h]
  rw [Finsupp.sum_neg_index (by simp), Finsupp.sum_single_index (by simp)]
  simp

theorem sigmaBZ23_single_eq (q : K) {n : ℕ} (i j : Fin n) :
    sigmaBZ23 q (Finsupp.single (i, j, j) 1) = (-q⁻¹) • Finsupp.single (i, j, j) 1 := by
  simp only [sigmaBZ23, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
    sigmaBZPair_eq]
  rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_single_index (by simp)]
  simp

theorem sigmaBZ23_single_lt (q : K) {n : ℕ} (i : Fin n) {j k : Fin n} (h : j < k) :
    sigmaBZ23 q (Finsupp.single (i, j, k) 1) =
      -Finsupp.single (i, k, j) 1 + (q - q⁻¹) • Finsupp.single (i, j, k) 1 := by
  simp only [sigmaBZ23, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
    sigmaBZPair_lt q h]
  rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _),
    Finsupp.sum_neg_index (by simp), Finsupp.sum_smul_index' (by simp),
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp

theorem sigmaBZ23_single_gt (q : K) {n : ℕ} (i : Fin n) {j k : Fin n} (h : k < j) :
    sigmaBZ23 q (Finsupp.single (i, j, k) 1) = -Finsupp.single (i, k, j) 1 := by
  simp only [sigmaBZ23, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
    sigmaBZPair_gt q h]
  rw [Finsupp.sum_neg_index (by simp), Finsupp.sum_single_index (by simp)]
  simp

/-- Yang–Baxter equation $\sigma_{12} \sigma_{23} \sigma_{12} = \sigma_{23} \sigma_{12} \sigma_{23}$
for the signed Jimbo crossing $\sigma$. -/
theorem sigmaBZ_ybe (q : K) (hq0 : q ≠ 0) {n : ℕ} :
    sigmaBZ12 q (n := n) ∘ₗ sigmaBZ23 q ∘ₗ sigmaBZ12 q =
      sigmaBZ23 q ∘ₗ sigmaBZ12 q ∘ₗ sigmaBZ23 q := by
  ext ⟨i, j, k⟩ t
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rcases lt_trichotomy i j with hij | hij | hij <;>
    rcases lt_trichotomy j k with hjk | hjk | hjk
  · have hik : i < k := lt_trans hij hjk
    simp only [sigmaBZ12_single_lt q hij, sigmaBZ23_single_lt q _ hjk, map_add, map_neg,
      map_smul, sigmaBZ23_single_lt q _ hik, sigmaBZ12_single_lt q hjk,
      sigmaBZ12_single_gt q hij, sigmaBZ12_single_lt q hik, sigmaBZ23_single_gt q _ hjk,
      sigmaBZ23_single_lt q _ hij, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · subst hjk
    simp only [sigmaBZ12_single_lt q hij, sigmaBZ23_single_eq, map_add, map_neg, map_smul,
      sigmaBZ23_single_lt q _ hij, sigmaBZ12_single_eq, sigmaBZ12_single_gt q hij,
      Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hq0]; ring
  · rcases lt_trichotomy i k with hik | hik | hik
    · simp only [sigmaBZ12_single_lt q hij, sigmaBZ23_single_gt q _ hjk, map_add, map_neg,
        map_smul, sigmaBZ23_single_lt q _ hik, sigmaBZ12_single_gt q hjk,
        sigmaBZ12_single_gt q hij, sigmaBZ12_single_lt q hik, sigmaBZ23_single_lt q _ hjk,
        sigmaBZ23_single_lt q _ hij, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · subst hik
      simp only [sigmaBZ12_single_lt q hij, sigmaBZ23_single_gt q _ hjk, map_add, map_neg,
        map_smul, sigmaBZ23_single_eq, sigmaBZ12_single_gt q hjk,
        sigmaBZ12_single_eq, sigmaBZ23_single_lt q _ hjk, Finsupp.coe_add, Finsupp.coe_neg,
        Finsupp.coe_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hq0]
    · simp only [sigmaBZ12_single_lt q hij, sigmaBZ23_single_gt q _ hjk, map_add, map_neg,
        map_smul, sigmaBZ23_single_gt q _ hik, sigmaBZ12_single_gt q hjk,
        sigmaBZ12_single_gt q hik, sigmaBZ23_single_lt q _ hij, Finsupp.coe_add, Finsupp.coe_neg,
        Finsupp.coe_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · subst hij
    simp only [sigmaBZ12_single_eq, sigmaBZ23_single_lt q _ hjk, map_add, map_neg, map_smul,
      sigmaBZ12_single_lt q hjk, sigmaBZ23_single_eq, sigmaBZ23_single_gt q _ hjk,
      Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul]
    field_simp [hq0]; ring
  · subst hij; subst hjk
    simp only [sigmaBZ12_single_eq, sigmaBZ23_single_eq, map_smul, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul]
  · subst hij
    simp only [sigmaBZ12_single_eq, sigmaBZ23_single_gt q _ hjk, map_neg, map_smul,
      sigmaBZ12_single_gt q hjk, sigmaBZ23_single_eq, Finsupp.coe_neg, Finsupp.coe_smul,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rcases lt_trichotomy i k with hik | hik | hik
    · simp only [sigmaBZ12_single_gt q hij, sigmaBZ23_single_lt q _ hjk, map_add, map_neg,
        map_smul, sigmaBZ23_single_lt q _ hik, sigmaBZ12_single_lt q hjk,
        sigmaBZ12_single_lt q hij, sigmaBZ12_single_lt q hik, sigmaBZ23_single_gt q _ hjk,
        sigmaBZ23_single_gt q _ hij, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · subst hik
      simp only [sigmaBZ12_single_gt q hij, sigmaBZ23_single_lt q _ hjk, map_add, map_neg,
        map_smul, sigmaBZ23_single_eq, sigmaBZ12_single_lt q hjk,
        sigmaBZ12_single_eq, sigmaBZ23_single_gt q _ hjk, Finsupp.coe_add, Finsupp.coe_neg,
        Finsupp.coe_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hq0]
    · simp only [sigmaBZ12_single_gt q hij, sigmaBZ23_single_lt q _ hjk, map_add, map_neg,
        map_smul, sigmaBZ23_single_gt q _ hik, sigmaBZ12_single_lt q hjk,
        sigmaBZ12_single_gt q hik,
        sigmaBZ23_single_gt q _ hij, Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      ring
  · subst hjk
    simp only [sigmaBZ12_single_gt q hij, sigmaBZ23_single_eq, map_neg, map_smul,
      sigmaBZ23_single_gt q _ hij, sigmaBZ12_single_eq, Finsupp.coe_neg, Finsupp.coe_smul,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · have hik : k < i := lt_trans hjk hij
    simp only [sigmaBZ12_single_gt q hij, sigmaBZ23_single_gt q _ hjk, map_neg,
      sigmaBZ23_single_gt q _ hik, sigmaBZ12_single_gt q hjk, sigmaBZ12_single_gt q hik,
      sigmaBZ23_single_gt q _ hij, Finsupp.coe_neg, Pi.neg_apply]

/-- Single-column left insertion as a linear endomorphism of `Finset (Fin n) →₀ K`. -/
def leftInsertColLin (q : K) {n : ℕ} (i : Fin n) : Module.End K (Finset (Fin n) →₀ K) :=
  Finsupp.lsum K fun S ↦ LinearMap.toSpanSingleton K _ (leftInsertCol q i S)

theorem leftInsertColLin_eq (q : K) {n : ℕ} (i : Fin n) :
    leftInsertColLin q i (n := n) =
      Finsupp.lsum K fun S ↦ LinearMap.toSpanSingleton K _ (leftInsertCol q i S) := by rfl

@[simp] theorem leftInsertColLin_single (q : K) {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (c : K) :
    leftInsertColLin q i (Finsupp.single S c) = c • leftInsertCol q i S := by
  simp [leftInsertColLin]

theorem leftInsertColLin_self (q : K) {n : ℕ} (i : Fin n) :
    leftInsertColLin q i ∘ₗ leftInsertColLin q i = 0 := by
  ext S T
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, leftInsertColLin_single, one_smul,
    LinearMap.zero_apply, Finsupp.zero_apply, leftInsertCol_eq]
  by_cases hi : i ∈ S
  · simp [hi]
  · simp only [hi, ↓reduceIte, leftInsertColLin_single, leftInsertCol_eq,
      Finset.mem_insert_self, smul_zero, Finsupp.zero_apply]

theorem leftInsertColLin_lt (q : K) {n : ℕ} {i l : Fin n} (h : i < l) :
    leftInsertColLin q i ∘ₗ leftInsertColLin q l =
      (-q) • (leftInsertColLin q l ∘ₗ leftInsertColLin q i) := by
  refine Finsupp.lhom_ext' fun S ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, leftInsertColLin_single, one_smul,
    LinearMap.smul_apply, leftInsertCol_eq]
  have hne : i ≠ l := ne_of_lt h
  by_cases hi : i ∈ S <;> by_cases hl : l ∈ S
  · simp [hi, hl]
  · simp only [hi, hl, ↓reduceIte, leftInsertColLin_single, leftInsertCol_eq,
      Finset.mem_insert, hne, false_or, smul_zero, map_zero]
  · simp only [hi, hl, ↓reduceIte, leftInsertColLin_single, leftInsertCol_eq,
      Finset.mem_insert, hne.symm, false_or, smul_zero, map_zero]
  · simp only [hi, hl, ↓reduceIte, leftInsertColLin_single, leftInsertCol_eq,
      Finset.mem_insert, hne, hne.symm, false_or, smul_smul, Finset.insert_comm i l S,
      Finsupp.smul_single]
    have hfilt1 : (insert l S).filter (i < ·) = insert l (S.filter (i < ·)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hix⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hix⟩
      · rintro (rfl | ⟨hx, hix⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr hx, hix⟩
    have hfilt2 : (insert i S).filter (l < ·) = S.filter (l < ·) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hlx⟩
        · exact (lt_asymm h hlx).elim
        · exact ⟨hx, hlx⟩
      · rintro ⟨hx, hlx⟩; exact ⟨Or.inr hx, hlx⟩
    have hlnot : l ∉ S.filter (i < ·) := fun hx ↦ hl (Finset.mem_filter.mp hx).1
    rw [hfilt1, hfilt2, Finset.card_insert_of_notMem hlnot, pow_succ]
    congr 1; ring

/-- Any `y` in the `(-q⁻¹)`-eigenspace of `sigmaBZ q` annihilates double column insertion. -/
theorem leftInsertCol2_of_sigma (q : K) (hq0 : q ≠ 0) {n : ℕ}
    (y : (Fin n × Fin n) →₀ K) (hy : sigmaBZ q y = (-q⁻¹) • y)
    (v : Finset (Fin n) →₀ K) :
    y.sum (fun ab c ↦ c • leftInsertColLin q ab.1 (leftInsertColLin q ab.2 v)) = 0 := by
  have hrel : ∀ {a b : Fin n}, a < b → y (b, a) = q * y (a, b) := by
    intro a b hab
    have hba := DFunLike.congr_fun hy (b, a)
    have hba' : (y.sum fun p c ↦ c • sigmaBZPair q p.1 p.2) (b, a) = -q⁻¹ * y (b, a) := by
      have hs : sigmaBZ q y = y.sum fun p c ↦ c • sigmaBZPair q p.1 p.2 :=
        finsupp_lsum_toSpan _ y
      rw [hs] at hba
      simpa only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] using hba
    rw [Finsupp.sum_apply] at hba'
    have hsum : (y.sum fun p c ↦ (c • sigmaBZPair q p.1 p.2) (b, a)) =
        -y (a, b) := by
      rw [Finsupp.sum_eq_single (a, b)]
      · simp [sigmaBZPair_lt q hab, ne_of_lt hab]
      · rintro ⟨i, l⟩ _ hne
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rcases lt_trichotomy i l with hil | rfl | hil
        · rw [sigmaBZPair_lt q hil]
          have h1 : (l, i) ≠ (b, a) := fun h ↦ hne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          have h2 : (i, l) ≠ (b, a) := fun h ↦
            lt_asymm hab (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hil)
          simp [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h2.symm]
        · rw [sigmaBZPair_eq]
          have h1 : (i, i) ≠ (b, a) := fun h ↦
            ne_of_gt hab ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
          simp [Finsupp.single_eq_of_ne h1.symm]
        · rw [sigmaBZPair_gt q hil]
          have h1 : (l, i) ≠ (b, a) := fun h ↦
            lt_asymm hab (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hil)
          simp [Finsupp.single_eq_of_ne h1.symm]
      · simp
    rw [hsum] at hba'
    calc y (b, a) = q * (q⁻¹ * y (b, a)) := by rw [← mul_assoc, mul_inv_cancel₀ hq0, one_mul]
      _ = q * (-(-q⁻¹ * y (b, a))) := by ring
      _ = q * y (a, b) := by rw [← hba', neg_neg]
  rw [Finsupp.sum_fintype _ _ (by intro _; simp)]
  have hsplit : (∑ p : Fin n × Fin n,
      y p • leftInsertColLin q p.1 (leftInsertColLin q p.2 v)) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2),
        y p • leftInsertColLin q p.1 (leftInsertColLin q p.2 v)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        y p • leftInsertColLin q p.1 (leftInsertColLin q p.2 v)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1),
        y p • leftInsertColLin q p.1 (leftInsertColLin q p.2 v)) := by
    rw [← Finset.sum_union, ← Finset.sum_union]
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext ⟨a, b⟩
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with rfl | h1
      · exact lt_irrefl a h2
      · exact lt_asymm h1 h2
    · rw [Finset.disjoint_filter]; intro ⟨a, b⟩ _ h1 h2; exact ne_of_lt h2 h1
  rw [hsplit]
  have hdiag : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2),
      y p • leftInsertColLin q p.1 (leftInsertColLin q p.2 v)) = 0 := by
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hp ↦ ?_
    have hab : a = b := (Finset.mem_filter.mp hp).2
    subst hab
    have h0 := LinearMap.congr_fun (leftInsertColLin_self q a) v
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
    rw [h0, smul_zero]
  have hswap : (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1),
      y p • leftInsertColLin q p.1 (leftInsertColLin q p.2 v)) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        y (p.2, p.1) • leftInsertColLin q p.2 (leftInsertColLin q p.1 v) := by
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
    · intro ⟨a, b⟩ hp
      exact ⟨(b, a), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp,
        rfl⟩
    · intro ⟨a, b⟩ _; rfl
  rw [hdiag, zero_add, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hp ↦ ?_
  have hab : a < b := (Finset.mem_filter.mp hp).2
  have hlt := LinearMap.congr_fun (leftInsertColLin_lt q hab) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hlt
  rw [hlt, hrel hab, smul_smul, ← add_smul]
  have h0 : y (a, b) * (-q) + q * y (a, b) = 0 := by ring
  rw [h0, zero_smul]

/-- The right-hand side of compatibility (L2) between `crossCol` and `leftInsertCol`:
first braid `(i, a)` via `sigmaBZPair`, then cross the second leg past `S`, then insert the first
leg into the resulting subset. -/
def stepInsCross (q : K) {n : ℕ} (i a : Fin n) (S : Finset (Fin n)) :
    (Finset (Fin n) × Fin n) →₀ K :=
  (sigmaBZPair q i a).sum fun p c ↦
    c • (crossCol q p.2 S).sum fun tl d ↦
      d • (leftInsertCol q p.1 tl.1).sum fun T e ↦
        e • Finsupp.single (T, tl.2) 1

theorem stepInsCross_eq (q : K) {n : ℕ} (i a : Fin n) (S : Finset (Fin n)) :
    stepInsCross q i a S =
      (sigmaBZPair q i a).sum fun p c ↦
        c • (crossCol q p.2 S).sum fun tl d ↦
          d • (leftInsertCol q p.1 tl.1).sum fun T e ↦
            e • Finsupp.single (T, tl.2) (1 : K) := by rfl

theorem crossCol_insert_max (q : K) {n : ℕ} (i a : Fin n) {S : Finset (Fin n)}
    (hmax : ∀ x ∈ S, x < a) :
    crossCol q i (insert a S) = stepInsCross q i a S := by
  have hanot : a ∉ S := fun h ↦ lt_irrefl a (hmax a h)
  have hcard : (insert a S).card = S.card + 1 := Finset.card_insert_of_notMem hanot
  have hcross_gt : ∀ (b : Fin n), (∀ x ∈ S, x < b) →
      crossCol q b S = (-1 : K) ^ S.card • Finsupp.single (S, b) 1 := by
    intro b hb
    have hbnot : b ∉ S := fun h ↦ lt_irrefl b (hb b h)
    have hfilt : S.filter (b < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hb x hx))
    simp [crossCol_eq, hbnot, hfilt, Finsupp.smul_single]
  have hins_gt : ∀ (T : Finset (Fin n)), (∀ x ∈ T, x < a) →
      leftInsertCol q a T = Finsupp.single (insert a T) 1 := by
    intro T hT
    have haT : a ∉ T := fun h ↦ lt_irrefl a (hT a h)
    have hfilt : T.filter (a < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hT x hx))
    simp [leftInsertCol_eq, haT, hfilt]
  rcases lt_trichotomy i a with hlt | rfl | hgt
  · simp only [stepInsCross, sigmaBZPair_lt q hlt]
    rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _),
      Finsupp.sum_neg_index (by simp), Finsupp.sum_smul_index' (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [smul_eq_mul, mul_one, hcross_gt a hmax]
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_single_index (by simp)]
    simp only [smul_eq_mul, mul_one]
    have hmem_iff : i ∈ insert a S ↔ i ∈ S := by simp [ne_of_lt hlt]
    by_cases hiS : i ∈ S
    · have hhi : i ∈ insert a S := hmem_iff.mpr hiS
      rw [crossCol_eq q i (insert a S), crossCol_eq q i S, leftInsertCol_eq q i S]
      simp only [hiS, hhi, ↓reduceIte, add_zero, hcard, Finsupp.sum_single_index, zero_smul,
        Finsupp.sum_zero_index, smul_zero, hins_gt S hmax, one_smul, Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.single_zero, neg_smul, ← Finsupp.single_neg]
      congr 1; rw [pow_succ]; ring
    · have hhi : i ∉ insert a S := fun h ↦ hiS (hmem_iff.mp h)
      have hsum_fin : ∀ (U : Finset (Fin n)) (g : Fin n → (Finset (Fin n) × Fin n) →₀ K),
          (∑ l ∈ U, g l).sum (fun tl d ↦
            d • (leftInsertCol q a tl.1).sum fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K)) =
          ∑ l ∈ U, (g l).sum (fun tl d ↦
            d • (leftInsertCol q a tl.1).sum fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K)) := by
        intro U g
        induction U using Finset.cons_induction with
        | empty => simp
        | cons x s hx ihs =>
          rw [Finset.sum_cons, Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _),
            ihs, Finset.sum_cons]
      rw [crossCol_eq q i (insert a S), crossCol_eq q i S, leftInsertCol_eq q i S]
      simp only [hiS, hhi, ↓reduceIte, mul_one, hcard]
      rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _), hsum_fin,
        Finsupp.sum_single_index (by simp), hins_gt S hmax, Finsupp.sum_single_index (by simp),
        Finsupp.sum_single_index (by simp)]
      simp only [neg_smul, one_smul, smul_smul, neg_add, ← Finset.sum_neg_distrib]
      have hfilt_eq : (insert a S).filter (i < ·) = insert a (S.filter (i < ·)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hx, hix⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hix⟩
        · rintro (rfl | ⟨hx, hix⟩)
          · exact ⟨Or.inl rfl, hlt⟩
          · exact ⟨Or.inr hx, hix⟩
      have hanot_f : a ∉ S.filter (i < ·) := fun h ↦ hanot (Finset.mem_filter.mp h).1
      rw [hfilt_eq, Finset.sum_insert hanot_f]
      have ht0 : -((-1 : K) ^ S.card • Finsupp.single (insert a S, i) (1 : K)) =
          Finsupp.single (insert a S, i) ((-1 : K) ^ (S.card + 1)) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one, ← Finsupp.single_neg]
        congr 1; rw [pow_succ]; ring
      have hta :
          ((q - q⁻¹) * ((-1 : K) ^ S.card * (-q) ^ (S.filter (i < ·)).card)) •
            Finsupp.single (insert i S, a) (1 : K) =
          Finsupp.single (insert i ((insert a S).erase a), a)
            ((-1 : K) ^ (S.card + 1 - 1) * (q - q⁻¹) *
              (-q) ^ ((insert a S).filter fun s ↦ i < s ∧ s < a).card) := by
        have her : (insert a S).erase a = S := Finset.erase_insert hanot
        have hfa : (insert a S).filter (fun s ↦ i < s ∧ s < a) = S.filter (i < ·) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, h1, h2⟩
            · exact (lt_irrefl x h2).elim
            · exact ⟨hx, h1⟩
          · rintro ⟨hx, h1⟩; exact ⟨Or.inr hx, h1, hmax x hx⟩
        rw [her, hfa, Nat.add_sub_cancel, Finsupp.smul_single, smul_eq_mul, mul_one]
        congr 1; ring
      have htsum :
          (∑ l ∈ S.filter (i < ·),
            -((Finsupp.single (insert i (S.erase l), l)
                ((-1 : K) ^ (S.card - 1) * (q - q⁻¹) *
                  (-q) ^ (S.filter fun s ↦ i < s ∧ s < l).card)).sum fun tl d ↦
              d • (leftInsertCol q a tl.1).sum fun T e ↦
                e • Finsupp.single (T, tl.2) (1 : K))) =
          ∑ l ∈ S.filter (i < ·),
            Finsupp.single (insert i ((insert a S).erase l), l)
              ((-1 : K) ^ (S.card + 1 - 1) * (q - q⁻¹) *
                (-q) ^ ((insert a S).filter fun s ↦ i < s ∧ s < l).card) := by
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlS : l ∈ S := (Finset.mem_filter.mp hl).1
        have hne_la : l ≠ a := ne_of_lt (hmax l hlS)
        have hmax_er : ∀ x ∈ insert i (S.erase l), x < a := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hlt
          · exact hmax x (Finset.mem_of_mem_erase hx')
        rw [Finsupp.sum_single_index (by simp), hins_gt _ hmax_er,
          Finsupp.sum_single_index (by simp), one_smul, Finsupp.smul_single, smul_eq_mul,
          mul_one, ← Finsupp.single_neg]
        have hins_eq : insert a (insert i (S.erase l)) = insert i ((insert a S).erase l) := by
          ext x; simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | ⟨hxl, hxS⟩)
            · exact Or.inr ⟨hne_la.symm, Or.inl rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxl, Or.inr hxS⟩
          · rintro (rfl | ⟨hxl, rfl | hxS⟩)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨hxl, hxS⟩)
        have hfl : (insert a S).filter (fun s ↦ i < s ∧ s < l) =
            S.filter (fun s ↦ i < s ∧ s < l) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hx, h1, h2⟩
            · exact (lt_asymm (hmax l hlS) h2).elim
            · exact ⟨hx, h1, h2⟩
          · rintro ⟨hx, h1, h2⟩; exact ⟨Or.inr hx, h1, h2⟩
        have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨l, hlS⟩
        have hpow : (-1 : K) ^ S.card = -((-1 : K) ^ (S.card - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
          ring
        rw [hins_eq, hfl, Nat.add_sub_cancel]
        congr 1; rw [hpow]; ring
      rw [ht0, htsum, ← hta]
      abel
  · simp only [stepInsCross, sigmaBZPair_eq]
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_single_index (by simp),
      hcross_gt i hmax, Finsupp.sum_smul_index' (by simp), Finsupp.sum_single_index (by simp),
      hins_gt S hmax, Finsupp.sum_single_index (by simp), crossCol_eq]
    simp only [Finset.mem_insert_self, ↓reduceIte, add_zero, hcard, one_smul, smul_eq_mul, mul_one,
      Finsupp.smul_single]
    congr 1; rw [pow_succ]; ring
  · have hmax_i : ∀ x ∈ insert a S, x < i := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hgt
      · exact lt_trans (hmax x hx') hgt
    have hi_not : i ∉ insert a S := fun h ↦ lt_irrefl i (hmax_i i h)
    have hfilt : (insert a S).filter (i < ·) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hmax_i x hx))
    simp only [stepInsCross, sigmaBZPair_gt q hgt]
    rw [Finsupp.sum_neg_index (by simp), Finsupp.sum_single_index (by simp),
      hcross_gt i (fun x hx ↦ lt_trans (hmax x hx) hgt), Finsupp.sum_smul_index' (by simp),
      Finsupp.sum_single_index (by simp), hins_gt S hmax, Finsupp.sum_single_index (by simp),
      crossCol_eq]
    simp only [hi_not, ↓reduceIte, mul_one, hfilt, Finset.sum_empty, add_zero, hcard, one_smul,
      smul_eq_mul, Finsupp.smul_single]
    congr 1; rw [pow_succ]; ring

/-- Compatibility (L2): crossing `i` past an inserted column `leftInsertCol q a S` equals
braiding `(i, a)` via `sigmaBZ`, crossing the second leg past `S`, and inserting the first leg. -/
theorem crossCol_leftInsertCol (q : K) (hq0 : q ≠ 0) {n : ℕ}
    (i a : Fin n) (S : Finset (Fin n)) :
    (leftInsertCol q a S).sum (fun T c ↦ c • crossCol q i T) = stepInsCross q i a S := by
  induction hn : S.card using Nat.strongRecOn generalizing S i a with
  | ind k ih =>
    by_cases hE : S = ∅
    · subst hE
      have hmax : ∀ x ∈ (∅ : Finset (Fin n)), x < a := by simp
      simpa [leftInsertCol_eq] using crossCol_insert_max q i a hmax
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      let b := S.max' hne
      let S' := S.erase b
      have hbS : b ∈ S := Finset.max'_mem S hne
      have hbnot : b ∉ S' := Finset.notMem_erase b S
      have hmax : ∀ x ∈ S', x < b := fun x hx ↦
        lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      have hS_eq : S = insert b S' := (Finset.insert_erase hbS).symm
      have hcard' : S'.card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem hbS
      have hih : ∀ i' a', (leftInsertCol q a' S').sum (fun T c ↦ c • crossCol q i' T) =
          stepInsCross q i' a' S' := fun i' a' ↦ ih S'.card hcard' i' a' S' rfl
      have hkill_y : ∀ (y : (Fin n × Fin n) →₀ K), sigmaBZ q y = (-q⁻¹) • y →
          y.sum (fun ab c ↦ c • (leftInsertCol q ab.2 S').sum fun T d ↦
            d • stepInsCross q i ab.1 T) = 0 := by
        intro y hy
        have hexp : ∀ (a₁ b₁ : Fin n),
            (leftInsertCol q b₁ S').sum (fun T d ↦ d • stepInsCross q i a₁ T) =
            (sigmaBZ23 q (sigmaBZ12 q (Finsupp.single (i, a₁, b₁) (1 : K)))).sum fun t c ↦
              c • (crossCol q t.2.2 S').sum fun tl d ↦
                d • (leftInsertColLin q t.1
                  (leftInsertColLin q t.2.1 (Finsupp.single tl.1 (1 : K)))).sum
                  fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K) := by
          intro a₁ b₁
          let Φ : ((Fin n × Fin n × Fin n) →₀ K) →ₗ[K] ((Finset (Fin n) × Fin n) →₀ K) :=
            Finsupp.lsum K fun t ↦ LinearMap.toSpanSingleton K _ <|
              (crossCol q t.2.2 S').sum fun tl d ↦
                d • (leftInsertColLin q t.1
                  (leftInsertColLin q t.2.1 (Finsupp.single tl.1 (1 : K)))).sum
                  fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K)
          change (leftInsertCol q b₁ S').sum (fun T d ↦ d • stepInsCross q i a₁ T) =
            Φ (sigmaBZ23 q (sigmaBZ12 q (Finsupp.single (i, a₁, b₁) (1 : K))))
          let Ψ : Fin n → ((Finset (Fin n) × Fin n) →₀ K) →ₗ[K] ((Finset (Fin n) × Fin n) →₀ K) :=
            fun u ↦ Finsupp.lsum K fun tl ↦ LinearMap.toSpanSingleton K _ <|
              (leftInsertCol q u tl.1).sum fun U e ↦ e • Finsupp.single (U, tl.2) (1 : K)
          have hlhs : (leftInsertCol q b₁ S').sum (fun T d ↦ d • stepInsCross q i a₁ T) =
              (sigmaBZPair q i a₁).sum fun p c ↦
                c • Ψ p.1 (stepInsCross q p.2 b₁ S') := by
            have h1 : ∀ T, stepInsCross q i a₁ T =
                (sigmaBZPair q i a₁).sum fun p c ↦ c • Ψ p.1 (crossCol q p.2 T) := fun T ↦ by
              simp only [stepInsCross]
              refine Finsupp.sum_congr fun p _ ↦ ?_
              exact congrArg (fun v ↦ (sigmaBZPair q i a₁) p • v)
                (finsupp_lsum_toSpan _ (crossCol q p.2 T)).symm
            simp_rw [h1, Finsupp.smul_sum]
            rw [Finsupp.sum_comm]
            refine Finsupp.sum_congr fun p _ ↦ ?_
            rw [← hih p.2 b₁, map_finsuppSum, Finsupp.smul_sum]
            refine Finsupp.sum_congr fun T _ ↦ ?_
            rw [map_smul, smul_comm]
          rw [hlhs]
          have hphi12 : Φ (sigmaBZ23 q (sigmaBZ12 q (Finsupp.single (i, a₁, b₁) (1 : K)))) =
              (sigmaBZPair q i a₁).sum fun p c ↦
                c • Φ (sigmaBZ23 q (Finsupp.single (p.1, p.2, b₁) (1 : K))) := by
            simp only [sigmaBZ12, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
            rw [map_finsuppSum, map_finsuppSum]
            refine Finsupp.sum_congr fun p _ ↦ ?_
            rw [map_smul, map_smul]
          rw [hphi12]
          refine Finsupp.sum_congr fun p _ ↦ ?_
          congr 1
          have hphi23 : Φ (sigmaBZ23 q (Finsupp.single (p.1, p.2, b₁) (1 : K))) =
              (sigmaBZPair q p.2 b₁).sum fun qr c ↦
                c • (crossCol q qr.2 S').sum fun tl d ↦
                  d • (leftInsertColLin q p.1 (leftInsertCol q qr.1 tl.1)).sum fun U e ↦
                    e • Finsupp.single (U, tl.2) (1 : K) := by
            simp only [sigmaBZ23, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
            rw [map_finsuppSum]
            refine Finsupp.sum_congr fun qr _ ↦ ?_
            rw [map_smul]
            simp only [Φ, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
              leftInsertColLin_single]
          rw [hphi23]
          simp only [stepInsCross]
          rw [map_finsuppSum]
          refine Finsupp.sum_congr fun qr _ ↦ ?_
          rw [map_smul]
          congr 1
          rw [map_finsuppSum]
          refine Finsupp.sum_congr fun tl _ ↦ ?_
          rw [map_smul]
          congr 1
          rw [map_finsuppSum]
          have hlsum_eq : leftInsertColLin q p.1 (leftInsertCol q qr.1 tl.1) =
              (leftInsertCol q qr.1 tl.1).sum fun U e ↦ e • leftInsertCol q p.1 U :=
            finsupp_lsum_toSpan _ (leftInsertCol q qr.1 tl.1)
          rw [hlsum_eq, Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
          refine Finsupp.sum_congr fun U _ ↦ ?_
          rw [map_smul, finsupp_sum_smul]
          simp [Ψ]
        simp_rw [hexp]
        let Φ : ((Fin n × Fin n × Fin n) →₀ K) →ₗ[K] ((Finset (Fin n) × Fin n) →₀ K) :=
          Finsupp.lsum K fun t ↦ LinearMap.toSpanSingleton K _ <|
            (crossCol q t.2.2 S').sum fun tl d ↦
              d • (leftInsertColLin q t.1
                (leftInsertColLin q t.2.1 (Finsupp.single tl.1 (1 : K)))).sum
                fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K)
        let Y : (Fin n × Fin n × Fin n) →₀ K :=
          y.sum fun ab c ↦ c • Finsupp.single (i, ab.1, ab.2) (1 : K)
        let Z : (Fin n × Fin n × Fin n) →₀ K := sigmaBZ23 q (sigmaBZ12 q Y)
        have hLHS_eq : (y.sum fun ab c ↦
            c • (sigmaBZ23 q (sigmaBZ12 q (Finsupp.single (i, ab.1, ab.2) (1 : K)))).sum fun t e ↦
              e • (crossCol q t.2.2 S').sum fun tl d ↦
                d • (leftInsertColLin q t.1
                  (leftInsertColLin q t.2.1 (Finsupp.single tl.1 (1 : K)))).sum
                  fun T f ↦ f • Finsupp.single (T, tl.2) (1 : K)) = Φ Z := by
          simp only [Z, Y, map_finsuppSum, map_smul]
          refine Finsupp.sum_congr fun ab _ ↦ ?_
          exact congrArg (fun v ↦ y ab • v) (finsupp_lsum_toSpan _ _).symm
        rw [hLHS_eq]
        have h23Y : sigmaBZ23 q Y = (-q⁻¹) • Y := by
          let emb : ((Fin n × Fin n) →₀ K) →ₗ[K] ((Fin n × Fin n × Fin n) →₀ K) :=
            Finsupp.lsum K fun ab ↦
              LinearMap.toSpanSingleton K _ (Finsupp.single (i, ab.1, ab.2) (1 : K))
          have hY_emb : Y = emb y := (finsupp_lsum_toSpan _ y).symm
          have hcomm : sigmaBZ23 q ∘ₗ emb = emb ∘ₗ sigmaBZ q := by
            ext ⟨a₁, b₁⟩ t
            simp [emb, sigmaBZ23, sigmaBZ, LinearMap.toSpanSingleton_apply]
          rw [hY_emb]
          have h1 := LinearMap.congr_fun hcomm y
          simp only [LinearMap.comp_apply] at h1
          rw [h1, hy, map_smul]
        have h12Z : sigmaBZ12 q Z = (-q⁻¹) • Z := by
          have hybe := LinearMap.congr_fun (sigmaBZ_ybe q hq0) Y
          simp only [LinearMap.comp_apply] at hybe
          change sigmaBZ12 q (sigmaBZ23 q (sigmaBZ12 q Y)) =
            (-q⁻¹) • sigmaBZ23 q (sigmaBZ12 q Y)
          rw [hybe, h23Y, map_smul, map_smul]
        let slice : Fin n → (Fin n × Fin n) →₀ K := fun w ↦
          Z.sum fun t c ↦ if t.2.2 = w then Finsupp.single (t.1, t.2.1) c else 0
        have hslice_eig : ∀ w : Fin n, sigmaBZ q (slice w) = (-q⁻¹) • slice w := by
          intro w
          let proj : ((Fin n × Fin n × Fin n) →₀ K) →ₗ[K] ((Fin n × Fin n) →₀ K) :=
            Finsupp.lsum K fun t ↦ LinearMap.toSpanSingleton K _ <|
              if t.2.2 = w then Finsupp.single (t.1, t.2.1) (1 : K) else 0
          have hsw : slice w = proj Z := by
            simp only [slice, proj, Finsupp.lsum_apply]
            refine Finsupp.sum_congr fun t _ ↦ ?_
            split_ifs <;> simp [Finsupp.smul_single]
          have hcomm : sigmaBZ q ∘ₗ proj = proj ∘ₗ sigmaBZ12 q := by
            ext ⟨a₁, b₁, c₁⟩ p
            simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, proj, Finsupp.lsum_single,
              LinearMap.toSpanSingleton_apply, one_smul]
            by_cases hc : c₁ = w
            · subst hc
              simp only [↓reduceIte, sigmaBZ_single, one_smul, sigmaBZ12, Finsupp.lsum_single,
                LinearMap.toSpanSingleton_apply]
              rw [map_finsuppSum]
              simp [Finsupp.lsum_single, Finsupp.smul_single]
            · simp only [hc, ↓reduceIte, map_zero, sigmaBZ12, Finsupp.lsum_single,
                LinearMap.toSpanSingleton_apply, one_smul]
              rw [map_finsuppSum]
              simp [hc]
          rw [hsw]
          have h1 := LinearMap.congr_fun hcomm Z
          simp only [LinearMap.comp_apply] at h1
          rw [h1, h12Z, map_smul]
        have hZ_decomp : Φ Z = ∑ w : Fin n,
            (crossCol q w S').sum fun tl d ↦
              d • ((slice w).sum fun ab c ↦
                c • leftInsertColLin q ab.1
                  (leftInsertColLin q ab.2 (Finsupp.single tl.1 (1 : K)))).sum
                  fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K) := by
          have hPhiZ : Φ Z = Z.sum fun t c ↦ c • (crossCol q t.2.2 S').sum fun tl d ↦
              d • (leftInsertColLin q t.1
                (leftInsertColLin q t.2.1 (Finsupp.single tl.1 (1 : K)))).sum
                fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K) := finsupp_lsum_toSpan _ Z
          rw [hPhiZ]
          have h1 : ∀ w : Fin n,
              (crossCol q w S').sum (fun tl d ↦
                d • ((slice w).sum fun ab c ↦
                  c • leftInsertColLin q ab.1
                    (leftInsertColLin q ab.2 (Finsupp.single tl.1 (1 : K)))).sum
                    fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K)) =
              Z.sum fun t c ↦ if t.2.2 = w then
                c • (crossCol q t.2.2 S').sum fun tl d ↦
                  d • (leftInsertColLin q t.1
                    (leftInsertColLin q t.2.1 (Finsupp.single tl.1 (1 : K)))).sum
                    fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K)
              else 0 := fun w ↦ by
            have hlin : ∀ (tl : Finset (Fin n) × Fin n),
                ((slice w).sum fun ab c ↦
                  c • leftInsertColLin q ab.1
                    (leftInsertColLin q ab.2 (Finsupp.single tl.1 (1 : K)))).sum
                    (fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K)) =
                Z.sum fun t c ↦ if t.2.2 = w then
                  c • (leftInsertColLin q t.1
                    (leftInsertColLin q t.2.1 (Finsupp.single tl.1 (1 : K)))).sum
                    fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K)
                else 0 := fun tl ↦ by
              let Ltl : (Finset (Fin n) →₀ K) →ₗ[K] (Finset (Fin n) × Fin n) →₀ K :=
                Finsupp.lsum K fun T ↦
                  LinearMap.toSpanSingleton K _ (Finsupp.single (T, tl.2) (1 : K))
              rw [← finsupp_lsum_toSpan _ _, map_finsuppSum]
              simp only [slice]
              rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ by rw [add_smul, map_add])]
              refine Finsupp.sum_congr fun t _ ↦ ?_
              split_ifs with htw
              · rw [Finsupp.sum_single_index (by simp), map_smul]
                exact congrArg (fun v ↦ Z t • v) (finsupp_lsum_toSpan _ _)
              · simp
            simp_rw [hlin, Finsupp.smul_sum]
            rw [Finsupp.sum_comm]
            refine Finsupp.sum_congr fun t _ ↦ ?_
            split_ifs with htw
            · subst htw
              refine Finsupp.sum_congr fun tl _ ↦ ?_
              rw [Finsupp.smul_sum]
              refine Finsupp.sum_congr fun T _ ↦ ?_
              exact smul_comm _ _ _
            · simp
          simp_rw [h1]
          simp only [Finsupp.sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp
        rw [hZ_decomp]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun tl _ ↦ ?_
        rw [leftInsertCol2_of_sigma q hq0 (slice w) (hslice_eig w) (Finsupp.single tl.1 (1 : K))]
        simp
      rcases lt_trichotomy a b with hab | rfl | hab
      · have hleft : leftInsertCol q a S =
            (-q) • (leftInsertCol q a S').sum fun T c ↦
              c • Finsupp.single (insert b T) (1 : K) := by
          rw [hS_eq]
          have h1 := LinearMap.congr_fun (leftInsertColLin_lt q hab) (Finsupp.single S' 1)
          simp only [LinearMap.comp_apply, leftInsertColLin_single, one_smul,
            LinearMap.smul_apply] at h1
          have hins_b : leftInsertCol q b S' = Finsupp.single (insert b S') (1 : K) := by
            have hfilt : S'.filter (b < ·) = ∅ := by
              rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hmax x hx))
            simp [leftInsertCol_eq, hbnot, hfilt]
          rw [hins_b, leftInsertColLin_single, one_smul] at h1
          rw [h1]
          congr 1
          simp only [leftInsertColLin, Finsupp.lsum_apply]
          refine Finsupp.sum_congr fun T hT ↦ ?_
          have hmaxT : ∀ x ∈ T, x < b := by
            have hT' : a ∉ S' ∧ T = insert a S' := by
              simp only [leftInsertCol_eq] at hT
              by_cases ha : a ∈ S'
              · simp [ha] at hT
              · simp only [ha, ↓reduceIte, Finsupp.mem_support_iff] at hT
                exact ⟨ha, by by_contra hne; exact hT (Finsupp.single_eq_of_ne hne)⟩
            rw [hT'.2]; intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hab
            · exact hmax x hx'
          have hfilt : T.filter (b < ·) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hmaxT x hx))
          have hbT : b ∉ T := fun h ↦ lt_irrefl b (hmaxT b h)
          simp [leftInsertCol_eq, hbT, hfilt]
        have hy_eig :
            sigmaBZ q (Finsupp.single (a, b) (1 : K) + q • Finsupp.single (b, a) (1 : K)) =
            (-q⁻¹) • (Finsupp.single (a, b) (1 : K) + q • Finsupp.single (b, a) (1 : K)) := by
          simp only [map_add, map_smul, sigmaBZ_single, one_smul, sigmaBZPair_lt q hab,
            sigmaBZPair_gt q hab, smul_add, smul_neg, smul_smul]
          ext p
          simp only [Finsupp.coe_add, Finsupp.coe_neg, Finsupp.coe_smul, Pi.add_apply,
            Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          field_simp [hq0]; ring
        have hkill := hkill_y _ hy_eig
        rw [Finsupp.sum_add_index' (by simp) (fun _ _ _ ↦ add_smul _ _ _),
          Finsupp.sum_single_index (by simp),
          finsupp_sum_smul, Finsupp.sum_single_index (by simp)] at hkill
        have hins_b : leftInsertCol q b S' = Finsupp.single S (1 : K) := by
          have hfilt : S'.filter (b < ·) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hmax x hx))
          rw [hS_eq]; simp [leftInsertCol_eq, hbnot, hfilt]
        rw [hins_b, Finsupp.sum_single_index (by simp), one_smul, one_smul, one_smul] at hkill
        have hstep_eq : stepInsCross q i a S =
            (-q) • (leftInsertCol q a S').sum fun T d ↦ d • stepInsCross q i b T := by
          rw [neg_smul]
          exact eq_neg_of_add_eq_zero_left hkill
        rw [hleft, hstep_eq, finsupp_sum_smul]
        congr 1
        rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
        refine Finsupp.sum_congr fun T hT ↦ ?_
        rw [finsupp_sum_smul, Finsupp.sum_single_index (by simp), one_smul]
        have hmaxT : ∀ x ∈ T, x < b := by
          simp only [leftInsertCol_eq] at hT
          by_cases ha : a ∈ S'
          · simp [ha] at hT
          · simp only [ha, ↓reduceIte, Finsupp.mem_support_iff] at hT
            have hTeq : T = insert a S' := by
              by_contra hne; exact hT (Finsupp.single_eq_of_ne hne)
            rw [hTeq]; intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hab
            · exact hmax x hx'
        rw [crossCol_insert_max q i b hmaxT]
      · have hlhs : leftInsertCol q b S = 0 := by simp [leftInsertCol_eq, hbS]
        rw [hlhs, Finsupp.sum_zero_index]
        have hy_eig : sigmaBZ q (Finsupp.single (b, b) (1 : K)) =
            (-q⁻¹) • Finsupp.single (b, b) (1 : K) := by
          simp [sigmaBZPair_eq]
        have hkill := hkill_y _ hy_eig
        have hins_b : leftInsertCol q b S' = Finsupp.single S (1 : K) := by
          have hfilt : S'.filter (b < ·) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hmax x hx))
          rw [hS_eq]; simp [leftInsertCol_eq, hbnot, hfilt]
        simp only [Finsupp.sum_single_index, zero_smul, one_smul, hins_b] at hkill
        exact hkill.symm
      · have hmax_a : ∀ x ∈ S, x < a := fun x hx ↦ by
          rw [hS_eq] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hab
          · exact lt_trans (hmax x hx') hab
        have hins_a : leftInsertCol q a S = Finsupp.single (insert a S) (1 : K) := by
          have haS : a ∉ S := fun h ↦ lt_irrefl a (hmax_a a h)
          have hfilt : S.filter (a < ·) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro x hx; exact not_lt.mpr (le_of_lt (hmax_a x hx))
          simp [leftInsertCol_eq, haS, hfilt]
        rw [hins_a, Finsupp.sum_single_index (by simp), one_smul]
        exact crossCol_insert_max q i a hmax_a

/-- Double-crossing operator on `(Fin n × Fin n)` past a single column `S`:
crosses the second leg `l` past `S` to `(S', l')`, then crosses the first leg `i` past `S'` to
`(S'', i')`, returning a formal linear combination of `(S'', (i', l'))`. -/
def crossCol2 (q : K) {n : ℕ} (i l : Fin n) (S : Finset (Fin n)) :
    (Finset (Fin n) × (Fin n × Fin n)) →₀ K :=
  (crossCol q l S).sum fun tl c ↦
    c • (crossCol q i tl.1).sum fun ui d ↦
      d • Finsupp.single (ui.1, (ui.2, tl.2)) (1 : K)

theorem crossCol2_eq (q : K) {n : ℕ} (i l : Fin n) (S : Finset (Fin n)) :
    crossCol2 q i l S =
      (crossCol q l S).sum fun tl c ↦
        c • (crossCol q i tl.1).sum fun ui d ↦
          d • Finsupp.single (ui.1, (ui.2, tl.2)) (1 : K) := by rfl

/-- Yang–Baxter equation (L3) for `crossCol`: crossing two generators past a column `S` commutes
with the signed Jimbo crossing `sigmaBZ`. -/
theorem crossCol_ybe (q : K) (hq0 : q ≠ 0) {n : ℕ}
    (i l : Fin n) (S : Finset (Fin n)) :
    (sigmaBZPair q i l).sum (fun ab c ↦ c • crossCol2 q ab.1 ab.2 S) =
      (crossCol2 q i l S).sum fun sp c ↦
        c • (sigmaBZPair q sp.2.1 sp.2.2).sum fun ab d ↦
          d • Finsupp.single (sp.1, ab) (1 : K) := by
  induction hn : S.card using Nat.strongRecOn generalizing S i l with
  | ind k ih =>
    by_cases hE : S = ∅
    · subst hE
      simp only [crossCol2, crossCol_eq, Finset.notMem_empty, ↓reduceIte, Finset.card_empty,
        pow_zero, mul_one, Finset.filter_empty, Finset.sum_empty, add_zero,
        Finsupp.sum_single_index, zero_smul, one_smul]
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE
      let a := S.max' hne
      let S' := S.erase a
      have haS : a ∈ S := Finset.max'_mem S hne
      have hanot : a ∉ S' := Finset.notMem_erase a S
      have hmax : ∀ x ∈ S', x < a := fun x hx ↦
        lt_of_le_of_ne (Finset.le_max' S x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
      have hS_eq : S = insert a S' := (Finset.insert_erase haS).symm
      have hcard' : S'.card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem haS
      have hstep : ∀ u v : Fin n, crossCol2 q u v (insert a S') =
          (sigmaBZ12 q (sigmaBZ23 q (Finsupp.single (u, v, a) (1 : K)))).sum fun t c ↦
            c • (crossCol2 q t.2.1 t.2.2 S').sum fun sp d ↦
              d • (leftInsertCol q t.1 sp.1).sum fun T e ↦
                e • Finsupp.single (T, sp.2) (1 : K) := by
        intro u v
        simp only [crossCol2, crossCol_insert_max q v a hmax, stepInsCross]
        rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
        have h12 : ∀ (p : Fin n × Fin n),
            ((crossCol q p.2 S').sum fun tl d ↦
              d • (leftInsertCol q p.1 tl.1).sum fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K)).sum
              (fun tl c ↦ c • (crossCol q u tl.1).sum fun ui d ↦
                d • Finsupp.single (ui.1, (ui.2, tl.2)) (1 : K)) =
            (sigmaBZPair q u p.1).sum fun qr c ↦
              c • (crossCol2 q qr.2 p.2 S').sum fun sp d ↦
                d • (leftInsertCol q qr.1 sp.1).sum fun T e ↦
                  e • Finsupp.single (T, sp.2) (1 : K) := by
          intro p
          rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
          have hinner : ∀ (tl : Finset (Fin n) × Fin n),
              ((leftInsertCol q p.1 tl.1).sum fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K)).sum
                (fun tl' c ↦ c • (crossCol q u tl'.1).sum fun ui d ↦
                  d • Finsupp.single (ui.1, (ui.2, tl'.2)) (1 : K)) =
              (sigmaBZPair q u p.1).sum fun qr c ↦
                c • (crossCol q qr.2 tl.1).sum fun ui d ↦
                  d • (leftInsertCol q qr.1 ui.1).sum fun T e ↦
                    e • Finsupp.single (T, (ui.2, tl.2)) (1 : K) := by
            intro tl
            rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
            have hcl : ((leftInsertCol q p.1 tl.1).sum fun T e ↦
                e • crossCol q u T) = stepInsCross q u p.1 tl.1 :=
              crossCol_leftInsertCol q hq0 u p.1 tl.1
            let L : ((Finset (Fin n) × Fin n) →₀ K) →ₗ[K]
                ((Finset (Fin n) × (Fin n × Fin n)) →₀ K) :=
              Finsupp.lsum K fun ui ↦ LinearMap.toSpanSingleton K _ <|
                Finsupp.single (ui.1, (ui.2, tl.2)) (1 : K)
            have hL1 : ((leftInsertCol q p.1 tl.1).sum fun T e ↦
                (e • Finsupp.single (T, tl.2) (1 : K)).sum fun tl' c ↦
                  c • (crossCol q u tl'.1).sum fun ui d ↦
                    d • Finsupp.single (ui.1, (ui.2, tl'.2)) (1 : K)) =
                L ((leftInsertCol q p.1 tl.1).sum fun T e ↦ e • crossCol q u T) := by
              rw [map_finsuppSum]
              refine Finsupp.sum_congr fun T _ ↦ ?_
              rw [finsupp_sum_smul, Finsupp.sum_single_index (by simp),
                one_smul, map_smul]
              exact congrArg (fun v ↦ (leftInsertCol q p.1 tl.1) T • v)
                (finsupp_lsum_toSpan _ (crossCol q u T)).symm
            rw [hL1, hcl]
            simp only [stepInsCross]
            rw [map_finsuppSum]
            refine Finsupp.sum_congr fun qr _ ↦ ?_
            rw [map_smul, map_finsuppSum]
            congr 1
            refine Finsupp.sum_congr fun ui _ ↦ ?_
            rw [map_smul, map_finsuppSum]
            congr 1
            refine Finsupp.sum_congr fun T _ ↦ ?_
            simp [L]
          have h2 : ((crossCol q p.2 S').sum fun tl d ↦
              (d • (leftInsertCol q p.1 tl.1).sum fun T e ↦
                e • Finsupp.single (T, tl.2) (1 : K)).sum
                fun tl' c ↦ c • (crossCol q u tl'.1).sum fun ui d' ↦
                  d' • Finsupp.single (ui.1, (ui.2, tl'.2)) (1 : K)) =
              (crossCol q p.2 S').sum fun tl d ↦
                d • (sigmaBZPair q u p.1).sum fun qr c ↦
                  c • (crossCol q qr.2 tl.1).sum fun ui e ↦
                    e • (leftInsertCol q qr.1 ui.1).sum fun T f ↦
                      f • Finsupp.single (T, (ui.2, tl.2)) (1 : K) := by
            refine Finsupp.sum_congr fun tl _ ↦ ?_
            rw [finsupp_sum_smul, hinner tl]
          rw [h2]
          simp_rw [Finsupp.smul_sum]
          rw [Finsupp.sum_comm]
          refine Finsupp.sum_congr fun qr _ ↦ ?_
          simp only [crossCol2]
          rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ by
            simp [add_smul, smul_add, Finsupp.sum_add])]
          refine Finsupp.sum_congr fun tl _ ↦ ?_
          rw [Finsupp.sum_smul_index' (by simp),
            Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ by
              simp only [smul_eq_mul, Finsupp.smul_single, mul_one]
              rw [← Finsupp.sum_add]
              refine Finsupp.sum_congr fun _ _ ↦ ?_
              rw [← Finsupp.single_add]; congr 1; ring)]
          refine Finsupp.sum_congr fun ui _ ↦ ?_
          rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_single_index (by simp)]
          refine Finsupp.sum_congr fun T _ ↦ ?_
          simp only [smul_eq_mul, mul_one, smul_smul]
          congr 1; ring
        have htot : ((sigmaBZPair q v a).sum fun p c ↦
            (c • (crossCol q p.2 S').sum fun tl d ↦
              d • (leftInsertCol q p.1 tl.1).sum fun T e ↦ e • Finsupp.single (T, tl.2) (1 : K)).sum
              fun tl c' ↦ c' • (crossCol q u tl.1).sum fun ui d ↦
                d • Finsupp.single (ui.1, (ui.2, tl.2)) (1 : K)) =
            (sigmaBZPair q v a).sum fun p c ↦
              c • (sigmaBZPair q u p.1).sum fun qr d ↦
                d • (crossCol2 q qr.2 p.2 S').sum fun sp e ↦
                  e • (leftInsertCol q qr.1 sp.1).sum fun T f ↦
                    f • Finsupp.single (T, sp.2) (1 : K) := by
          refine Finsupp.sum_congr fun p _ ↦ ?_
          rw [finsupp_sum_smul, h12 p]
        rw [htot]
        let Φ : ((Fin n × Fin n × Fin n) →₀ K) →ₗ[K]
            ((Finset (Fin n) × (Fin n × Fin n)) →₀ K) :=
          Finsupp.lsum K fun t ↦ LinearMap.toSpanSingleton K _ <|
            (crossCol2 q t.2.1 t.2.2 S').sum fun sp d ↦
              d • (leftInsertCol q t.1 sp.1).sum fun T e ↦
                e • Finsupp.single (T, sp.2) (1 : K)
        change _ = Φ (sigmaBZ12 q (sigmaBZ23 q (Finsupp.single (u, v, a) (1 : K))))
        simp only [sigmaBZ23, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
        rw [map_finsuppSum, map_finsuppSum]
        refine Finsupp.sum_congr fun p _ ↦ ?_
        rw [map_smul, map_smul]
        congr 1
        simp only [sigmaBZ12, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
        rw [map_finsuppSum]
        refine Finsupp.sum_congr fun qr _ ↦ ?_
        rw [map_smul]
        simp [Φ]
      rw [hS_eq]
      let Φ : ((Fin n × Fin n × Fin n) →₀ K) →ₗ[K]
          ((Finset (Fin n) × (Fin n × Fin n)) →₀ K) :=
        Finsupp.lsum K fun t ↦ LinearMap.toSpanSingleton K _ <|
          (crossCol2 q t.2.1 t.2.2 S').sum fun sp d ↦
            d • (leftInsertCol q t.1 sp.1).sum fun T e ↦
              e • Finsupp.single (T, sp.2) (1 : K)
      let Ψ : ((Finset (Fin n) × (Fin n × Fin n)) →₀ K) →ₗ[K]
          ((Finset (Fin n) × (Fin n × Fin n)) →₀ K) :=
        Finsupp.lsum K fun sp ↦ LinearMap.toSpanSingleton K _ <|
          (sigmaBZPair q sp.2.1 sp.2.2).sum fun ab d ↦
            d • Finsupp.single (sp.1, ab) (1 : K)
      have hLHS : (sigmaBZPair q i l).sum (fun ab c ↦ c • crossCol2 q ab.1 ab.2 (insert a S')) =
          Φ (sigmaBZ12 q (sigmaBZ23 q (sigmaBZ12 q (Finsupp.single (i, l, a) (1 : K))))) := by
        simp_rw [hstep]
        simp only [sigmaBZ12, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
        rw [map_finsuppSum, map_finsuppSum, map_finsuppSum]
        refine Finsupp.sum_congr fun ab _ ↦ ?_
        rw [map_smul, map_smul, map_smul]
        exact congrArg (fun v ↦ (sigmaBZPair q i l) ab • v) (finsupp_lsum_toSpan _ _).symm
      have hRHS : (crossCol2 q i l (insert a S')).sum (fun sp c ↦
            c • (sigmaBZPair q sp.2.1 sp.2.2).sum fun ab d ↦
              d • Finsupp.single (sp.1, ab) (1 : K)) =
          Ψ (Φ (sigmaBZ12 q (sigmaBZ23 q (Finsupp.single (i, l, a) (1 : K))))) := by
        rw [hstep, finsupp_lsum_toSpan (f :=
          sigmaBZ12 q (sigmaBZ23 q (Finsupp.single (i, l, a) (1 : K))))]
        exact (finsupp_lsum_toSpan _ _).symm
      have hcomm : Ψ ∘ₗ Φ = Φ ∘ₗ sigmaBZ23 q := by
        refine Finsupp.lhom_ext' fun ⟨t1, t2, t3⟩ ↦ LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
        have hΨΦ : Ψ (Φ (Finsupp.single (t1, t2, t3) (1 : K))) =
            (crossCol2 q t2 t3 S').sum fun sp d ↦
              d • (leftInsertCol q t1 sp.1).sum fun T e ↦
                e • (sigmaBZPair q sp.2.1 sp.2.2).sum fun ab f ↦
                  f • Finsupp.single (T, ab) (1 : K) := by
          simp only [Φ, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
          rw [map_finsuppSum]
          refine Finsupp.sum_congr fun sp _ ↦ ?_
          rw [map_smul, map_finsuppSum]
          congr 1
          refine Finsupp.sum_congr fun T _ ↦ ?_
          rw [map_smul]
          simp [Ψ]
        have hΦ23 : Φ (sigmaBZ23 q (Finsupp.single (t1, t2, t3) (1 : K))) =
            ((sigmaBZPair q t2 t3).sum fun ab c ↦ c • crossCol2 q ab.1 ab.2 S').sum fun sp d ↦
              d • (leftInsertCol q t1 sp.1).sum fun T e ↦ e • Finsupp.single (T, sp.2) (1 : K) := by
          simp only [sigmaBZ23, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
          rw [map_finsuppSum]
          rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
          refine Finsupp.sum_congr fun ab _ ↦ ?_
          rw [map_smul, finsupp_sum_smul]
          simp [Φ]
        rw [hΨΦ, hΦ23, ih S'.card hcard' t2 t3 S' rfl]
        rw [Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
        refine Finsupp.sum_congr fun sp _ ↦ ?_
        rw [finsupp_sum_smul,
          Finsupp.sum_sum_index (by simp) (fun _ _ _ ↦ add_smul _ _ _)]
        congr 1
        simp_rw [Finsupp.smul_sum]
        rw [Finsupp.sum_comm]
        refine Finsupp.sum_congr fun ab _ ↦ ?_
        rw [Finsupp.sum_smul_index' (by simp), Finsupp.sum_single_index (by simp)]
        refine Finsupp.sum_congr fun T _ ↦ ?_
        simp only [smul_eq_mul, mul_one]
        exact smul_comm _ _ _
      have hcomm_ap := LinearMap.congr_fun hcomm
        (sigmaBZ12 q (sigmaBZ23 q (Finsupp.single (i, l, a) (1 : K))))
      simp only [LinearMap.comp_apply] at hcomm_ap
      have hybe := LinearMap.congr_fun (sigmaBZ_ybe q hq0) (Finsupp.single (i, l, a) (1 : K))
      simp only [LinearMap.comp_apply] at hybe
      rw [hLHS, hRHS, hcomm_ap, ← hybe]


end SigmaBZ

end Papers.arxiv_1210_6437

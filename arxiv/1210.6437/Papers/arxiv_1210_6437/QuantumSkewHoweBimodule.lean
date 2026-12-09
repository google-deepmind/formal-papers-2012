/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.QuantumSkewHoweDual

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Ring

/-!
# Quantum Skew Howe Bimodule Decomposition and Double Centralizer (Theorem 4.2(2)–(3))

Formalizes parts (2) and (3) of Theorem 4.2 (`th:qSkewHowe`) of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`), proved unconditionally under standard
Lean axioms for every characteristic-zero field `K` and transcendental parameter `u : Kˣ`:

1. **Simultaneous highest-weight vectors (`skewHoweHWVec`)**: explicit non-zero simultaneous
   `(gl_m, gl_n)` highest-weight vectors of weight `(μ, μ^t)` in `QExtNMDeg K n m K_deg`.
2. **Central-idempotent localization (`centralIdemp_apply_hwVec`)**: proves every highest-weight
   vector of weight `μ` is annihilated by central idempotents `c_λ` (`λ ≠ μ`) and fixed by `c_μ`.
3. **Squeeze 4 (`exists_quantumSkewHowe_bimodule_equiv`, `quantumSkewHoweDoubleCentralizerA`)**:
   proves the `(A, B)`-equivariant decomposition
   `QExtNMDeg K n m K_deg ≃ₗ[K] ⨁ μ, V_m(μ) ⊗_K V_n(μ^t)` (**Theorem 4.2(3)**) and the
   split-semisimple double centralizer theorem (**Theorem 4.2(2)**).
-/

public noncomputable section

open scoped BigOperators DirectSum TensorProduct
open Finset TauCeti PaperLib.DrinfeldJimbo.TypeA

namespace Papers.arxiv_1210_6437

universe u

section Squeeze4

open DotAlgRing

/-! ### 1. Simultaneous Highest-Weight Vectors `skewHoweHWVec μ` -/

/-- The initial-segment column tuple `S_j = {0, 1, ..., μ_j - 1}` for a dominant `n`-bounded
weight `μ` of total sum `K_deg`. -/
def skewHoweHWTuple {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    {S : Fin m → Finset (Fin n) // (∑ j : Fin m, (S j).card) = K_deg} :=
  ⟨fun j ↦ Finset.univ.filter fun i : Fin n ↦ (i.1 : ℤ) < μ.1 j, by
    have hμ := mem_nBoundedSumFinset.mp (Finset.mem_filter.mp μ.2).1
    have hcard : ∀ j : Fin m,
        (Finset.univ.filter fun i : Fin n ↦ (i.1 : ℤ) < μ.1 j).card = (μ.1 j).toNat := fun j ↦ by
      have h0 : 0 ≤ μ.1 j := (hμ.1 j).1
      have hn : μ.1 j ≤ n := (hμ.1 j).2
      have hbij : (Finset.univ.filter fun i : Fin n ↦ (i.1 : ℤ) < μ.1 j).card =
          (Finset.range (μ.1 j).toNat).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_range]; omega
        · rw [Finset.mem_range] at hk
          exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
      rw [hbij, Finset.card_range]
    have hsum : (∑ j : Fin m,
        ((Finset.univ.filter fun i : Fin n ↦ (i.1 : ℤ) < μ.1 j).card : ℤ)) = (K_deg : ℤ) := by
      rw [← hμ.2, weightSum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hcard j, Int.toNat_of_nonneg (hμ.1 j).1]
    rw [← Nat.cast_sum] at hsum
    exact Int.ofNat.inj hsum⟩

/-- Explicit simultaneous highest-weight basis vector `v_μ` in `QExtNMDeg K n m K_deg`. -/
def skewHoweHWVec (K : Type u) [Field K] {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    QExtNMDeg K n m K_deg :=
  Finsupp.single (skewHoweHWTuple μ) 1

theorem skewHoweHWVec_ne_zero (K : Type u) [Field K] {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    skewHoweHWVec K μ ≠ 0 :=
  Finsupp.single_ne_zero.mpr one_ne_zero

theorem qExtNMDegDotAlgRep_idemp_hwVec {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    qExtNMDegDotAlgRep hq n m K_deg
        (DotAlgRing.idemp u ⟨μ.1, (Finset.mem_filter.mp μ.2).1⟩)
        (skewHoweHWVec K μ) =
      skewHoweHWVec K μ := by
  simp only [qExtNMDegDotAlgRep_idemp, skewHoweHWVec, qExtNMWeightProj_single]
  have hw : (fun j : Fin m ↦ (((skewHoweHWTuple μ).1 j).card : ℤ)) = μ.1 := by
    funext j
    have hμ := mem_nBoundedSumFinset.mp (Finset.mem_filter.mp μ.2).1
    have h0 : 0 ≤ μ.1 j := (hμ.1 j).1
    have hn : μ.1 j ≤ n := (hμ.1 j).2
    have hbij : ((skewHoweHWTuple μ).1 j).card = (Finset.range (μ.1 j).toNat).card := by
      refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
        (fun k hk ↦ ?_)
      · simp only [skewHoweHWTuple, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_range]; omega
      · rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp [skewHoweHWTuple]; omega, rfl⟩
    rw [hbij, Finset.card_range, Int.toNat_of_nonneg h0]
  simp [hw]

theorem qExtNMDegDotAlgRep_genE_hwVec {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) (p : Fin (m - 1)) :
    qExtNMDegDotAlgRep hq n m K_deg (DotAlgRing.genE u p) (skewHoweHWVec K μ) = 0 := by
  simp only [qExtNMDegDotAlgRep_genE, skewHoweHWVec, qExtNMLadderE_single]
  rw [Finset.sum_eq_zero, smul_zero]
  intro r _
  have hr1 : (r.1.1 : ℤ) < μ.1 ⟨p.1 + 1, by omega⟩ := by
    have := r.2
    simp only [skewHoweHWTuple, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hdom : μ.1 ⟨p.1 + 1, by omega⟩ ≤ μ.1 ⟨p.1, by omega⟩ := (Finset.mem_filter.mp μ.2).2 p
  have hr0 : r.1 ∈ (skewHoweHWTuple μ).1 ⟨p.1, by omega⟩ := by
    simp only [skewHoweHWTuple, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  simp [hr0]

private lemma finset_union_val_of_disjoint {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : Disjoint s t) : (s ∪ t).val = s.val + t.val := by
  rw [← Finset.disjUnion_eq_union s t h]; rfl

private lemma bzDualE_bzCol_initial {K : Type u} [Field K] (q : K) (hq0 : q ≠ 0) {n m : ℕ}
    (i : Fin (n - 1)) (k : ℕ) (j : Fin m) :
    bzDualE q hq0 i (bzCol (K := K) q (Finset.univ.filter fun a : Fin n ↦ a.1 < k) j) = 0 := by
  let S : Finset (Fin n) := Finset.univ.filter fun a : Fin n ↦ a.1 < k
  have hS_desc : ∀ (L : List (Fin n)),
      (∀ x ∈ L, x.1 ≠ i.1 + 1) →
      bzDualE q hq0 i ((L.map fun a ↦ bzGen (K := K) q a j).prod) = 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.prod_cons, bzDualE_mul]
      have ha : a ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ hL a List.mem_cons_self (congrArg Fin.val h)
      simp only [bzDualE_bzGen, ha, ↓reduceIte, zero_mul, zero_add]
      rw [ih (fun x hx ↦ hL x (List.mem_cons_of_mem a hx)), mul_zero]
  by_cases hik : i.1 + 1 < k
  · let a0 : Fin n := ⟨i.1, by omega⟩
    let a1 : Fin n := ⟨i.1 + 1, by omega⟩
    let high : Finset (Fin n) := S.filter fun a ↦ i.1 + 1 < a.1
    let low : Finset (Fin n) := S.filter fun a ↦ a.1 < i.1
    have hsort : S.sort (· ≥ ·) =
        high.sort (· ≥ ·) ++ [a1, a0] ++ low.sort (· ≥ ·) := by
      have hperm : List.Perm (S.sort (· ≥ ·))
          (high.sort (· ≥ ·) ++ [a1, a0] ++ low.sort (· ≥ ·)) := by
        rw [← Multiset.coe_eq_coe]
        change (S.sort (· ≥ ·) : Multiset (Fin n)) =
          (high.sort (· ≥ ·) : Multiset (Fin n)) + ({a1, a0} : Multiset (Fin n)) +
            (low.sort (· ≥ ·) : Multiset (Fin n))
        rw [Finset.sort_eq, Finset.sort_eq, Finset.sort_eq]
        have hdisj1 : Disjoint high ({a1, a0} : Finset (Fin n)) := by
          rw [Finset.disjoint_left]; intro x hx
          simp only [high, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rintro (rfl | rfl)
          · have : (a1 : ℕ) = i.1 + 1 := rfl; omega
          · have : (a0 : ℕ) = i.1 := rfl; omega
        have hdisj2 : Disjoint (high ∪ {a1, a0}) low := by
          rw [Finset.disjoint_left]; intro x hx hlow
          simp only [Finset.mem_union, high, low, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton] at hx hlow
          rcases hx with hx | rfl | rfl
          · omega
          · have : (a1 : ℕ) = i.1 + 1 := rfl; omega
          · have : (a0 : ℕ) = i.1 := rfl; omega
        have hunion : S = (high ∪ {a1, a0}) ∪ low := by
          ext x
          simp only [S, high, low, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_univ, true_and]
          constructor
          · intro hxk
            by_cases h1 : i.1 + 1 < x.1
            · exact Or.inl (Or.inl ⟨hxk, h1⟩)
            · by_cases h2 : x.1 = i.1 + 1
              · exact Or.inl (Or.inr (Or.inl (Fin.ext h2)))
              · by_cases h3 : x.1 = i.1
                · exact Or.inl (Or.inr (Or.inr (Fin.ext h3)))
                · exact Or.inr ⟨hxk, by omega⟩
          · rintro ((⟨hxk, _⟩ | rfl | rfl) | ⟨hxk, _⟩)
            · exact hxk
            · exact hik
            · change i.1 < k; omega
            · exact hxk
        have hne01 : a1 ≠ a0 := fun h ↦ by have := congrArg Fin.val h; dsimp [a0, a1] at this; omega
        have hval : ((high ∪ {a1, a0}) ∪ low).val =
            high.val + ({a1, a0} : Multiset (Fin n)) + low.val := by
          rw [finset_union_val_of_disjoint hdisj2, finset_union_val_of_disjoint hdisj1]
          congr 2
          rw [Finset.insert_val_of_notMem (by simp [hne01]), Finset.singleton_val]
          rfl
        rw [hunion, hval]
      refine hperm.eq_of_pairwise (fun x y _ _ hxy hyx ↦ le_antisymm hyx hxy)
        (Finset.pairwise_sort S (· ≥ ·)) ?_
      rw [List.append_assoc, List.pairwise_append]
      refine ⟨Finset.pairwise_sort high (· ≥ ·), ?_, fun x hx y hy ↦ ?_⟩
      · change List.Pairwise (· ≥ ·) (a1 :: a0 :: low.sort (· ≥ ·))
        rw [List.pairwise_cons]
        refine ⟨fun y hy ↦ ?_, ?_⟩
        · simp only [List.mem_cons, Finset.mem_sort, low, Finset.mem_filter] at hy
          rcases hy with rfl | ⟨_, hlt⟩
          · exact Fin.le_def.mpr (by dsimp [a0, a1]; omega)
          · exact Fin.le_def.mpr (by dsimp [a1]; omega)
        · rw [List.pairwise_cons]
          refine ⟨fun y hy ↦ ?_, Finset.pairwise_sort low (· ≥ ·)⟩
          simp only [Finset.mem_sort, low, Finset.mem_filter] at hy
          exact Fin.le_def.mpr (by dsimp [a0]; omega)
      · simp only [Finset.mem_sort, high, Finset.mem_filter] at hx
        have hy' : y = a1 ∨ y = a0 ∨ y ∈ low.sort (· ≥ ·) := by
          simpa only [List.cons_append, List.nil_append, List.mem_cons] using hy
        rcases hy' with rfl | rfl | hylow
        · exact Fin.le_def.mpr (by dsimp [a1]; omega)
        · exact Fin.le_def.mpr (by dsimp [a0]; omega)
        · simp only [Finset.mem_sort, low, Finset.mem_filter] at hylow
          exact Fin.le_def.mpr (by omega)
    rw [bzCol_eq, hsort]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    have hhigh0 : bzDualE q hq0 i
        (((high.sort (· ≥ ·)).map fun a ↦ bzGen (K := K) q a j).prod) = 0 :=
      hS_desc _ fun x hx ↦ by
        simp only [Finset.mem_sort, high, Finset.mem_filter] at hx; omega
    have hlow0 : bzDualE q hq0 i
        (((low.sort (· ≥ ·)).map fun a ↦ bzGen (K := K) q a j).prod) = 0 :=
      hS_desc _ fun x hx ↦ by
        simp only [Finset.mem_sort, low, Finset.mem_filter] at hx; omega
    have hpair0 : bzDualE q hq0 i (bzGen (K := K) q a1 j * bzGen q a0 j) = 0 := by
      have ha0_ne : a0 ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp [a0] at this; omega
      rw [bzDualE_mul, bzDualE_bzGen, bzDualK_bzGen, bzDualE_bzGen]
      have ha1_eq : a1 = ⟨i.1 + 1, by omega⟩ := rfl
      simp only [ha1_eq, ↓reduceIte, ha0_ne, mul_zero, add_zero, mul_smul_comm]
      have ha0_eq : (⟨i.1, by omega⟩ : Fin n) = a0 := rfl
      rw [ha0_eq, bzGen_sq_zero, smul_zero]
    rw [bzDualE_mul, bzDualE_mul, hhigh0, hlow0, hpair0]
    simp
  · rw [bzCol_eq]
    refine hS_desc _ fun x hx ↦ ?_
    simp only [Finset.mem_sort, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    omega

private lemma bzDualL_bzCol {K : Type u} [Field K] (q : K) (hq0 : q ≠ 0) {n m : ℕ}
    (a : Fin n) (S : Finset (Fin n)) (j : Fin m) :
    bzDualL q hq0 a (bzCol (K := K) q S j) = (if a ∈ S then q else 1) • bzCol q S j := by
  rw [bzCol_eq, map_list_prod]
  have h1 : ∀ (L : List (Fin n)), L.Nodup →
      (L.map fun x ↦ bzDualL q hq0 a (bzGen (K := K) q x j)).prod =
        (if a ∈ L then q else 1) • (L.map fun x ↦ bzGen (K := K) q x j).prod := by
    intro L hnod
    induction L with
    | nil => simp
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnod with ⟨hx, hnod'⟩
      rw [List.map_cons, List.prod_cons, ih hnod', bzDualL_bzGen, smul_mul_assoc, mul_smul_comm,
        smul_smul, List.map_cons, List.prod_cons]
      congr 1
      by_cases hxa : x = a
      · subst hxa; simp [hx]
      · have hax : a ≠ x := Ne.symm hxa
        simp [hxa, hax]
  rw [List.map_map]
  change ((S.sort (· ≥ ·)).map fun x ↦ bzDualL q hq0 a (bzGen (K := K) q x j)).prod = _
  rw [h1 _ (Finset.sort_nodup S (· ≥ ·))]
  simp only [Finset.mem_sort]

private lemma bzDualL_bzTuple {K : Type u} [Field K] (q : K) (hq0 : q ≠ 0) {n m : ℕ}
    (a : Fin n) (S : Fin m → Finset (Fin n)) :
    bzDualL q hq0 a (bzTuple (K := K) q S) =
      (q ^ (Finset.univ.filter fun j : Fin m ↦ a ∈ S j).card) • bzTuple q S := by
  rw [bzTuple_eq, map_list_prod, List.map_map]
  change ((List.finRange m).map fun j ↦ bzDualL q hq0 a (bzCol (K := K) q (S j) j)).prod = _
  have h1 : ∀ (L : List (Fin m)),
      (L.map fun j ↦ bzDualL q hq0 a (bzCol (K := K) q (S j) j)).prod =
        (q ^ (L.countP fun j ↦ decide (a ∈ S j))) •
          (L.map fun j ↦ bzCol (K := K) q (S j) j).prod := by
    intro L
    induction L with
    | nil => simp
    | cons j js ih =>
      rw [List.map_cons, List.prod_cons, ih, bzDualL_bzCol, smul_mul_assoc, mul_smul_comm,
        smul_smul, List.map_cons, List.prod_cons, List.countP_cons]
      congr 1
      by_cases h : a ∈ S j
      · simp [h, pow_succ']
      · simp [h]
  rw [h1]
  congr 2
  have hcnt : ((List.finRange m).countP fun j ↦ decide (a ∈ S j)) =
      (Finset.univ.filter fun j : Fin m ↦ a ∈ S j).card := by
    rw [List.countP_eq_length_filter]
    have h2 : ((List.finRange m).filter fun j ↦ decide (a ∈ S j)).length =
        (((List.finRange m).filter fun j ↦ decide (a ∈ S j)) : Multiset (Fin m)).card :=
      (Multiset.coe_card _).symm
    rw [h2, ← Multiset.filter_coe]
    have h3 : (List.finRange m : Multiset (Fin m)) = (Finset.univ : Finset (Fin m)).val := by
      ext x
      rw [Multiset.coe_count,
        List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange x),
        Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ x)]
    rw [h3]; rfl
  exact hcnt

theorem qExtNMDegDualDotAlgRep_genE_hwVec {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) (i : Fin (n - 1)) :
    qExtNMDegDualDotAlgRep hq n m K_deg (DotAlgRing.genE u i) (skewHoweHWVec K μ) = 0 := by
  have hq0 : (u : K) ≠ 0 := u.ne_zero
  let e := bzExtAlgDegEquiv (K := K) (u : K) hq0 n m K_deg
  apply e.symm.injective; apply Subtype.ext
  rw [map_zero, Submodule.coe_zero, ← bzExtAlgDegEquiv_bzDualE hq n m K_deg i,
    skewHoweHWVec, bzExtAlgDegEquiv_symm_single, bzTuple_eq]
  have hprod : ∀ (L : List (Fin m)),
      bzDualE (u : K) hq0 i
        ((L.map fun j ↦ bzCol (K := K) (u : K) ((skewHoweHWTuple μ).1 j) j).prod) = 0 := by
    intro L
    induction L with
    | nil => simp
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons, bzDualE_mul, ih, mul_zero, add_zero]
      have hcol : (skewHoweHWTuple μ).1 j =
          Finset.univ.filter fun a : Fin n ↦ a.1 < (μ.1 j).toNat := by
        ext a
        have h0 : 0 ≤ μ.1 j := (mem_nBoundedSumFinset.mp (Finset.mem_filter.mp μ.2).1).1 j |>.1
        simp only [skewHoweHWTuple, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hcol, bzDualE_bzCol_initial, zero_mul]
  exact hprod (List.finRange m)

theorem qExtNMDegDualDotAlgRep_idemp_hwVec {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m n K_deg : ℕ}
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) :
    qExtNMDegDualDotAlgRep (sub_inv_ne_zero_of_transcendental hq) n m K_deg
        (DotAlgRing.idemp u ⟨transposeWeight m n μ.1,
          (Finset.mem_filter.mp (transposeWeight_mem_filter μ)).1⟩)
        (skewHoweHWVec K μ) =
      skewHoweHWVec K μ := by
  have hq0 : (u : K) ≠ 0 := u.ne_zero
  have hq_inj := pow_injective_of_transcendental hq
  let eT := qExtNMDegTransposeEquiv (K := K) (u : K) hq0 n m K_deg
  let e' := bzExtAlgDegEquiv (K := K) (u : K) hq0 m n K_deg
  let w : QExtNMDeg K m n K_deg := eT (skewHoweHWVec K μ)
  rw [qExtNMDegDualDotAlgRep_apply, qExtNMDegDotAlgRep_idemp]
  suffices hproj : qExtNMWeightProj (transposeWeight m n μ.1) w = w by
    change eT.symm (qExtNMWeightProj (transposeWeight m n μ.1) w) = skewHoweHWVec K μ
    rw [hproj]
    exact eT.symm_apply_apply _
  have hLw : ∀ a : Fin n,
      bzActL (u : K) hq0 a (e'.symm w).1 =
        ((u : K) ^ (transposeWeight m n μ.1 a).toNat) • (e'.symm w).1 := by
    intro a
    have hew : (e'.symm w).1 =
        bzTransposeEquiv (u : K) n m (bzTuple (u : K) (skewHoweHWTuple μ).1) := by
      simp only [w, e', eT, qExtNMDegTransposeEquiv_apply, LinearEquiv.symm_apply_apply,
        bzTransposeDegEquiv_coe, skewHoweHWVec, bzExtAlgDegEquiv_symm_single]
    rw [hew]
    have hcomm : bzActL (u : K) hq0 a
          (bzTransposeEquiv (u : K) n m (bzTuple (u : K) (skewHoweHWTuple μ).1)) =
        bzTransposeEquiv (u : K) n m
          (bzDualL (u : K) hq0 a (bzTuple (u : K) (skewHoweHWTuple μ).1)) := by
      rw [bzDualL_eq, AlgEquiv.apply_symm_apply]
    rw [hcomm, bzDualL_bzTuple, map_smul]
    congr 2
    rw [transposeWeight_apply, Int.toNat_natCast]
    congr 1; ext j; simp [skewHoweHWTuple]
  have hsupp : ∀ T ∈ w.support,
      (fun a : Fin n ↦ ((T.1 a).card : ℤ)) = transposeWeight m n μ.1 := by
    intro T hT
    funext a
    have hcoeff : w T ≠ 0 := Finsupp.mem_support_iff.mp hT
    have hmemL' : bzActL (u : K) hq0 a (e'.symm w).1 ∈ BZExtAlgDeg (u : K) m n K_deg := by
      rw [hLw a]; exact Submodule.smul_mem _ _ (e'.symm w).2
    have h1 : (e' ⟨bzActL (u : K) hq0 a (e'.symm w).1, hmemL'⟩) T =
        (u : K) ^ (transposeWeight m n μ.1 a).toNat * w T := by
      have hsub : (⟨bzActL (u : K) hq0 a (e'.symm w).1, hmemL'⟩ :
          BZExtAlgDeg (K := K) (u : K) m n K_deg) =
          (u : K) ^ (transposeWeight m n μ.1 a).toNat • e'.symm w :=
        Subtype.ext (hLw a)
      rw [hsub, map_smul, LinearEquiv.apply_symm_apply, Finsupp.smul_apply, smul_eq_mul]
    have h2 : (e' ⟨bzActL (u : K) hq0 a (e'.symm w).1, hmemL'⟩) T =
        (u : K) ^ (T.1 a).card * w T := by
      have hdecomp : w = ∑ U ∈ w.support, w U • Finsupp.single U 1 := by
        conv_lhs => rw [← Finsupp.sum_single w]
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      have hsub : (⟨bzActL (u : K) hq0 a (e'.symm w).1, hmemL'⟩ :
          BZExtAlgDeg (K := K) (u : K) m n K_deg) =
          ∑ U ∈ w.support, (w U * (u : K) ^ (U.1 a).card) •
            ⟨bzTuple (u : K) U.1, bzTuple_mem_bzExtAlgDeg (u : K) m n K_deg U⟩ := by
        apply Subtype.ext
        change bzActL (u : K) hq0 a (e'.symm w).1 = _
        conv_lhs => rw [hdecomp]
        rw [map_sum, Submodule.coe_sum, map_sum, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        rw [map_smul, Submodule.coe_smul_of_tower, bzExtAlgDegEquiv_symm_single, map_smul,
          bzActL_bzTuple, smul_smul, Submodule.coe_smul_of_tower]
      have hsum_app : ∀ (s : Finset {S : Fin n → Finset (Fin m) //
            (∑ j : Fin n, (S j).card) = K_deg})
          (g : {S : Fin n → Finset (Fin m) // (∑ j : Fin n, (S j).card) = K_deg} →
            QExtNMDeg K m n K_deg),
          (∑ U ∈ s, g U) T = ∑ U ∈ s, g U T := fun s g ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons b s hb ih => simp
      rw [hsub, map_sum, hsum_app, Finset.sum_eq_single T]
      · simp only [e', map_smul, bzExtAlgDegEquiv_bzTuple, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same, mul_one]
        exact mul_comm _ _
      · intro U _ hUT
        simp only [e', map_smul, bzExtAlgDegEquiv_bzTuple, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, hUT, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd hT hnot
    have hpow : (u : K) ^ (T.1 a).card = (u : K) ^ (transposeWeight m n μ.1 a).toNat :=
      mul_right_cancel₀ hcoeff (h2.symm.trans h1)
    have hnat := hq_inj _ _ hpow
    rw [hnat, Int.toNat_of_nonneg (isNBounded_transposeWeight μ.1 a).1]
  have hdecomp : w = ∑ T ∈ w.support, w T • Finsupp.single T 1 := by
    conv_lhs => rw [← Finsupp.sum_single w]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  conv_rhs => rw [hdecomp]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [map_smul, qExtNMWeightProj_single, hsupp T hT]
  simp

/-! ### 2. Central-Idempotent Localization for Highest-Weight Vectors -/

private lemma weightHeight_zero' {m : ℕ} : weightHeight (0 : GlWeight m) = 0 := by
  have h := weightHeight_sub (0 : GlWeight m) 0
  simp only [sub_self] at h
  exact h

private lemma weightHeight_lt_of_dominates_ne {m : ℕ} {lam μ : GlWeight m}
    (hdom : Dominates lam μ) (hμ : IsDominant μ) (hne : lam ≠ μ) :
    weightHeight μ < weightHeight lam := by
  rcases hdom with ⟨σ, hσ_dom, hσ_le⟩
  have hμσ_eq : μ ∘ σ = μ := by
    have h1 : DominanceLe (μ ∘ σ) μ := dominanceLe_of_perm_dominant hμ σ
    have h2 : DominanceLe μ (μ ∘ σ) := by
      have := dominanceLe_of_perm_dominant hσ_dom σ.symm
      have heq : (μ ∘ σ) ∘ σ.symm = μ := by funext j; simp
      rwa [heq] at this
    exact dominanceLe_antisymm h1 h2
  rw [hμσ_eq] at hσ_le
  rcases hσ_le with ⟨c, hlam⟩
  have hht : weightHeight lam = weightHeight μ + ∑ i : Fin (m - 1), (c i : ℤ) := by
    rw [hlam, weightHeight_add]
    congr 1
    have hsum : ∀ (s : Finset (Fin (m - 1))),
        weightHeight (∑ i ∈ s, (c i : ℤ) • simpleRoot i) = ∑ i ∈ s, (c i : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [weightHeight_zero']
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, weightHeight_add, ih]
        congr 1
        have hsmul : ∀ (k : ℕ), weightHeight ((k : ℤ) • simpleRoot a) = (k : ℤ) := fun k ↦ by
          induction k with
          | zero => simp [weightHeight_zero']
          | succ k ihk =>
            rw [Nat.cast_succ, add_smul, one_smul, weightHeight_add, ihk, weightHeight_simpleRoot]
        exact hsmul (c a)
    exact hsum Finset.univ
  have hpos : 0 < ∑ i : Fin (m - 1), (c i : ℤ) := by
    have hge : 0 ≤ ∑ i : Fin (m - 1), (c i : ℤ) :=
      Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg (c i)
    have hne0 : (∑ i : Fin (m - 1), (c i : ℤ)) ≠ 0 := by
      intro h0
      have hc0 : ∀ i : Fin (m - 1), c i = 0 := fun i ↦ by
        have hi : (c i : ℤ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Int.natCast_nonneg (c j)).mp h0 i
            (Finset.mem_univ i)
        exact Int.ofNat.inj hi
      apply hne
      rw [hlam]
      simp [hc0]
    omega
  omega

private lemma wordF_mul_idemp_weight {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} :
    ∀ (wf : List (Fin (m - 1))) (μ lam : S),
      weightHeight μ.1 < weightHeight lam.1 →
      DotAlgRing.idemp (R := K) u lam * DotAlgRing.wordF u wf * DotAlgRing.idemp u μ = 0
  | [], μ, lam, hlt => by
    simp only [DotAlgRing.wordF_nil, mul_one, DotAlgRing.idemp_mul]
    have hne : lam ≠ μ := fun h ↦ by subst h; omega
    simp [hne]
  | i :: wf, μ, lam, hlt => by
    simp only [DotAlgRing.wordF_cons, ← mul_assoc]
    rw [DotAlgRing.idemp_mul_f]
    split_ifs with hmem
    · rw [mul_assoc (DotAlgRing.genF u i)]
      have hlt' : weightHeight μ.1 < weightHeight (lam.1 + simpleRoot i) := by
        rw [weightHeight_add, weightHeight_simpleRoot]; omega
      have ih := wordF_mul_idemp_weight (u := u) wf μ ⟨lam.1 + simpleRoot i, hmem⟩ hlt'
      calc DotAlgRing.genF u i * (DotAlgRing.idemp u ⟨lam.1 + simpleRoot i, hmem⟩ *
              DotAlgRing.wordF u wf) * DotAlgRing.idemp u μ
          = DotAlgRing.genF u i * (DotAlgRing.idemp u ⟨lam.1 + simpleRoot i, hmem⟩ *
              DotAlgRing.wordF u wf * DotAlgRing.idemp u μ) := by noncomm_ring
        _ = 0 := by rw [ih, mul_zero]
    · simp

private lemma dotAlgIrred_hw_ne_zero {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} (lam : GlWeight m) (hdom : IsDominant lam)
    (hnonneg : ∀ j : Fin m, 0 ≤ lam j) :
    let lam' : dominatedFinset lam := ⟨lam, (mem_dominatedFinset lam).mpr (dominates_refl hdom)⟩
    (⟨DotAlgRing.idemp u lam', DotAlgRing.idemp_mem_cyclicIdeal lam'⟩ :
        dotAlgIrred K u lam hdom) ≠ 0 := by
  intro lam' h0
  have hfin : Module.finrank K (dotAlgIrred K u lam hdom) = 0 := by
    have hsub : Subsingleton (dotAlgIrred K u lam hdom) := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x = 0 := by
        apply Subtype.ext
        have hmem := (DotAlgRing.mem_cyclicIdeal_iff lam' x.1).mp x.2
        have hid0 : DotAlgRing.idemp (R := K) u lam' = 0 := congrArg Subtype.val h0
        rw [← hmem, hid0, mul_zero]; rfl
      have hy : y = 0 := by
        apply Subtype.ext
        have hmem := (DotAlgRing.mem_cyclicIdeal_iff lam' y.1).mp y.2
        have hid0 : DotAlgRing.idemp (R := K) u lam' = 0 := congrArg Subtype.val h0
        rw [← hmem, hid0, mul_zero]; rfl
      rw [hx, hy]
    exact Module.finrank_zero_of_subsingleton
  have hpos := finrank_dotAlgIrred_pos hq lam hdom hnonneg
  omega

/-- Central-idempotent localization: any highest-weight vector `v` of weight `μ` in any
`DotAlgRing K u (nBoundedSumFinset m n K_deg)`-module is killed by every central idempotent
`c_λ` (`λ ≠ μ`) and fixed by `c_μ`. -/
theorem centralIdemp_apply_hwVec {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m n K_deg : ℕ} (hK : K_deg ≤ m * n)
    {V : Type u} [AddCommGroup V] [Module K V]
    (ρ : DotAlgRing K u (nBoundedSumFinset m n K_deg) →ₐ[K] Module.End K V)
    (μ : (nBoundedSumFinset m n K_deg).filter IsDominant) (v : V)
    (hw : ρ (DotAlgRing.idemp u ⟨μ.1, (Finset.mem_filter.mp μ.2).1⟩) v = v)
    (hE : ∀ p : Fin (m - 1), ρ (DotAlgRing.genE u p) v = 0) :
    let eA := dotAlgRingNBoundedEquivPiEnd hq m n K_deg hK
    (∀ lam : (nBoundedSumFinset m n K_deg).filter IsDominant, lam ≠ μ →
      ρ (eA.symm (Pi.single lam 1)) v = 0) ∧
    ρ (eA.symm (Pi.single μ 1)) v = v := by
  intro eA
  have hoff : ∀ lam : (nBoundedSumFinset m n K_deg).filter IsDominant, lam ≠ μ →
      ρ (eA.symm (Pi.single lam 1)) v = 0 := by
    intro lam hne
    let cLam := eA.symm (Pi.single lam 1)
    by_cases hdom : Dominates lam.1 μ.1
    · have hlt : weightHeight μ.1 < weightHeight lam.1 :=
        weightHeight_lt_of_dominates_ne hdom (Finset.mem_filter.mp μ.2).2
          (fun h ↦ hne (Subtype.ext h))
      have hkill : ∀ a : DotAlgRing K u (nBoundedSumFinset m n K_deg),
          ρ (DotAlgRing.idemp u ⟨lam.1, (Finset.mem_filter.mp lam.2).1⟩ * a) v = 0 := by
        intro a
        have ha : a ∈ Submodule.span K {x : DotAlgRing K u (nBoundedSumFinset m n K_deg) |
            ∃ (wf we : List (Fin (m - 1))) (ν : nBoundedSumFinset m n K_deg),
              x = DotAlgRing.wordF u wf * DotAlgRing.wordE u we * DotAlgRing.idemp u ν} := by
          rw [DotAlgRing.span_wordF_wordE_idemp_eq_top]; trivial
        refine Submodule.span_induction ?_ (by simp)
          (fun x y _ _ hx hy ↦ by rw [mul_add, map_add, LinearMap.add_apply, hx, hy, add_zero])
          (fun c x _ hx ↦ by rw [mul_smul_comm, map_smul, LinearMap.smul_apply, hx, smul_zero]) ha
        rintro _ ⟨wf, we, ν, rfl⟩
        rw [← hw]
        have hstep : ρ (DotAlgRing.idemp u ⟨lam.1, (Finset.mem_filter.mp lam.2).1⟩ *
              (DotAlgRing.wordF u wf * DotAlgRing.wordE u we * DotAlgRing.idemp u ν))
              (ρ (DotAlgRing.idemp u ⟨μ.1, (Finset.mem_filter.mp μ.2).1⟩) v) =
            ρ (DotAlgRing.idemp u ⟨lam.1, (Finset.mem_filter.mp lam.2).1⟩ *
              DotAlgRing.wordF u wf * DotAlgRing.wordE u we *
              (DotAlgRing.idemp u ν *
                DotAlgRing.idemp u ⟨μ.1, (Finset.mem_filter.mp μ.2).1⟩)) v := by
          rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul]
          congr 1; noncomm_ring
        rw [hstep, DotAlgRing.idemp_mul]
        split_ifs with hνμ
        · cases we with
          | nil =>
            simp only [DotAlgRing.wordE_nil, mul_one]
            rw [hνμ, wordF_mul_idemp_weight wf ⟨μ.1, (Finset.mem_filter.mp μ.2).1⟩
              ⟨lam.1, (Finset.mem_filter.mp lam.2).1⟩ hlt, map_zero, LinearMap.zero_apply]
          | cons p rest =>
            have hwordE : ∀ (l : List (Fin (m - 1))), l ≠ [] →
                ρ (DotAlgRing.wordE u l) v = 0 := by
              intro l hl
              induction l with
              | nil => exact absurd rfl hl
              | cons q qs ih =>
                rw [DotAlgRing.wordE_cons, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
                cases qs with
                | nil =>
                  rw [DotAlgRing.wordE_nil, map_one, Module.End.one_eq_id, LinearMap.id_apply, hE q]
                | cons q' qs' => rw [ih (List.cons_ne_nil _ _), map_zero]
            have h1 : ρ (DotAlgRing.idemp u ⟨lam.1, (Finset.mem_filter.mp lam.2).1⟩ *
                  DotAlgRing.wordF u wf * DotAlgRing.wordE u (p :: rest) *
                  DotAlgRing.idemp u ν) v =
                ρ (DotAlgRing.idemp u ⟨lam.1, (Finset.mem_filter.mp lam.2).1⟩ *
                  DotAlgRing.wordF u wf)
                  (ρ (DotAlgRing.wordE u (p :: rest)) (ρ (DotAlgRing.idemp u ν) v)) := by
              simp only [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
            rw [h1, hνμ, hw, hwordE (p :: rest) (List.cons_ne_nil _ _), map_zero]
        · simp
      let W := dotAlgIrred K u lam.1 (Finset.mem_filter.mp lam.2).2
      let P : Module.End K W :=
        eA (DotAlgRing.idemp u ⟨lam.1, (Finset.mem_filter.mp lam.2).1⟩) lam
      let lam' : dominatedFinset lam.1 :=
        ⟨lam.1, (mem_dominatedFinset lam.1).mpr (dominates_refl (Finset.mem_filter.mp lam.2).2)⟩
      let w0 : W := ⟨DotAlgRing.idemp u lam', DotAlgRing.idemp_mem_cyclicIdeal lam'⟩
      have hw0_ne : w0 ≠ 0 := dotAlgIrred_hw_ne_zero hq lam.1 (Finset.mem_filter.mp lam.2).2
        (fun j ↦ (mem_nBoundedSumFinset.mp (Finset.mem_filter.mp lam.2).1).1 j |>.1)
      have hPw0 : P w0 = w0 := by
        apply Subtype.ext
        dsimp only [P]
        rw [dotAlgRingNBoundedEquivPiEnd_apply, dotAlgIrredRep_eq, Algebra.lsmul_coe]
        change (DotAlgRing.restrictFinset u (dominatedFinset_subset_nBoundedSumFinset hK lam.2)
            (DotAlgRing.idemp u ⟨lam.1, (Finset.mem_filter.mp lam.2).1⟩) *
            DotAlgRing.idemp u lam') = DotAlgRing.idemp u lam'
        rw [DotAlgRing.restrictFinset_idemp]
        have hmem_lam : lam.1 ∈ dominatedFinset lam.1 := lam'.2
        simp only [hmem_lam, ↓reduceDIte]
        have hEq : (⟨lam.1, hmem_lam⟩ : dominatedFinset lam.1) = lam' := rfl
        rw [hEq, DotAlgRing.idemp_mul]
        simp
      let bW := Module.finBasis K W
      have hex_j : ∃ j₀ : Fin (Module.finrank K W), bW.repr w0 j₀ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hw0_ne; apply bW.repr.injective; ext j; simp [hall j]
      obtain ⟨j₀, hj₀⟩ := hex_j
      let φ : W →ₗ[K] K := (bW.repr w0 j₀)⁻¹ • ((Finsupp.lapply j₀).comp bW.repr.toLinearMap)
      have hφ : φ w0 = 1 := by simp [φ, inv_mul_cancel₀ hj₀]
      have hdecomp_one : (1 : Module.End K W) =
          ∑ k : Fin (Module.finrank K W),
            (φ.smulRight (bW k)) * P * ((bW.coord k).smulRight w0) := by
        apply LinearMap.ext; intro x
        simp only [Module.End.one_eq_id, LinearMap.id_apply, LinearMap.sum_apply,
          Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul,
          hPw0, hφ]
        simp [Module.Basis.coord_apply]
      have hcLam_eq : cLam = ∑ k : Fin (Module.finrank K W),
          eA.symm (Pi.single lam (φ.smulRight (bW k))) *
            DotAlgRing.idemp u ⟨lam.1, (Finset.mem_filter.mp lam.2).1⟩ *
            eA.symm (Pi.single lam ((bW.coord k).smulRight w0)) := by
        apply eA.injective
        rw [AlgEquiv.apply_symm_apply, map_sum]
        funext η
        rw [Finset.sum_apply]
        by_cases hη : η = lam
        · rcases hη with rfl
          rw [Pi.single_eq_same, hdecomp_one]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [map_mul, Pi.mul_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same]
          rfl
        · simp [Pi.single_eq_of_ne hη]
      change ρ cLam v = 0
      rw [hcLam_eq, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hmul : ρ (eA.symm (Pi.single lam (φ.smulRight (bW k))) *
            DotAlgRing.idemp u ⟨lam.1, (Finset.mem_filter.mp lam.2).1⟩ *
            eA.symm (Pi.single lam ((bW.coord k).smulRight w0))) v =
          ρ (eA.symm (Pi.single lam (φ.smulRight (bW k))))
            (ρ (DotAlgRing.idemp u ⟨lam.1, (Finset.mem_filter.mp lam.2).1⟩ *
              eA.symm (Pi.single lam ((bW.coord k).smulRight w0))) v) := by
        rw [mul_assoc, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
      rw [hmul, hkill, map_zero]
    · have hzero : cLam * DotAlgRing.idemp u ⟨μ.1, (Finset.mem_filter.mp μ.2).1⟩ = 0 := by
        apply eA.injective
        rw [map_mul, map_zero, AlgEquiv.apply_symm_apply]
        funext η
        simp only [Pi.mul_apply, Pi.zero_apply]
        by_cases hη : η = lam
        · rcases hη with rfl
          rw [Pi.single_eq_same, one_mul, dotAlgRingNBoundedEquivPiEnd_apply, dotAlgIrredRep_eq,
            DotAlgRing.restrictFinset_idemp]
          have hnot : μ.1 ∉ dominatedFinset η.1 := by
            rw [mem_dominatedFinset]; exact hdom
          simp [hnot]
        · rw [Pi.single_eq_of_ne hη, zero_mul]
      rw [← hw, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, hzero, map_zero,
        LinearMap.zero_apply]
  refine ⟨hoff, ?_⟩
  have hsum_one : (∑ lam : (nBoundedSumFinset m n K_deg).filter IsDominant,
      eA.symm (Pi.single lam 1)) = 1 := by
    apply eA.injective
    rw [map_sum, map_one]
    funext η
    rw [Finset.sum_apply, Finset.sum_eq_single η]
    · simp
    · intro lam _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro hnot; exact absurd (Finset.mem_univ η) hnot
  calc ρ (eA.symm (Pi.single μ 1)) v
      = ∑ lam : (nBoundedSumFinset m n K_deg).filter IsDominant,
          ρ (eA.symm (Pi.single lam 1)) v := by
        symm
        refine Finset.sum_eq_single μ (fun lam _ hne ↦ hoff lam hne)
          (fun hnot ↦ absurd (Finset.mem_univ μ) hnot)
    _ = ρ (∑ lam : (nBoundedSumFinset m n K_deg).filter IsDominant,
          eA.symm (Pi.single lam 1)) v := by rw [map_sum, LinearMap.sum_apply]
    _ = v := by rw [hsum_one, map_one, Module.End.one_eq_id, LinearMap.id_apply]

/-! ### 3. Abstract Split-Semisimple Bimodule Squeeze and Theorem 4.2(2)–(3) -/

/-- Abstract split-semisimple bimodule squeeze: given commuting actions of two split-semisimple
algebras `A ≃ ∏_i End_K(WA i)` and `B ≃ ∏_i End_K(WB i)` on a finite-dimensional space `V`,
a nonzero vector `v0 i` fixed by `(cA i, cB i)` for every `i`, and the dimension equality
`∑_i dim(WA i) * dim(WB i) = dim V`, there exists an `(A, B)`-equivariant equivalence
`V ≃ₗ[K] ⨁_i WA i ⊗_K WB i`. -/
private lemma exists_bimodule_equiv_of_split {K : Type u} [Field K]
    {A B V : Type u} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (WA WB : ι → Type u)
    [∀ i, AddCommGroup (WA i)] [∀ i, Module K (WA i)] [∀ i, FiniteDimensional K (WA i)]
    [∀ i, AddCommGroup (WB i)] [∀ i, Module K (WB i)] [∀ i, FiniteDimensional K (WB i)]
    (eA : A ≃ₐ[K] ∀ i : ι, Module.End K (WA i))
    (eB : B ≃ₐ[K] ∀ i : ι, Module.End K (WB i))
    (ρA : A →ₐ[K] Module.End K V) (ρB : B →ₐ[K] Module.End K V)
    (hcomm : ∀ a b, ρA a * ρB b = ρB b * ρA a)
    (v0 : ι → V) (hv0_ne : ∀ i, v0 i ≠ 0)
    (hv0_A : ∀ i, ρA (eA.symm (Pi.single i 1)) (v0 i) = v0 i)
    (hv0_B : ∀ i, ρB (eB.symm (Pi.single i 1)) (v0 i) = v0 i)
    (hdim : (∑ i : ι, Module.finrank K (WA i) * Module.finrank K (WB i)) = Module.finrank K V) :
    ∃ e : V ≃ₗ[K] ⨁ i : ι, WA i ⊗[K] WB i,
      (∀ (a : A) (v : V) (i : ι), e (ρA a v) i = LinearMap.rTensor (WB i) (eA a i) (e v i)) ∧
      (∀ (b : B) (v : V) (i : ι), e (ρB b v) i = LinearMap.lTensor (WA i) (eB b i) (e v i)) := by
  have hblock : ∀ i : ι,
      ∃ Ψi : WA i ⊗[K] WB i →ₗ[K] V,
        Function.Injective Ψi ∧
        (∀ a t, ρA a (Ψi t) = Ψi (LinearMap.rTensor (WB i) (eA a i) t)) ∧
        (∀ b t, ρB b (Ψi t) = Ψi (LinearMap.lTensor (WA i) (eB b i) t)) := by
    intro i
    let bA := Module.finBasis K (WA i)
    let bB := Module.finBasis K (WB i)
    have hsumA : (1 : Module.End K (WA i)) =
        ∑ k : Fin (Module.finrank K (WA i)), (bA.coord k).smulRight (bA k) := by
      apply LinearMap.ext; intro x
      simp only [Module.End.one_eq_id, LinearMap.id_apply, LinearMap.sum_apply,
        LinearMap.smulRight_apply, Module.Basis.coord_apply]
      exact (bA.sum_repr x).symm
    have hex_k : ∃ k₀ : Fin (Module.finrank K (WA i)),
        ρA (eA.symm (Pi.single i ((bA.coord k₀).smulRight (bA k₀)))) (v0 i) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hv0_ne i
      rw [← hv0_A i]
      have h1 : eA.symm (Pi.single i (1 : Module.End K (WA i))) =
          ∑ k : Fin (Module.finrank K (WA i)),
            eA.symm (Pi.single i ((bA.coord k).smulRight (bA k))) := by
        apply eA.injective
        rw [AlgEquiv.apply_symm_apply, map_sum]
        funext j
        rw [Finset.sum_apply]
        by_cases hj : j = i
        · subst hj; simp [hsumA]
        · simp [Pi.single_eq_of_ne hj]
      rw [h1, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun k _ ↦ hall k
    obtain ⟨k₀, hk₀⟩ := hex_k
    let v1 : V := ρA (eA.symm (Pi.single i ((bA.coord k₀).smulRight (bA k₀)))) (v0 i)
    have hv1_B : ρB (eB.symm (Pi.single i 1)) v1 = v1 := by
      dsimp only [v1]
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← hcomm, Module.End.mul_eq_comp,
        LinearMap.comp_apply, hv0_B i]
    have hsumB : (1 : Module.End K (WB i)) =
        ∑ l : Fin (Module.finrank K (WB i)), (bB.coord l).smulRight (bB l) := by
      apply LinearMap.ext; intro y
      simp only [Module.End.one_eq_id, LinearMap.id_apply, LinearMap.sum_apply,
        LinearMap.smulRight_apply, Module.Basis.coord_apply]
      exact (bB.sum_repr y).symm
    have hex_l : ∃ l₀ : Fin (Module.finrank K (WB i)),
        ρB (eB.symm (Pi.single i ((bB.coord l₀).smulRight (bB l₀)))) v1 ≠ 0 := by
      by_contra hall; push Not at hall
      apply hk₀
      change v1 = 0
      rw [← hv1_B]
      have h1 : eB.symm (Pi.single i (1 : Module.End K (WB i))) =
          ∑ l : Fin (Module.finrank K (WB i)),
            eB.symm (Pi.single i ((bB.coord l).smulRight (bB l))) := by
        apply eB.injective
        rw [AlgEquiv.apply_symm_apply, map_sum]
        funext j
        rw [Finset.sum_apply]
        by_cases hj : j = i
        · subst hj; simp [hsumB]
        · simp [Pi.single_eq_of_ne hj]
      rw [h1, map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun l _ ↦ hall l
    obtain ⟨l₀, hl₀⟩ := hex_l
    let u0 : V := ρB (eB.symm (Pi.single i ((bB.coord l₀).smulRight (bB l₀)))) v1
    have hu0_ne : u0 ≠ 0 := hl₀
    have hu0_A : ρA (eA.symm (Pi.single i ((bA.coord k₀).smulRight (bA k₀)))) u0 = u0 := by
      dsimp only [u0, v1]
      have hcomm1 : ρA (eA.symm (Pi.single i ((bA.coord k₀).smulRight (bA k₀))))
            (ρB (eB.symm (Pi.single i ((bB.coord l₀).smulRight (bB l₀))))
              (ρA (eA.symm (Pi.single i ((bA.coord k₀).smulRight (bA k₀)))) (v0 i))) =
          ρB (eB.symm (Pi.single i ((bB.coord l₀).smulRight (bB l₀))))
            (ρA (eA.symm (Pi.single i ((bA.coord k₀).smulRight (bA k₀))) *
              eA.symm (Pi.single i ((bA.coord k₀).smulRight (bA k₀)))) (v0 i)) := by
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, hcomm, Module.End.mul_eq_comp,
          LinearMap.comp_apply, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
      rw [hcomm1]
      have hidem : eA.symm (Pi.single i ((bA.coord k₀).smulRight (bA k₀))) *
            eA.symm (Pi.single i ((bA.coord k₀).smulRight (bA k₀))) =
          eA.symm (Pi.single i ((bA.coord k₀).smulRight (bA k₀))) := by
        apply eA.injective
        rw [map_mul, AlgEquiv.apply_symm_apply]
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.mul_apply, Pi.single_eq_same]
          apply LinearMap.ext; intro x
          simp [Module.End.mul_eq_comp, bA.coord_apply]
        · simp [Pi.single_eq_of_ne hj]
      rw [hidem]
    have hu0_B : ρB (eB.symm (Pi.single i ((bB.coord l₀).smulRight (bB l₀)))) u0 = u0 := by
      dsimp only [u0]
      rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul]
      have hidem : eB.symm (Pi.single i ((bB.coord l₀).smulRight (bB l₀))) *
            eB.symm (Pi.single i ((bB.coord l₀).smulRight (bB l₀))) =
          eB.symm (Pi.single i ((bB.coord l₀).smulRight (bB l₀))) := by
        apply eB.injective
        rw [map_mul, AlgEquiv.apply_symm_apply]
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.mul_apply, Pi.single_eq_same]
          apply LinearMap.ext; intro y
          simp [Module.End.mul_eq_comp, bB.coord_apply]
        · simp [Pi.single_eq_of_ne hj]
      rw [hidem]
    let TA : WA i →ₗ[K] A :=
      { toFun := fun x ↦ eA.symm (Pi.single i ((bA.coord k₀).smulRight x))
        map_add' := fun x₁ x₂ ↦ by
          rw [← map_add]; congr 1
          funext j
          by_cases hj : j = i
          · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
            apply LinearMap.ext; intro z; simp [smul_add]
          · simp [Pi.single_eq_of_ne hj]
        map_smul' := fun c x ↦ by
          rw [RingHom.id_apply, ← map_smul]; congr 1
          funext j
          by_cases hj : j = i
          · subst hj; simp only [Pi.smul_apply, Pi.single_eq_same]
            apply LinearMap.ext; intro z
            rw [LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
              smul_comm]
          · simp [Pi.single_eq_of_ne hj] }
    let TB : WB i →ₗ[K] B :=
      { toFun := fun y ↦ eB.symm (Pi.single i ((bB.coord l₀).smulRight y))
        map_add' := fun y₁ y₂ ↦ by
          rw [← map_add]; congr 1
          funext j
          by_cases hj : j = i
          · subst hj; simp only [Pi.add_apply, Pi.single_eq_same]
            apply LinearMap.ext; intro z; simp [smul_add]
          · simp [Pi.single_eq_of_ne hj]
        map_smul' := fun c y ↦ by
          rw [RingHom.id_apply, ← map_smul]; congr 1
          funext j
          by_cases hj : j = i
          · subst hj; simp only [Pi.smul_apply, Pi.single_eq_same]
            apply LinearMap.ext; intro z
            rw [LinearMap.smul_apply, LinearMap.smulRight_apply, LinearMap.smulRight_apply,
              smul_comm]
          · simp [Pi.single_eq_of_ne hj] }
    let Ψi : WA i ⊗[K] WB i →ₗ[K] V :=
      TensorProduct.lift
        { toFun := fun x ↦
            { toFun := fun y ↦ ρA (TA x) (ρB (TB y) u0)
              map_add' := fun y₁ y₂ ↦ by simp [map_add]
              map_smul' := fun c y ↦ by simp [map_smul] }
          map_add' := fun x₁ x₂ ↦ by apply LinearMap.ext; intro y; simp [map_add]
          map_smul' := fun c x ↦ by apply LinearMap.ext; intro y; simp [map_smul] }
    have hΨ_tmul : ∀ x y, Ψi (x ⊗ₜ[K] y) = ρA (TA x) (ρB (TB y) u0) := fun _ _ ↦ rfl
    have hΨ_A : ∀ a t, ρA a (Ψi t) = Ψi (LinearMap.rTensor (WB i) (eA a i) t) := by
      intro a t
      induction t with
      | tmul x y =>
        rw [LinearMap.rTensor_tmul, hΨ_tmul, hΨ_tmul, ← LinearMap.comp_apply,
          ← Module.End.mul_eq_comp, ← map_mul]
        congr 2
        apply eA.injective
        change eA (a * eA.symm (Pi.single i ((bA.coord k₀).smulRight x))) =
          eA (eA.symm (Pi.single i ((bA.coord k₀).smulRight (eA a i x))))
        rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.mul_apply, Pi.single_eq_same]
          apply LinearMap.ext; intro z
          simp [Module.End.mul_eq_comp]
        · simp [Pi.single_eq_of_ne hj]
      | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
    have hΨ_B : ∀ b t, ρB b (Ψi t) = Ψi (LinearMap.lTensor (WA i) (eB b i) t) := by
      intro b t
      induction t with
      | tmul x y =>
        rw [LinearMap.lTensor_tmul, hΨ_tmul, hΨ_tmul]
        have hstep : ρB b (ρA (TA x) (ρB (TB y) u0)) = ρA (TA x) (ρB (b * TB y) u0) := by
          rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← hcomm, Module.End.mul_eq_comp,
            LinearMap.comp_apply, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
        rw [hstep]
        congr 3
        apply eB.injective
        change eB (b * eB.symm (Pi.single i ((bB.coord l₀).smulRight y))) =
          eB (eB.symm (Pi.single i ((bB.coord l₀).smulRight (eB b i y))))
        rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
        funext j
        by_cases hj : j = i
        · subst hj
          simp only [Pi.mul_apply, Pi.single_eq_same]
          apply LinearMap.ext; intro z
          simp [Module.End.mul_eq_comp]
        · simp [Pi.single_eq_of_ne hj]
      | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂]
    have hΨ_inj : Function.Injective Ψi := by
      rw [injective_iff_map_eq_zero]
      intro t ht
      let bT := bA.tensorProduct bB
      rw [← bT.sum_repr t]
      refine Finset.sum_eq_zero fun kl _ ↦ ?_
      have hcoeff : bT.repr t kl = 0 := by
        let E_k : A := eA.symm (Pi.single i ((bA.coord kl.1).smulRight (bA k₀)))
        let F_l : B := eB.symm (Pi.single i ((bB.coord kl.2).smulRight (bB l₀)))
        have h0 : ρA E_k (ρB F_l (Ψi t)) = 0 := by rw [ht, map_zero, map_zero]
        rw [hΨ_B, hΨ_A] at h0
        have heval : (LinearMap.rTensor (WB i) (eA E_k i))
              ((LinearMap.lTensor (WA i) (eB F_l i)) t) =
            (bT.repr t kl) • (bA k₀ ⊗ₜ[K] bB l₀) := by
          conv_lhs => rw [← bT.sum_repr t]
          rw [map_sum, map_sum, Finset.sum_eq_single kl]
          · rw [Module.Basis.tensorProduct_apply, map_smul, map_smul, LinearMap.lTensor_tmul,
              LinearMap.rTensor_tmul]
            have hEk : eA E_k i (bA kl.1) = bA k₀ := by
              simp [E_k, Module.Basis.coord_apply]
            have hFl : eB F_l i (bB kl.2) = bB l₀ := by
              simp [F_l, Module.Basis.coord_apply]
            rw [hEk, hFl]
          · intro kl' _ hne
            rw [Module.Basis.tensorProduct_apply, map_smul, map_smul, LinearMap.lTensor_tmul,
              LinearMap.rTensor_tmul]
            by_cases h1 : kl'.1 = kl.1
            · have h2 : kl'.2 ≠ kl.2 := fun h ↦ hne (Prod.ext h1 h)
              have hFl0 : eB F_l i (bB kl'.2) = 0 := by
                simp [F_l, Module.Basis.coord_apply, h2]
              rw [hFl0, TensorProduct.tmul_zero, smul_zero]
            · have hEk0 : eA E_k i (bA kl'.1) = 0 := by
                simp [E_k, Module.Basis.coord_apply, h1]
              rw [hEk0, TensorProduct.zero_tmul, smul_zero]
          · intro hnot; exact absurd (Finset.mem_univ kl) hnot
        rw [heval, map_smul, hΨ_tmul] at h0
        have hbase : ρA (TA (bA k₀)) (ρB (TB (bB l₀)) u0) = u0 := by
          change ρA (eA.symm (Pi.single i ((bA.coord k₀).smulRight (bA k₀))))
            (ρB (eB.symm (Pi.single i ((bB.coord l₀).smulRight (bB l₀)))) u0) = u0
          rw [hu0_B, hu0_A]
        rw [hbase] at h0
        exact (smul_eq_zero.mp h0).resolve_right hu0_ne
      rw [hcoeff, zero_smul]
    exact ⟨Ψi, hΨ_inj, hΨ_A, hΨ_B⟩
  choose Ψi hΨi_inj hΨi_A hΨi_B using hblock
  let Ψ : (⨁ i : ι, WA i ⊗[K] WB i) →ₗ[K] V := DirectSum.toModule K ι V Ψi
  have hΨ_A : ∀ a z, ρA a (Ψ z) =
      Ψ (DirectSum.lmap (fun i ↦ LinearMap.rTensor (WB i) (eA a i)) z) := by
    intro a z
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i t =>
      change ρA a (DirectSum.toModule K ι V Ψi
          (DirectSum.lof K ι (fun j ↦ WA j ⊗[K] WB j) i t)) =
        DirectSum.toModule K ι V Ψi
          (DirectSum.lmap (fun j ↦ LinearMap.rTensor (WB j) (eA a j))
            (DirectSum.of (fun j ↦ WA j ⊗[K] WB j) i t))
      rw [DirectSum.toModule_lof, hΨi_A, DirectSum.lmap_of]
      exact (DirectSum.toModule_lof K i _).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  have hΨ_B : ∀ b z, ρB b (Ψ z) =
      Ψ (DirectSum.lmap (fun i ↦ LinearMap.lTensor (WA i) (eB b i)) z) := by
    intro b z
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i t =>
      change ρB b (DirectSum.toModule K ι V Ψi
          (DirectSum.lof K ι (fun j ↦ WA j ⊗[K] WB j) i t)) =
        DirectSum.toModule K ι V Ψi
          (DirectSum.lmap (fun j ↦ LinearMap.lTensor (WA j) (eB b j))
            (DirectSum.of (fun j ↦ WA j ⊗[K] WB j) i t))
      rw [DirectSum.toModule_lof, hΨi_B, DirectSum.lmap_of]
      exact (DirectSum.toModule_lof K i _).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    ext i
    suffices h : Ψi i (z i) = Ψi i 0 from hΨi_inj i h
    rw [map_zero]
    have h0 : ρA (eA.symm (Pi.single i 1)) (Ψ z) = 0 := by rw [hz, map_zero]
    rw [hΨ_A] at h0
    have hproj : DirectSum.lmap (fun j ↦ LinearMap.rTensor (WB j)
          (eA (eA.symm (Pi.single i 1)) j)) z =
        DirectSum.of (fun j ↦ WA j ⊗[K] WB j) i (z i) := by
      ext j
      rw [DirectSum.lmap_apply, AlgEquiv.apply_symm_apply]
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same, DirectSum.of_eq_same]
        induction z j with
        | tmul x y => simp [Module.End.one_eq_id]
        | add a b ha hb => simp [map_add, ha, hb]
      · rw [Pi.single_eq_of_ne hj, DirectSum.of_eq_of_ne i j _ hj]
        induction z j with
        | tmul x y => simp
        | add a b _ _ => simp
    rw [hproj] at h0
    have hof : Ψ (DirectSum.of (fun j ↦ WA j ⊗[K] WB j) i (z i)) = Ψi i (z i) :=
      DirectSum.toModule_lof (R := K) (M := fun j ↦ WA j ⊗[K] WB j) (N := V) (φ := Ψi) i (z i)
    exact hof.symm.trans h0
  have hfin_eq : Module.finrank K (⨁ i : ι, WA i ⊗[K] WB i) = Module.finrank K V := by
    rw [Module.finrank_directSum, ← hdim]
    refine Finset.sum_congr rfl fun i _ ↦ Module.finrank_tensorProduct
  have hΨ_bij : Function.Bijective Ψ :=
    ⟨hΨ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΨ_inj⟩
  let eEquiv : (⨁ i : ι, WA i ⊗[K] WB i) ≃ₗ[K] V := LinearEquiv.ofBijective Ψ hΨ_bij
  let e : V ≃ₗ[K] ⨁ i : ι, WA i ⊗[K] WB i := eEquiv.symm
  have hΨ_e : ∀ v : V, Ψ (e v) = v := fun v ↦ eEquiv.apply_symm_apply v
  refine ⟨e, fun a v i ↦ ?_, fun b v i ↦ ?_⟩
  · have h3 : e (ρA a v) = DirectSum.lmap (fun j ↦ LinearMap.rTensor (WB j) (eA a j)) (e v) := by
      apply hΨ_inj
      rw [hΨ_e, ← hΨ_A, hΨ_e]
    rw [h3, DirectSum.lmap_apply]
  · have h3 : e (ρB b v) = DirectSum.lmap (fun j ↦ LinearMap.lTensor (WA j) (eB b j)) (e v) := by
      apply hΨ_inj
      rw [hΨ_e, ← hΨ_B, hΨ_e]
    rw [h3, DirectSum.lmap_apply]

/-- Helper: reindex a finite product of endomorphism algebras along an index equivalence. -/
private def piEndReindex {K : Type u} [Field K] {ι κ : Type*} (e : ι ≃ κ)
    (W : κ → Type u) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)] :
    (∀ j : κ, Module.End K (W j)) ≃ₐ[K] (∀ i : ι, Module.End K (W (e i))) where
  toFun f i := f (e i)
  invFun g j :=
    cast (congrArg (fun k ↦ Module.End K (W k)) (e.apply_symm_apply j)) (g (e.symm j))
  left_inv f := funext fun j ↦ by
    have hstep : ∀ (j' : κ) (hj : j' = j),
        cast (congrArg (fun k ↦ Module.End K (W k)) hj) (f j') = f j := by
      intro j' hj; subst hj; rfl
    exact hstep (e (e.symm j)) (e.apply_symm_apply j)
  right_inv g := funext fun i ↦ by
    have hstep : ∀ (i' : ι) (hi : i' = i),
        cast (congrArg (fun k ↦ Module.End K (W k)) (congrArg e hi)) (g i') = g i := by
      intro i' hi; subst hi; rfl
    exact hstep (e.symm (e i)) (e.symm_apply_apply i)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- **Theorem 4.2(3) (`th:qSkewHowe`, part 3)**: `(A, B)`-equivariant bimodule decomposition
`QExtNMDeg K n m K_deg ≃ₗ[K] ⨁ μ, V_m(μ) ⊗_K V_n(μ^t)` over dominant `n`-bounded weights `μ`
of sum `K_deg`, bundled with exact `A`- and `B`-equivariance. -/
theorem exists_quantumSkewHowe_bimodule_equiv {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (n m K_deg : ℕ) (hK : K_deg ≤ m * n) :
    let hq' := sub_inv_ne_zero_of_transcendental hq
    let eA := dotAlgRingNBoundedEquivPiEnd hq m n K_deg hK
    let eB := dotAlgRingNBoundedEquivPiEnd hq n m K_deg (mul_comm m n ▸ hK)
    let DA := (nBoundedSumFinset m n K_deg).filter IsDominant
    let WA : DA → Type u := fun μ ↦ dotAlgIrred K u μ.1 (Finset.mem_filter.mp μ.2).2
    let WB : DA → Type u := fun μ ↦
      dotAlgIrred K u (transposeWeightEquiv m n K_deg μ).1
        (Finset.mem_filter.mp (transposeWeightEquiv m n K_deg μ).2).2
    ∃ e : QExtNMDeg K n m K_deg ≃ₗ[K] ⨁ μ : DA, WA μ ⊗[K] WB μ,
      (∀ (a : DotAlgRing K u (nBoundedSumFinset m n K_deg)) (v : QExtNMDeg K n m K_deg)
          (μ : DA),
        e (qExtNMDegDotAlgRep hq' n m K_deg a v) μ =
          LinearMap.rTensor (WB μ) (eA a μ) (e v μ)) ∧
      (∀ (b : DotAlgRing K u (nBoundedSumFinset n m K_deg)) (v : QExtNMDeg K n m K_deg)
          (μ : DA),
        e (qExtNMDegDualDotAlgRep hq' n m K_deg b v) μ =
          LinearMap.lTensor (WA μ) (eB b (transposeWeightEquiv m n K_deg μ)) (e v μ)) := by
  intro hq' eA eB DA WA WB
  let eB' := eB.trans (piEndReindex (transposeWeightEquiv m n K_deg)
    (fun η ↦ dotAlgIrred K u η.1 (Finset.mem_filter.mp η.2).2))
  have hdim : (∑ μ : DA, Module.finrank K (WA μ) * Module.finrank K (WB μ)) =
      Module.finrank K (QExtNMDeg K n m K_deg) := by
    rw [finrank_qExtNMDeg, sum_finrank_dotAlgIrred_mul_transpose hq m n K_deg]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hfin_congr : ∀ {w₁ w₂ : GlWeight n} (h1 : IsDominant w₁) (h2 : IsDominant w₂),
        w₁ = w₂ →
        Module.finrank K (dotAlgIrred K u w₁ h1) = Module.finrank K (dotAlgIrred K u w₂ h2) := by
      rintro w₁ _ h1 h2 rfl; rfl
    exact congrArg (Module.finrank K (WA μ) * ·)
      (hfin_congr _ _ (transposeWeightEquiv_coe m n K_deg μ))
  refine exists_bimodule_equiv_of_split WA WB eA eB'
    (qExtNMDegDotAlgRep hq' n m K_deg) (qExtNMDegDualDotAlgRep hq' n m K_deg)
    (qExtNMDegDotAlgRep_comm_dual hq n m K_deg)
    (fun μ ↦ skewHoweHWVec K μ) (fun μ ↦ skewHoweHWVec_ne_zero K μ)
    (fun μ ↦ (centralIdemp_apply_hwVec hq hK (qExtNMDegDotAlgRep hq' n m K_deg) μ
      (skewHoweHWVec K μ) (qExtNMDegDotAlgRep_idemp_hwVec hq' μ)
      (qExtNMDegDotAlgRep_genE_hwVec hq' μ)).2)
    (fun μ ↦ ?_) hdim
  have heq : eB'.symm (Pi.single μ 1) =
      eB.symm (Pi.single (transposeWeightEquiv m n K_deg μ) 1) := by
    apply eB'.injective
    rw [AlgEquiv.apply_symm_apply]
    funext η
    simp only [eB', AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    change (Pi.single μ 1 : ∀ κ : DA, Module.End K (WB κ)) η =
      (Pi.single (transposeWeightEquiv m n K_deg μ) 1 :
        ∀ κ : (nBoundedSumFinset n m K_deg).filter IsDominant,
          Module.End K (dotAlgIrred K u κ.1 (Finset.mem_filter.mp κ.2).2))
        (transposeWeightEquiv m n K_deg η)
    by_cases hη : η = μ
    · subst hη; simp
    · have hη' : transposeWeightEquiv m n K_deg η ≠ transposeWeightEquiv m n K_deg μ :=
        fun h ↦ hη ((transposeWeightEquiv m n K_deg).injective h)
      simp [Pi.single_eq_of_ne hη, Pi.single_eq_of_ne hη']
  rw [heq]
  have hid : qExtNMDegDualDotAlgRep hq' n m K_deg
      (DotAlgRing.idemp u ⟨(transposeWeightEquiv m n K_deg μ).1,
        (Finset.mem_filter.mp (transposeWeightEquiv m n K_deg μ).2).1⟩)
      (skewHoweHWVec K μ) = skewHoweHWVec K μ := by
    have hsub : (⟨(transposeWeightEquiv m n K_deg μ).1,
        (Finset.mem_filter.mp (transposeWeightEquiv m n K_deg μ).2).1⟩ :
        nBoundedSumFinset n m K_deg) =
        ⟨transposeWeight m n μ.1, (Finset.mem_filter.mp (transposeWeight_mem_filter μ)).1⟩ :=
      Subtype.ext (transposeWeightEquiv_coe m n K_deg μ)
    rw [hsub]
    exact qExtNMDegDualDotAlgRep_idemp_hwVec hq μ
  exact (centralIdemp_apply_hwVec hq (mul_comm m n ▸ hK) (qExtNMDegDualDotAlgRep hq' n m K_deg)
    (transposeWeightEquiv m n K_deg μ) (skewHoweHWVec K μ) hid
    (qExtNMDegDualDotAlgRep_genE_hwVec hq' μ)).2

/-- Helper: each factor `W i` of a split-semisimple algebra `H ≃ₐ[K] ∀ i, End_K(W i)` is simple,
Schur-split, and pairwise non-isomorphic across distinct indices `i ≠ j`. -/
private lemma splitSemisimple_factor_properties {K : Type u} [Field K] {H : Type u} [Ring H]
    [Algebra K H] {ι : Type*}
    (W : ι → Type u) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    [∀ i, FiniteDimensional K (W i)] [∀ i, Nontrivial (W i)]
    (eH : H ≃ₐ[K] ∀ i : ι, Module.End K (W i)) :
    let _ : ∀ i, Module H (W i) := fun i ↦
      Module.compHom (W i)
        ((Pi.evalAlgHom K (fun j ↦ Module.End K (W j)) i).comp eH.toAlgHom).toRingHom
    let _ : ∀ i, IsScalarTower K H (W i) := fun i ↦
      ⟨fun c h x ↦ by
        change ((eH (c • h)) i) x = c • (((eH h) i) x)
        rw [map_smul, Pi.smul_apply, LinearMap.smul_apply]⟩
    (∀ i, IsSimpleModule H (W i)) ∧
    (∀ i, Module.IsSchurSplit K H (W i)) ∧
    (∀ i j, Nonempty (W i ≃ₗ[H] W j) → i = j) := by
  classical
  let _ : ∀ i, Module H (W i) := fun i ↦
    Module.compHom (W i)
      ((Pi.evalAlgHom K (fun j ↦ Module.End K (W j)) i).comp eH.toAlgHom).toRingHom
  let _ : ∀ i, IsScalarTower K H (W i) := fun i ↦
    ⟨fun c h x ↦ by
      change ((eH (c • h)) i) x = c • (((eH h) i) x)
      rw [map_smul, Pi.smul_apply, LinearMap.smul_apply]⟩
  have hsurj : ∀ i, Function.Surjective (fun h : H ↦ eH h i) := fun i T ↦
    ⟨eH.symm (Pi.single i T), by simp⟩
  have hsimp : ∀ i, IsSimpleModule H (W i) := fun i ↦ by
    have : IsSimpleOrder (Submodule H (W i)) :=
      { exists_pair_ne := ⟨⊥, ⊤, bot_ne_top⟩
        eq_bot_or_eq_top := fun p ↦ by
          by_cases hbot : p = ⊥
          · exact Or.inl hbot
          · right
            rw [eq_top_iff]
            intro y _
            obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
            let b := Module.finBasis K (W i)
            have hex : ∃ k, b.repr x k ≠ 0 := by
              by_contra hall; push Not at hall
              exact hx0 (b.repr.injective (by ext k; simp [hall k]))
            obtain ⟨k, hk⟩ := hex
            let T : Module.End K (W i) :=
              ((b.repr x k)⁻¹ • ((Finsupp.lapply k).comp b.repr.toLinearMap)).smulRight y
            have hTx : T x = y := by simp [T, inv_mul_cancel₀ hk]
            obtain ⟨h, hh⟩ := hsurj i T
            have hmem : h • x ∈ p := p.smul_mem h hx
            have heq : h • x = y := by
              change eH h i x = y
              dsimp only at hh
              rw [hh, hTx]
            rwa [heq] at hmem }
    exact (isSimpleModule_iff H (W i)).mpr this
  have hsplit : ∀ i, Module.IsSchurSplit K H (W i) := fun i ↦ by
    rw [Module.isSchurSplit_iff]
    refine ⟨hsimp i, fun f ↦ ?_⟩
    let b := Module.finBasis K (W i)
    obtain ⟨w0, hw0⟩ := exists_ne (0 : W i)
    have hex : ∃ k, b.repr w0 k ≠ 0 := by
      by_contra hall; push Not at hall
      exact hw0 (b.repr.injective (by ext k; simp [hall k]))
    obtain ⟨k, hk⟩ := hex
    let φ : W i →ₗ[K] K := (b.repr w0 k)⁻¹ • ((Finsupp.lapply k).comp b.repr.toLinearMap)
    have hφ : φ w0 = 1 := by simp [φ, inv_mul_cancel₀ hk]
    let c : K := φ (f w0)
    refine ⟨c, ?_⟩
    apply LinearMap.ext; intro x
    let T : Module.End K (W i) := φ.smulRight x
    obtain ⟨h, hh⟩ := hsurj i T
    have hcomm : f (T w0) = T (f w0) := by
      have hm := f.map_smul h w0
      change f (eH h i w0) = eH h i (f w0) at hm
      exact hh ▸ hm
    have hres : f x = c • x := by simpa [T, hφ, c] using hcomm
    exact hres.symm
  have hne : ∀ i j, Nonempty (W i ≃ₗ[H] W j) → i = j := fun i j ⟨iso⟩ ↦ by
    by_contra hij
    obtain ⟨w, hw⟩ := exists_ne (0 : W i)
    let c_i : H := eH.symm (Pi.single i 1)
    have h1 : iso (c_i • w) = c_i • iso w := iso.map_smul c_i w
    have hl : c_i • w = w := by
      change eH c_i i w = w; simp [c_i, Module.End.one_eq_id]
    have hr : c_i • iso w = 0 := by
      change eH c_i j (iso w) = 0; simp [c_i, Pi.single_eq_of_ne (Ne.symm hij)]
    rw [hl, hr] at h1
    exact hw (iso.injective (h1.trans (map_zero iso).symm))
  exact ⟨hsimp, hsplit, hne⟩

/-- Abstract double centralizer from a split-semisimple bimodule decomposition. -/
private lemma bijective_double_centralizer_of_split {K : Type u} [Field K]
    {A B V : Type u} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    [AddCommGroup V] [Module K V] [Module B V] [IsScalarTower K B V]
    {ι : Type*} [Finite ι]
    (WA WB : ι → Type u)
    [∀ i, AddCommGroup (WA i)] [∀ i, Module K (WA i)] [∀ i, FiniteDimensional K (WA i)]
    [∀ i, AddCommGroup (WB i)] [∀ i, Module K (WB i)] [∀ i, FiniteDimensional K (WB i)]
    [∀ i, Nontrivial (WB i)]
    (eA : A ≃ₐ[K] ∀ i : ι, Module.End K (WA i))
    (eB : B ≃ₐ[K] ∀ i : ι, Module.End K (WB i))
    (Φ : A →ₐ[K] Subalgebra.centralizer K (Set.range (Algebra.lsmul K K V (A := B))))
    (e : V ≃ₗ[K] ⨁ i : ι, WA i ⊗[K] WB i)
    (heA : ∀ (a : A) (v : V) (i : ι), e ((Φ a).1 v) i = LinearMap.rTensor (WB i) (eA a i) (e v i))
    (heB : ∀ (b : B) (v : V) (i : ι), e (b • v) i = LinearMap.lTensor (WA i) (eB b i) (e v i)) :
    Function.Bijective Φ := by
  classical
  have := Fintype.ofFinite ι
  let _ : ∀ i, Module B (WB i) := fun i ↦
    Module.compHom (WB i)
      ((Pi.evalAlgHom K (fun j ↦ Module.End K (WB j)) i).comp eB.toAlgHom).toRingHom
  let _ : ∀ i, IsScalarTower K B (WB i) := fun i ↦
    ⟨fun c b x ↦ by
      change ((eB (c • b)) i) x = c • (((eB b) i) x)
      rw [map_smul, Pi.smul_apply, LinearMap.smul_apply]⟩
  obtain ⟨hS_simp, hS_split, hS_ne⟩ := splitSemisimple_factor_properties WB eB
  let heB' : ∀ (b : B) (v : V) (i : ι),
      e (b • v) i = (LinearMap.lTensor (WA i) (Algebra.lsmul K K (WB i) b)) (e v i) := heB
  let eCent := endCentralizerEquivPiEnd WA WB hS_simp hS_split hS_ne e heB'
  have hEq : ∀ a : A, Φ a = eCent (eA a) := fun a ↦ by
    apply Subtype.ext; apply LinearMap.ext; intro v; apply e.injective; ext i
    rw [heA a v i]
    exact (endCentralizerEquivPiEnd_apply WA WB hS_simp hS_split hS_ne e heB' (eA a) v i).symm
  have hfun : (Φ : A → _) = fun a ↦ eCent (eA a) := funext hEq
  rw [hfun]
  exact eCent.bijective.comp eA.bijective

/-- **Theorem 4.2(2) (`th:qSkewHowe`, part 2, `gl_m` side)**: the `DotAlgRing` action
`qExtNMDegDotAlgRep` maps `DotAlgRing K u (nBoundedSumFinset m n K_deg)` isomorphically onto the
centralizer of the dual `DotAlgRing` action `qExtNMDegDualDotAlgRep` on `QExtNMDeg K n m K_deg`. -/
def quantumSkewHoweDoubleCentralizerA {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (n m K_deg : ℕ) (hK : K_deg ≤ m * n) :
    let hq' := sub_inv_ne_zero_of_transcendental hq
    letI : Module (DotAlgRing K u (nBoundedSumFinset n m K_deg)) (QExtNMDeg K n m K_deg) :=
      Module.compHom _ (qExtNMDegDualDotAlgRep hq' n m K_deg).toRingHom
    letI : IsScalarTower K (DotAlgRing K u (nBoundedSumFinset n m K_deg))
        (QExtNMDeg K n m K_deg) :=
      ⟨fun c b v ↦ by
        change qExtNMDegDualDotAlgRep hq' n m K_deg (c • b) v =
          c • qExtNMDegDualDotAlgRep hq' n m K_deg b v
        rw [map_smul, LinearMap.smul_apply]⟩
    DotAlgRing K u (nBoundedSumFinset m n K_deg) ≃ₐ[K]
      Subalgebra.centralizer K (Set.range (Algebra.lsmul K K (QExtNMDeg K n m K_deg)
        (A := DotAlgRing K u (nBoundedSumFinset n m K_deg)))) := by
  let hq' := sub_inv_ne_zero_of_transcendental hq
  let A := DotAlgRing K u (nBoundedSumFinset m n K_deg)
  let B := DotAlgRing K u (nBoundedSumFinset n m K_deg)
  let V := QExtNMDeg K n m K_deg
  letI : Module B V := Module.compHom V (qExtNMDegDualDotAlgRep hq' n m K_deg).toRingHom
  letI : IsScalarTower K B V := ⟨fun c b v ↦ by
    change qExtNMDegDualDotAlgRep hq' n m K_deg (c • b) v =
      c • qExtNMDegDualDotAlgRep hq' n m K_deg b v
    rw [map_smul, LinearMap.smul_apply]⟩
  have hmem : ∀ a : A, qExtNMDegDotAlgRep hq' n m K_deg a ∈
      Subalgebra.centralizer K (Set.range (Algebra.lsmul K K V (A := B))) := fun a ↦ by
    rw [Subalgebra.mem_centralizer_iff]
    rintro _ ⟨b, rfl⟩
    exact (qExtNMDegDotAlgRep_comm_dual hq n m K_deg a b).symm
  let Φ : A →ₐ[K] Subalgebra.centralizer K (Set.range (Algebra.lsmul K K V (A := B))) :=
    { toFun := fun a ↦ ⟨qExtNMDegDotAlgRep hq' n m K_deg a, hmem a⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a₁ a₂ ↦ Subtype.ext (map_mul _ a₁ a₂)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a₁ a₂ ↦ Subtype.ext (map_add _ a₁ a₂)
      commutes' := fun c ↦ Subtype.ext ((qExtNMDegDotAlgRep hq' n m K_deg).commutes c) }
  have hbij : Function.Bijective Φ := by
    obtain ⟨e, heA, heB⟩ := exists_quantumSkewHowe_bimodule_equiv hq n m K_deg hK
    let DA := (nBoundedSumFinset m n K_deg).filter IsDominant
    let WA : DA → Type u := fun μ ↦ dotAlgIrred K u μ.1 (Finset.mem_filter.mp μ.2).2
    let WB : DA → Type u := fun μ ↦
      dotAlgIrred K u (transposeWeightEquiv m n K_deg μ).1
        (Finset.mem_filter.mp (transposeWeightEquiv m n K_deg μ).2).2
    have : ∀ μ : DA, Nontrivial (WB μ) := fun μ ↦
      Module.finrank_pos_iff.mp (finrank_dotAlgIrred_pos hq _
        (Finset.mem_filter.mp (transposeWeightEquiv m n K_deg μ).2).2
        (fun i ↦ (mem_nBoundedSumFinset.mp
          (Finset.mem_filter.mp (transposeWeightEquiv m n K_deg μ).2).1).1 i |>.1))
    let eA := dotAlgRingNBoundedEquivPiEnd hq m n K_deg hK
    let eB := (dotAlgRingNBoundedEquivPiEnd hq n m K_deg (mul_comm m n ▸ hK)).trans
      (piEndReindex (transposeWeightEquiv m n K_deg)
        (fun η ↦ dotAlgIrred K u η.1 (Finset.mem_filter.mp η.2).2))
    exact bijective_double_centralizer_of_split WA WB eA eB Φ e heA heB
  exact AlgEquiv.ofBijective Φ hbij

@[simp] theorem quantumSkewHoweDoubleCentralizerA_coe {K : Type u} [Field K] [CharZero K]
    {u : Kˣ} (hq : Transcendental ℚ (u : K)) (n m K_deg : ℕ) (hK : K_deg ≤ m * n)
    (a : DotAlgRing K u (nBoundedSumFinset m n K_deg)) :
    (quantumSkewHoweDoubleCentralizerA hq n m K_deg hK a).1 =
      qExtNMDegDotAlgRep (sub_inv_ne_zero_of_transcendental hq) n m K_deg a := by rfl

end Squeeze4

end Papers.arxiv_1210_6437

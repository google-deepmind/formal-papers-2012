/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.FieldTheory.RatFunc.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Factorial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Signed Quantum Binomials and Subset Inversion Counts

Formalizes the signed quantum binomial coefficients $\begin{bmatrix} m \\ k \end{bmatrix}_q$ for
$m \in \mathbb{Z}$ and $k \in \mathbb{N}$, the subset inversion count $\ell(S, T)$, Lemma 3.3
(`lem:binom`), and the subset-cancellation identity Eq. (3.7) (`toprove`) from Cautis–Kamnitzer–
Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`).
-/

public section

open scoped BigOperators
open Finset TauCeti

namespace Papers.arxiv_1210_6437

section SignedQBinom

variable {K : Type*} [Field K]

/-- Signed quantum binomial coefficient $\begin{bmatrix} m \\ k \end{bmatrix}_q$ for
$m \in \mathbb{Z}$ and $k \in \mathbb{N}$, defined by
`∏ j ∈ range k, [m - j]_q / [k]_q!`. -/
noncomputable def qBinom (q : K) (m : ℤ) (k : ℕ) : K :=
  (∏ j ∈ range k, quantumInteger q (m - j)) / quantumFactorial q k

@[simp]
theorem qBinom_zero_right (q : K) (m : ℤ) : qBinom q m 0 = 1 := by
  simp [qBinom]

@[simp]
theorem qBinom_one_right {q : K} (hq : q - q⁻¹ ≠ 0) (m : ℤ) :
    qBinom q m 1 = quantumInteger q m := by
  simp [qBinom, quantumFactorial_def, hq]

theorem qBinom_succ_right {q : K} (hq : IsGenericQuantumParameter q) (m : ℤ) (k : ℕ) :
    qBinom q m (k + 1) * quantumInteger q (k + 1) =
      qBinom q m k * quantumInteger q (m - k) := by
  have hfk : quantumFactorial q k ≠ 0 := (forall_quantumFactorial_ne_zero_iff.mpr hq) k
  have hik : quantumInteger q (k + 1) ≠ 0 := quantumInteger_ne_zero hq (by omega)
  simp only [qBinom, prod_range_succ, quantumFactorial_succ]
  field_simp [hfk, hik]

/-- Pascal recursion for signed quantum binomials:
`[m + 1 choose k + 1]_q = q ^ (k + 1) * [m choose k + 1]_q + q ^ (-(m - k)) * [m choose k]_q`. -/
theorem qBinom_add_one_succ {q : K} (hq : IsGenericQuantumParameter q) (m : ℤ) (k : ℕ) :
    qBinom q (m + 1) (k + 1) =
      q ^ (k + 1 : ℤ) * qBinom q m (k + 1) + q ^ (-(m - k)) * qBinom q m k := by
  have hk1 : quantumInteger q (k + 1) ≠ 0 := quantumInteger_ne_zero hq (by omega)
  have hfk : quantumFactorial q k ≠ 0 := (forall_quantumFactorial_ne_zero_iff.mpr hq) k
  have h1 : ∏ j ∈ range (k + 1), quantumInteger q (m + 1 - j) =
      quantumInteger q (m + 1) * ∏ j ∈ range k, quantumInteger q (m - j) := by
    rw [prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    rw [mul_comm]
    refine congrArg (quantumInteger q (m + 1) * ·) (prod_congr rfl fun j _ ↦ ?_)
    congr 1; ring
  have h2 : ∏ j ∈ range (k + 1), quantumInteger q (m - j) =
      (∏ j ∈ range k, quantumInteger q (m - j)) * quantumInteger q (m - k) :=
    prod_range_succ _ k
  have hadd : quantumInteger q (m + 1) =
      q ^ (k + 1 : ℤ) * quantumInteger q (m - k) +
        q ^ (-(m - k)) * quantumInteger q (k + 1) := by
    have := quantumInteger_add q (k + 1) (m - k)
    rwa [show (k + 1 : ℤ) + (m - k) = m + 1 by ring] at this
  simp only [qBinom, h1, h2, quantumFactorial_succ]
  rw [hadd]
  field_simp [hfk, hk1]

/-- Alternate Pascal recursion obtained by swapping `q` and `q⁻¹`. -/
theorem qBinom_add_one_succ' {q : K} (hq : IsGenericQuantumParameter q) (m : ℤ) (k : ℕ) :
    qBinom q (m + 1) (k + 1) =
      q ^ (-(k + 1 : ℤ)) * qBinom q m (k + 1) + q ^ (m - k) * qBinom q m k := by
  have hinv := qBinom_add_one_succ hq.inv m k
  have hqB : ∀ a b, qBinom q⁻¹ a b = qBinom q a b := fun a b ↦ by
    simp [qBinom, quantumFactorial_def, quantumInteger_inv]
  rw [hqB, hqB, hqB] at hinv
  simpa [inv_zpow', zpow_neg] using hinv

/-- For natural `n`, `qBinom q n k` agrees with `TauCeti.quantumBinomial q n k`. -/
theorem qBinom_natCast {q : K} (hq : IsGenericQuantumParameter q) (n k : ℕ) :
    qBinom q (n : ℤ) k = quantumBinomial q n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.cast_zero, qBinom, quantumBinomial_zero_succ]
      have h0 : ∏ j ∈ range (k + 1), quantumInteger q (0 - (j : ℤ)) = 0 := by
        rw [prod_range_succ']; simp
      rw [h0, zero_div]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.cast_add, Nat.cast_one, qBinom_add_one_succ' hq (n : ℤ) k,
        ih (k + 1), ih k, quantumBinomial_succ_succ]
      by_cases hkn : k ≤ n
      · have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Nat.cast_sub hkn
        have hk1 : q ^ (-(k + 1 : ℤ)) = q⁻¹ ^ (k + 1) := by
          rw [show -(k + 1 : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring,
            zpow_neg, zpow_natCast, inv_pow]
        rw [← hsub, zpow_natCast, hk1, add_comm]
      · have hlt : n < k := Nat.lt_of_not_ge hkn
        rw [quantumBinomial_eq_zero_of_lt q hlt,
          quantumBinomial_eq_zero_of_lt q (Nat.lt_succ_of_lt hlt)]
        simp

/-- Negation symmetry: `[-m choose k]_q = (-1)^k * [m + k - 1 choose k]_q`. -/
theorem qBinom_neg (q : K) (m : ℤ) (k : ℕ) :
    qBinom q (-m) k = (-1 : K) ^ k * qBinom q (m + k - 1) k := by
  simp only [qBinom]
  rw [← mul_div_assoc]
  congr 1
  have h1 : ∏ j ∈ range k, quantumInteger q (-m - j) =
      ∏ j ∈ range k, (-1 : K) * quantumInteger q (m + j) := by
    refine prod_congr rfl fun j _ ↦ ?_
    rw [show -m - (j : ℤ) = -(m + (j : ℤ)) by ring, quantumInteger_neg, neg_one_mul]
  rw [h1, prod_mul_distrib, prod_const, card_range]
  congr 1
  rw [← prod_range_reflect (fun j ↦ quantumInteger q (m + j)) k]
  refine prod_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  congr 1; omega

theorem qBinom_eq_zero_of_nat_lt {q : K} (hq : IsGenericQuantumParameter q)
    {n k : ℕ} (h : n < k) : qBinom q (n : ℤ) k = 0 := by
  rw [qBinom_natCast hq, quantumBinomial_eq_zero_of_lt q h]

theorem qBinom_self {q : K} (hq : IsGenericQuantumParameter q) (n : ℕ) :
    qBinom q (n : ℤ) n = 1 := by
  rw [qBinom_natCast hq, quantumBinomial_self]

theorem qBinom_symm {q : K} (hq : IsGenericQuantumParameter q) {n k : ℕ} (h : k ≤ n) :
    qBinom q (n : ℤ) (n - k) = qBinom q (n : ℤ) k := by
  rw [qBinom_natCast hq, qBinom_natCast hq]
  exact quantumBinomial_symm (q := q) h

end SignedQBinom

section InvCount

/-- Number of ordered pairs `(i, j) ∈ S × T` with `i < j`, written $\ell(S, T)$ in §3.1. -/
def invCount {n : ℕ} (S T : Finset (Fin n)) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ p.1 < p.2).card

theorem invCount_eq_sum {n : ℕ} (S T : Finset (Fin n)) :
    invCount S T = ∑ i ∈ S, (T.filter fun j ↦ i < j).card := by
  unfold invCount
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [card_eq_sum_ones, sum_filter]

@[simp]
theorem invCount_empty_left {n : ℕ} (T : Finset (Fin n)) : invCount ∅ T = 0 := by
  simp [invCount]

@[simp]
theorem invCount_empty_right {n : ℕ} (S : Finset (Fin n)) : invCount S ∅ = 0 := by
  simp [invCount]

theorem invCount_singleton_left {n : ℕ} (r : Fin n) (T : Finset (Fin n)) :
    invCount {r} T = (T.filter fun j ↦ r < j).card := by
  simp [invCount_eq_sum]

theorem invCount_singleton_right {n : ℕ} (S : Finset (Fin n)) (r : Fin n) :
    invCount S {r} = (S.filter fun i ↦ i < r).card := by
  rw [invCount_eq_sum, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : i < r <;> simp [filter_singleton, h]

theorem invCount_union_left {n : ℕ} {S₁ S₂ T : Finset (Fin n)} (h : Disjoint S₁ S₂) :
    invCount (S₁ ∪ S₂) T = invCount S₁ T + invCount S₂ T := by
  simp only [invCount_eq_sum, sum_union h]

theorem invCount_union_right {n : ℕ} {S T₁ T₂ : Finset (Fin n)} (h : Disjoint T₁ T₂) :
    invCount S (T₁ ∪ T₂) = invCount S T₁ + invCount S T₂ := by
  simp only [invCount_eq_sum]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [filter_union, card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

/-- For disjoint subsets `S, T ⊆ Fin n`, `ℓ(S, T) + ℓ(T, S) = |S| * |T|`. -/
theorem invCount_add_swap {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T) :
    invCount S T + invCount T S = S.card * T.card := by
  unfold invCount
  have hswap : ((T ×ˢ S).filter fun p ↦ p.1 < p.2).card =
      ((S ×ˢ T).filter fun p ↦ p.2 < p.1).card := by
    refine card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨(p.2, p.1), ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
  rw [hswap, ← card_union_of_disjoint]
  · have hunion : ((S ×ˢ T).filter fun p ↦ p.1 < p.2) ∪
        ((S ×ˢ T).filter fun p ↦ p.2 < p.1) = S ×ˢ T := by
      ext p
      simp only [mem_union, mem_filter, mem_product]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        have hne : p.1 ≠ p.2 := fun heq ↦ Finset.disjoint_left.mp h hp.1 (heq ▸ hp.2)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, hgt⟩
    rw [hunion, card_product]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2

theorem invCount_sdiff_left {n : ℕ} {S T : Finset (Fin n)} (U : Finset (Fin n)) (h : T ⊆ S) :
    invCount (S \ T) U + invCount T U = invCount S U := by
  rw [← invCount_union_left disjoint_sdiff_self_left, sdiff_union_of_subset h]

theorem invCount_sdiff_right {n : ℕ} (S : Finset (Fin n)) {T U : Finset (Fin n)} (h : U ⊆ T) :
    invCount S (T \ U) + invCount S U = invCount S T := by
  rw [← invCount_union_right disjoint_sdiff_self_left, sdiff_union_of_subset h]

private theorem invCount_map_orderEmb {m n : ℕ} (emb : Fin m ↪ Fin n)
    (hemb : ∀ i j, emb i < emb j ↔ i < j) (S T : Finset (Fin m)) :
    invCount (S.map emb) (T.map emb) = invCount S T := by
  simp only [invCount_eq_sum, sum_map]
  refine sum_congr rfl fun i _ ↦ ?_
  symm
  refine card_bij (fun j _ ↦ emb j) ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_map] at hj ⊢
    exact ⟨⟨j, hj.1, rfl⟩, (hemb i j).mpr hj.2⟩
  · intro j₁ _ j₂ _ h; exact emb.injective h
  · intro y hy
    simp only [mem_filter, mem_map] at hy
    rcases hy.1 with ⟨j, hj, rfl⟩
    exact ⟨j, mem_filter.mpr ⟨hj, (hemb i j).mp hy.2⟩, rfl⟩

private theorem invCount_map_castSucc {n : ℕ} (S T : Finset (Fin n)) :
    invCount (S.map Fin.castSuccEmb) (T.map Fin.castSuccEmb) = invCount S T :=
  invCount_map_orderEmb Fin.castSuccEmb (fun _ _ ↦ Fin.castSucc_lt_castSucc_iff) S T

private theorem invCount_map_castSucc_last {n : ℕ} (S : Finset (Fin n)) :
    invCount (S.map Fin.castSuccEmb) {Fin.last n} = S.card := by
  rw [invCount_singleton_right]
  have : (S.map Fin.castSuccEmb).filter (fun i ↦ i < Fin.last n) = S.map Fin.castSuccEmb := by
    rw [filter_eq_self]
    intro i hi
    rcases mem_map.mp hi with ⟨a, _, rfl⟩
    exact Fin.castSucc_lt_last a
  rw [this, card_map]

private theorem invCount_last_map_castSucc {n : ℕ} (T : Finset (Fin n)) :
    invCount {Fin.last n} (T.map Fin.castSuccEmb) = 0 := by
  rw [invCount_singleton_left, card_eq_zero, filter_eq_empty_iff]
  intro j hj
  rcases mem_map.mp hj with ⟨a, _, rfl⟩
  exact not_lt.mpr (le_of_lt (Fin.castSucc_lt_last a))

/-- **Lemma 3.3 (`lem:binom`)**, first identity:
$$\begin{bmatrix} n \\ k \end{bmatrix}_q = q^{-k(n-k)} \sum_{S \subseteq \{1,\dots,n\},\, |S|=k}
q^{2\ell(S, S^c)}.$$ -/
theorem qBinom_eq_sum_invCount {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n k : ℕ) :
    quantumBinomial q n k =
      q ^ (-(k * (n - k) : ℤ)) *
        ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
          q ^ (2 * (invCount S (univ \ S) : ℤ)) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [quantumBinomial_zero_succ]
      have hcard : (powersetCard (k + 1) (univ : Finset (Fin 0))) = ∅ := by
        ext S; simp [mem_powersetCard, Finset.eq_empty_of_isEmpty S]
      rw [hcard, sum_empty, mul_zero]
  | succ n ih =>
    cases k with
    | zero => simp [powersetCard_zero]
    | succ k =>
      by_cases hkn : k ≤ n
      · rw [quantumBinomial_succ_succ' q]
        let U : Finset (Finset (Fin (n + 1))) := powersetCard (k + 1) univ
        let U₀ := U.filter fun S ↦ Fin.last n ∉ S
        let U₁ := U.filter fun S ↦ Fin.last n ∈ S
        have hinj : ∀ s : Set (Fin n), Set.InjOn (Fin.castSucc : Fin n → Fin (n + 1)) s :=
          fun _ ↦ (Fin.castSucc_injective n).injOn
        have hpart : ∑ S ∈ U, q ^ (2 * (invCount S (univ \ S) : ℤ)) =
            (∑ S ∈ U₀, q ^ (2 * (invCount S (univ \ S) : ℤ))) +
            (∑ S ∈ U₁, q ^ (2 * (invCount S (univ \ S) : ℤ))) := by
          rw [← sum_filter_add_sum_filter_not U (fun S ↦ Fin.last n ∈ S), add_comm]
        have hsum0 : ∑ S ∈ U₀, q ^ (2 * (invCount S (univ \ S) : ℤ)) =
            q ^ (2 * (k + 1 : ℤ)) *
              ∑ S ∈ powersetCard (k + 1) (univ : Finset (Fin n)),
                q ^ (2 * (invCount S (univ \ S) : ℤ)) := by
          rw [mul_sum]
          refine sum_bij' (fun S _ ↦ S.preimage Fin.castSucc (hinj _))
            (fun S _ ↦ S.map Fin.castSuccEmb) ?_ ?_ ?_ ?_ ?_
          · intro S hS
            simp only [U₀, U, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
            rw [mem_powersetCard]
            refine ⟨subset_univ _, ?_⟩
            have himg : (S.preimage Fin.castSucc (hinj _)).map Fin.castSuccEmb = S := by
              ext x
              simp only [mem_map, mem_preimage, Fin.castSuccEmb_apply]
              constructor
              · rintro ⟨a, ha, rfl⟩; exact ha
              · intro hx
                have hne : x ≠ Fin.last n := fun heq ↦ hS.2 (heq ▸ hx)
                exact ⟨x.castPred hne, by simpa [Fin.castSucc_castPred x hne] using hx,
                  Fin.castSucc_castPred x hne⟩
            have hc := congrArg Finset.card himg
            rw [card_map] at hc
            exact hc.trans hS.1
          · intro S hS
            simp only [U₀, U, mem_filter, mem_powersetCard, subset_univ, true_and] at hS ⊢
            refine ⟨by rw [card_map]; exact hS, ?_⟩
            intro hmem
            rcases mem_map.mp hmem with ⟨a, _, ha⟩
            exact (Fin.castSucc_lt_last a).ne ha
          · intro S hS
            simp only [U₀, U, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
            ext x
            simp only [mem_map, mem_preimage, Fin.castSuccEmb_apply]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ha
            · intro hx
              have hne : x ≠ Fin.last n := fun heq ↦ hS.2 (heq ▸ hx)
              exact ⟨x.castPred hne, by simpa [Fin.castSucc_castPred x hne] using hx,
                Fin.castSucc_castPred x hne⟩
          · intro S _; ext a; simp
          · intro S hS
            simp only [U₀, U, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
            set S' := S.preimage Fin.castSucc (hinj _)
            have hS_eq : S = S'.map Fin.castSuccEmb := by
              ext x
              simp only [S', mem_map, mem_preimage, Fin.castSuccEmb_apply]
              constructor
              · intro hx
                have hne : x ≠ Fin.last n := fun heq ↦ hS.2 (heq ▸ hx)
                exact ⟨x.castPred hne, by simpa [Fin.castSucc_castPred x hne] using hx,
                  Fin.castSucc_castPred x hne⟩
              · rintro ⟨a, ha, rfl⟩; exact ha
            have hc_eq : (univ \ S : Finset (Fin (n + 1))) =
                (univ \ S').map Fin.castSuccEmb ∪ {Fin.last n} := by
              ext x
              simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_map, mem_singleton,
                Fin.castSuccEmb_apply, hS_eq]
              constructor
              · intro hx
                by_cases hlast : x = Fin.last n
                · exact Or.inr hlast
                · left
                  refine ⟨x.castPred hlast, ?_, Fin.castSucc_castPred x hlast⟩
                  intro ha; exact hx ⟨x.castPred hlast, ha, Fin.castSucc_castPred x hlast⟩
              · rintro (⟨a, ha, rfl⟩ | rfl)
                · rintro ⟨b, hb, hba⟩; exact ha (Fin.castSucc_injective _ hba ▸ hb)
                · rintro ⟨b, _, hb⟩; exact (Fin.castSucc_lt_last b).ne hb
            have hdisj : Disjoint ((univ \ S').map Fin.castSuccEmb) {Fin.last n} := by
              rw [disjoint_singleton_right]
              rintro hmem
              rcases mem_map.mp hmem with ⟨a, _, ha⟩
              exact (Fin.castSucc_lt_last a).ne ha
            have hcardS' : S'.card = k + 1 := by
              have hc := congrArg Finset.card hS_eq; rw [card_map] at hc; omega
            rw [hc_eq, hS_eq, invCount_union_right hdisj, invCount_map_castSucc,
              invCount_map_castSucc_last, hcardS']
            push_cast
            rw [← zpow_add₀ hq]
            congr 1; ring
        have hsum1 : ∑ S ∈ U₁, q ^ (2 * (invCount S (univ \ S) : ℤ)) =
            ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
              q ^ (2 * (invCount S (univ \ S) : ℤ)) := by
          refine sum_bij' (fun S _ ↦ S.preimage Fin.castSucc (hinj _))
            (fun S _ ↦ S.map Fin.castSuccEmb ∪ {Fin.last n}) ?_ ?_ ?_ ?_ ?_
          · intro S hS
            simp only [U₁, U, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
            rw [mem_powersetCard]
            refine ⟨subset_univ _, ?_⟩
            set S' := S.preimage Fin.castSucc (hinj _)
            have hS_eq : S = S'.map Fin.castSuccEmb ∪ {Fin.last n} := by
              ext x
              simp only [S', mem_union, mem_map, mem_preimage, mem_singleton,
                Fin.castSuccEmb_apply]
              constructor
              · intro hx
                by_cases hlast : x = Fin.last n
                · exact Or.inr hlast
                · left
                  exact ⟨x.castPred hlast, by simpa [Fin.castSucc_castPred x hlast] using hx,
                    Fin.castSucc_castPred x hlast⟩
              · rintro (⟨a, ha, rfl⟩ | rfl)
                · exact ha
                · exact hS.2
            have hdisj : Disjoint (S'.map Fin.castSuccEmb) {Fin.last n} := by
              rw [disjoint_singleton_right]
              rintro hmem
              rcases mem_map.mp hmem with ⟨a, _, ha⟩
              exact (Fin.castSucc_lt_last a).ne ha
            have hc := congrArg Finset.card hS_eq
            rw [card_union_of_disjoint hdisj, card_map, card_singleton] at hc
            omega
          · intro S hS
            simp only [U₁, U, mem_filter, mem_powersetCard, subset_univ, true_and] at hS ⊢
            have hdisj : Disjoint (S.map Fin.castSuccEmb) {Fin.last n} := by
              rw [disjoint_singleton_right]
              rintro hmem
              rcases mem_map.mp hmem with ⟨a, _, ha⟩
              exact (Fin.castSucc_lt_last a).ne ha
            refine ⟨?_, mem_union_right _ (mem_singleton_self _)⟩
            rw [card_union_of_disjoint hdisj, card_map, card_singleton, hS]
          · intro S hS
            simp only [U₁, U, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
            ext x
            simp only [mem_union, mem_map, mem_preimage, mem_singleton, Fin.castSuccEmb_apply]
            constructor
            · rintro (⟨a, ha, rfl⟩ | rfl)
              · exact ha
              · exact hS.2
            · intro hx
              by_cases hlast : x = Fin.last n
              · exact Or.inr hlast
              · left
                exact ⟨x.castPred hlast, by simpa [Fin.castSucc_castPred x hlast] using hx,
                  Fin.castSucc_castPred x hlast⟩
          · intro S _
            ext a
            simp only [mem_preimage, mem_union, mem_map, mem_singleton, Fin.castSuccEmb_apply]
            constructor
            · rintro (⟨b, hb, hba⟩ | hlast)
              · exact Fin.castSucc_injective _ hba ▸ hb
              · exact absurd hlast (Fin.castSucc_lt_last a).ne
            · intro ha; exact Or.inl ⟨a, ha, rfl⟩
          · intro S hS
            simp only [U₁, U, mem_filter, mem_powersetCard, subset_univ, true_and] at hS
            set S' := S.preimage Fin.castSucc (hinj _)
            have hS_eq : S = S'.map Fin.castSuccEmb ∪ {Fin.last n} := by
              ext x
              simp only [S', mem_union, mem_map, mem_preimage, mem_singleton,
                Fin.castSuccEmb_apply]
              constructor
              · intro hx
                by_cases hlast : x = Fin.last n
                · exact Or.inr hlast
                · left
                  exact ⟨x.castPred hlast, by simpa [Fin.castSucc_castPred x hlast] using hx,
                    Fin.castSucc_castPred x hlast⟩
              · rintro (⟨a, ha, rfl⟩ | rfl)
                · exact ha
                · exact hS.2
            have hc_eq : (univ \ S : Finset (Fin (n + 1))) =
                (univ \ S').map Fin.castSuccEmb := by
              ext x
              simp only [mem_sdiff, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply, hS_eq,
                mem_union, mem_singleton, not_or]
              constructor
              · rintro ⟨h1, h2⟩
                refine ⟨x.castPred h2, ?_, Fin.castSucc_castPred x h2⟩
                intro ha; exact h1 ⟨x.castPred h2, ha, Fin.castSucc_castPred x h2⟩
              · rintro ⟨a, ha, rfl⟩
                refine ⟨?_, (Fin.castSucc_lt_last a).ne⟩
                rintro ⟨b, hb, hba⟩; exact ha (Fin.castSucc_injective _ hba ▸ hb)
            have hdisj : Disjoint (S'.map Fin.castSuccEmb) {Fin.last n} := by
              rw [disjoint_singleton_right]
              rintro hmem
              rcases mem_map.mp hmem with ⟨a, _, ha⟩
              exact (Fin.castSucc_lt_last a).ne ha
            rw [hc_eq, hS_eq, invCount_union_left hdisj, invCount_map_castSucc,
              invCount_last_map_castSucc, add_zero]
        rw [show ∑ S ∈ powersetCard (k + 1) (univ : Finset (Fin (n + 1))),
              q ^ (2 * (invCount S (univ \ S) : ℤ)) = _ from hpart,
          hsum0, hsum1, mul_add, ih k, ih (k + 1)]
        by_cases hklt : k < n
        · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hq,
            show q⁻¹ ^ (n - k) = q ^ (-((n - k : ℕ) : ℤ)) by rw [zpow_neg, zpow_natCast, inv_pow],
            ← zpow_add₀ hq,
            show q ^ (k + 1) = q ^ ((k + 1 : ℕ) : ℤ) from (zpow_natCast q _).symm,
            ← zpow_add₀ hq, add_comm]
          congr 1
          · congr 1
            have heq : (-(↑(k + 1) * (↑(n + 1) - ↑(k + 1))) + 2 * (↑k + 1) : ℤ) =
                ↑(k + 1) + -(↑(k + 1) * (↑n - ↑(k + 1))) := by push_cast; ring
            rw [heq]
          · congr 1
            have hkn' : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Nat.cast_sub hkn
            have heq : (-(↑(k + 1) * (↑(n + 1) - ↑(k + 1))) : ℤ) =
                -↑(n - k) + -(↑k * (↑n - ↑k)) := by rw [hkn']; push_cast; ring
            rw [heq]
        · have hkeq : k = n := by omega
          subst hkeq
          have hcard0 : powersetCard (k + 1) (univ : Finset (Fin k)) = ∅ := by
            ext S
            simp only [mem_powersetCard, notMem_empty, iff_false]
            intro h
            have := card_le_univ S; rw [Fintype.card_fin] at this; omega
          simp [hcard0]
      · have hlt : n < k := Nat.lt_of_not_ge hkn
        rw [quantumBinomial_eq_zero_of_lt q (Nat.succ_lt_succ hlt)]
        have hcard0 : powersetCard (k + 1) (univ : Finset (Fin (n + 1))) = ∅ := by
          ext S
          simp only [mem_powersetCard, notMem_empty, iff_false]
          intro h
          have := card_le_univ S; rw [Fintype.card_fin] at this; omega
        rw [hcard0, sum_empty, mul_zero]

/-- **Lemma 3.3 (`lem:binom`)**, second identity (obtained by `q ↦ q⁻¹`). -/
theorem qBinom_eq_sum_invCount_neg {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n k : ℕ) :
    quantumBinomial q n k =
      q ^ ((k : ℤ) * ((n : ℤ) - k)) *
        ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
          q ^ (-(2 * (invCount S (univ \ S) : ℤ))) := by
  have h := qBinom_eq_sum_invCount (inv_ne_zero hq) n k
  rw [quantumBinomial_inv] at h
  rw [h]
  congr 1
  · rw [inv_zpow', neg_neg]
  · refine sum_congr rfl fun S _ ↦ ?_
    rw [inv_zpow']

/-- Generalization of `qBinom_eq_sum_invCount` to an arbitrary finite subset `U ⊆ Fin n`. -/
theorem qBinom_eq_sum_invCount_subset {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {n : ℕ} (U : Finset (Fin n)) (k : ℕ) :
    quantumBinomial q U.card k =
      q ^ (-(k * (U.card - k) : ℤ)) *
        ∑ S ∈ powersetCard k U, q ^ (2 * (invCount S (U \ S) : ℤ)) := by
  rw [qBinom_eq_sum_invCount hq U.card k]
  congr 1
  let e : Fin U.card ≃o U := U.orderIsoOfFin rfl
  let emb : Fin U.card ↪ Fin n := ⟨fun i ↦ (e i).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  have hemb_lt : ∀ i j : Fin U.card, emb i < emb j ↔ i < j := fun i j ↦ e.lt_iff_lt
  have hemb_symm : ∀ (x : Fin n) (hx : x ∈ U), emb (e.symm ⟨x, hx⟩) = x := fun x hx ↦ by
    change (e (e.symm ⟨x, hx⟩)).1 = x; simp
  refine sum_bij' (fun A _ ↦ A.map emb)
    (fun S _ ↦ S.preimage emb emb.injective.injOn) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_powersetCard] at hA ⊢
    refine ⟨?_, by rw [card_map]; exact hA.2⟩
    intro x hx; rcases mem_map.mp hx with ⟨i, _, rfl⟩; exact (e i).2
  · intro S hS
    rw [mem_powersetCard] at hS ⊢
    refine ⟨subset_univ _, ?_⟩
    have himg : (S.preimage emb emb.injective.injOn).map emb = S := by
      ext x
      simp only [mem_map, mem_preimage]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        exact ⟨e.symm ⟨x, hS.1 hx⟩, by rwa [hemb_symm], hemb_symm x (hS.1 hx)⟩
    have hc := congrArg Finset.card himg; rw [card_map] at hc; exact hc.trans hS.2
  · intro A _; ext i; simp
  · intro S hS
    rw [mem_powersetCard] at hS
    ext x
    simp only [mem_map, mem_preimage]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      exact ⟨e.symm ⟨x, hS.1 hx⟩, by rwa [hemb_symm], hemb_symm x (hS.1 hx)⟩
  · intro A _
    have hcomp : U \ A.map emb = (univ \ A).map emb := by
      ext x
      simp only [mem_sdiff, mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨hxU, hxA⟩
        refine ⟨e.symm ⟨x, hxU⟩, ?_, hemb_symm x hxU⟩
        intro hmem; exact hxA ⟨e.symm ⟨x, hxU⟩, hmem, hemb_symm x hxU⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨(e i).2, ?_⟩
        rintro ⟨j, hj, hji⟩; exact hi (emb.injective hji ▸ hj)
    rw [hcomp, invCount_map_orderEmb emb hemb_lt]

/-- Second identity of `lem:binom` for an arbitrary subset `U ⊆ Fin n`. -/
theorem qBinom_eq_sum_invCount_neg_subset {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {n : ℕ} (U : Finset (Fin n)) (k : ℕ) :
    quantumBinomial q U.card k =
      q ^ ((k : ℤ) * ((U.card : ℤ) - k)) *
        ∑ S ∈ powersetCard k U, q ^ (-(2 * (invCount S (U \ S) : ℤ))) := by
  have h := qBinom_eq_sum_invCount_subset (inv_ne_zero hq) U k
  rw [quantumBinomial_inv] at h
  rw [h]
  congr 1
  · rw [inv_zpow', neg_neg]
  · refine sum_congr rfl fun S _ ↦ ?_; rw [inv_zpow']

/-- Auxiliary lemma: given two nonempty disjoint finite subsets `S, T ⊆ Fin n`, there exist
`s ∈ S` and `t ∈ T` with no element of `S ∪ T` strictly between them. -/
private lemma exists_adjacent_pair {n : ℕ} {S T : Finset (Fin n)}
    (hdisj : Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty) :
    ∃ s ∈ S, ∃ t ∈ T,
      (s < t ∧ ∀ x ∈ S ∪ T, ¬ (s < x ∧ x < t)) ∨
      (t < s ∧ ∀ x ∈ S ∪ T, ¬ (t < x ∧ x < s)) := by
  let U := S ∪ T
  let m := U.card
  let e : Fin m ≃o U := U.orderIsoOfFin rfl
  have hm : 2 ≤ m := by
    have hcard : m = S.card + T.card := card_union_of_disjoint hdisj
    have hSc : 1 ≤ S.card := Finset.one_le_card.mpr hS
    have hTc : 1 ≤ T.card := Finset.one_le_card.mpr hT
    omega
  have hex : ∃ i : Fin (m - 1),
      ((e ⟨i.1, by omega⟩).1 ∈ S ∧ (e ⟨i.1 + 1, by omega⟩).1 ∈ T) ∨
      ((e ⟨i.1, by omega⟩).1 ∈ T ∧ (e ⟨i.1 + 1, by omega⟩).1 ∈ S) := by
    by_contra hall
    push Not at hall
    have hconst : ∀ k : ℕ, (hk : k < m) →
        ((e ⟨k, hk⟩).1 ∈ S ↔ (e ⟨0, by omega⟩).1 ∈ S) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hi := hall ⟨k, by omega⟩
        have hmem0 : (e ⟨k, by omega⟩).1 ∈ S ∪ T := (e ⟨k, by omega⟩).2
        have hmem1 : (e ⟨k + 1, hk⟩).1 ∈ S ∪ T := (e ⟨k + 1, hk⟩).2
        rw [mem_union] at hmem0 hmem1
        rw [← ih (by omega)]
        constructor
        · intro h1
          rcases hmem0 with h0S | h0T
          · exact h0S
          · exact absurd h1 (hi.2 h0T)
        · intro h0
          rcases hmem1 with h1S | h1T
          · exact h1S
          · exact absurd h1T (hi.1 h0)
    rcases hS with ⟨s0, hs0⟩
    rcases hT with ⟨t0, ht0⟩
    let is := e.symm ⟨s0, mem_union_left T hs0⟩
    let it := e.symm ⟨t0, mem_union_right S ht0⟩
    have hs_mem : (e ⟨is.1, is.2⟩).1 ∈ S := by
      have : (⟨is.1, is.2⟩ : Fin m) = is := rfl
      rw [this]; simpa [is] using hs0
    have ht_mem : (e ⟨it.1, it.2⟩).1 ∈ S :=
      (hconst it.1 it.2).mpr ((hconst is.1 is.2).mp hs_mem)
    have ht_eq : (e ⟨it.1, it.2⟩).1 = t0 := by
      have : (⟨it.1, it.2⟩ : Fin m) = it := rfl
      rw [this]; simp [it]
    rw [ht_eq] at ht_mem
    exact Finset.disjoint_left.mp hdisj ht_mem ht0
  rcases hex with ⟨i, ⟨hs, ht⟩ | ⟨ht, hs⟩⟩
  · refine ⟨(e ⟨i.1, by omega⟩).1, hs, (e ⟨i.1 + 1, by omega⟩).1, ht, Or.inl ⟨?_, ?_⟩⟩
    · exact e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    · intro x hx ⟨hlt1, hlt2⟩
      set j := e.symm ⟨x, hx⟩
      have h1 : (⟨i.1, by omega⟩ : Fin m) < j := by
        rw [← e.lt_iff_lt]
        simp only [j, OrderIso.apply_symm_apply]
        exact Subtype.mk_lt_mk.mpr hlt1
      have h2 : j < (⟨i.1 + 1, by omega⟩ : Fin m) := by
        rw [← e.lt_iff_lt]
        simp only [j, OrderIso.apply_symm_apply]
        exact Subtype.mk_lt_mk.mpr hlt2
      have h1' : i.1 < j.1 := h1
      have h2' : j.1 < i.1 + 1 := h2
      omega
  · refine ⟨(e ⟨i.1 + 1, by omega⟩).1, hs, (e ⟨i.1, by omega⟩).1, ht, Or.inr ⟨?_, ?_⟩⟩
    · exact e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
    · intro x hx ⟨hlt1, hlt2⟩
      set j := e.symm ⟨x, hx⟩
      have h1 : (⟨i.1, by omega⟩ : Fin m) < j := by
        rw [← e.lt_iff_lt]
        simp only [j, OrderIso.apply_symm_apply]
        exact Subtype.mk_lt_mk.mpr hlt1
      have h2 : j < (⟨i.1 + 1, by omega⟩ : Fin m) := by
        rw [← e.lt_iff_lt]
        simp only [j, OrderIso.apply_symm_apply]
        exact Subtype.mk_lt_mk.mpr hlt2
      have h1' : i.1 < j.1 := h1
      have h2' : j.1 < i.1 + 1 := h2
      omega

private lemma invCount_singleton_erase_eq_sub {n : ℕ} (S : Finset (Fin n)) (r : Fin n)
    (hr : r ∈ S) :
    invCount {r} (S.erase r) = S.card - 1 - ((S.orderIsoOfFin rfl).symm ⟨r, hr⟩).1 := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let ir : Fin S.card := e.symm ⟨r, hr⟩
  rw [invCount_singleton_left]
  have hbij : ((S.erase r).filter fun j ↦ r < j).card =
      (univ.filter fun i : Fin S.card ↦ ir < i).card := by
    refine card_bij (fun x hx ↦ e.symm ⟨x, mem_of_mem_erase (mem_filter.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [← e.lt_iff_lt]
      simpa [ir] using hx.2
    · intro x₁ hx₁ x₂ hx₂ heq
      have h' := congrArg (fun a ↦ (e a).1) heq
      simpa using h'
    · intro i hi
      rw [mem_filter] at hi
      have hlt : r < (e i).1 := by
        have h' : (⟨r, hr⟩ : S) < e i := by simpa [ir] using e.lt_iff_lt.mpr hi.2
        exact Subtype.mk_lt_mk.mp h'
      refine ⟨(e i).1, mem_filter.mpr ⟨mem_erase.mpr ⟨hlt.ne', (e i).2⟩, hlt⟩, ?_⟩
      simp
  rw [hbij]
  have hbi : (univ.filter fun i : Fin S.card ↦ ir < i).card = (range (S.card - 1 - ir.1)).card := by
    refine card_bij (fun i _ ↦ i.1 - ir.1 - 1) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi; rw [mem_range]
      have hlt : ir.1 < i.1 := hi.2; have hi2 := i.2; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [mem_filter] at hi₁ hi₂
      have h1 : ir.1 < i₁.1 := hi₁.2; have h2 : ir.1 < i₂.1 := hi₂.2
      exact Fin.ext (by omega)
    · intro k hk
      rw [mem_range] at hk
      have hir : ir.1 < S.card := ir.2
      refine ⟨⟨ir.1 + 1 + k, by omega⟩, ?_, ?_⟩
      · rw [mem_filter]
        exact ⟨mem_univ _,
          Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))⟩
      · change ir.1 + 1 + k - ir.1 - 1 = k; omega
  rw [hbi, card_range]

private lemma invCount_singleton_erase_step {n : ℕ} {S : Finset (Fin n)} {r x : Fin n}
    (hx : x ∈ S) :
    invCount {r} S = invCount {r} (S.erase x) + if r < x then 1 else 0 := by
  have hS : S = S.erase x ∪ {x} := by
    ext y; simp only [mem_union, mem_erase, mem_singleton]; by_cases h : y = x <;> simp [h, hx]
  have hdisj : Disjoint (S.erase x) {x} := by simp
  conv_lhs => rw [hS]
  rw [invCount_union_right hdisj, invCount_singleton_left, invCount_singleton_left]
  by_cases h : r < x <;> simp [filter_singleton, h]

/-- **Eq. (3.7) (`toprove`)**: the subset-cancellation identity used to verify the square-switch
commutation relation Eq. (2.10) in $\Rep(\SL_n)$: for any subsets `S, T ⊆ Fin n`,
$$\sum_{r \in S \setminus T} q^{2(\ell(\{r\}, T) - \ell(\{r\}, S \setminus \{r\}))}
- \sum_{r \in T \setminus S} q^{2(-\ell(\{r\}, S) + \ell(\{r\}, T \setminus \{r\}) + 1)}
= q^{|T| - |S| + 1} [|S| - |T|]_q.$$ -/
theorem commutator_subset_sum {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0)
    {n : ℕ} (S T : Finset (Fin n)) :
    (∑ r ∈ S \ T, q ^ (2 * ((invCount {r} T : ℤ) - invCount {r} (S.erase r)))) -
    (∑ r ∈ T \ S, q ^ (2 * (-(invCount {r} S : ℤ) + invCount {r} (T.erase r) + 1))) =
      q ^ ((T.card : ℤ) - S.card + 1) * quantumInteger q ((S.card : ℤ) - T.card) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  suffices hdisj_case : ∀ (A B : Finset (Fin n)), Disjoint A B →
      (∑ r ∈ A, q ^ (2 * ((invCount {r} B : ℤ) - invCount {r} (A.erase r)))) -
      (∑ r ∈ B, q ^ (2 * (-(invCount {r} A : ℤ) + invCount {r} (B.erase r) + 1))) =
        q ^ ((B.card : ℤ) - A.card + 1) * quantumInteger q ((A.card : ℤ) - B.card) by
    have hAB : Disjoint (S \ T) (T \ S) :=
      disjoint_sdiff_self_left.mono_right sdiff_subset
    have hspec := hdisj_case (S \ T) (T \ S) hAB
    have hcard : ((T \ S).card : ℤ) - (S \ T).card = (T.card : ℤ) - S.card := by
      have h1 : (S \ T).card + (S ∩ T).card = S.card := card_sdiff_add_card_inter S T
      have h2 : (T \ S).card + (T ∩ S).card = T.card := card_sdiff_add_card_inter T S
      rw [inter_comm] at h2; omega
    have hcard' : ((S \ T).card : ℤ) - (T \ S).card = (S.card : ℤ) - T.card := by omega
    rw [hcard, hcard'] at hspec
    rw [← hspec]
    congr 1
    · refine sum_congr rfl fun r hr ↦ ?_
      congr 2
      have hT_split : T = (T \ S) ∪ (S ∩ T) := by
        ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
      have hT_disj : Disjoint (T \ S) (S ∩ T) :=
        disjoint_sdiff_self_left.mono_right inter_subset_left
      have hS_split : S.erase r = ((S \ T).erase r) ∪ (S ∩ T) := by
        ext x
        simp only [mem_erase, mem_union, mem_sdiff, mem_inter]
        have hrnotT : r ∉ T := (mem_sdiff.mp hr).2
        constructor
        · rintro ⟨hxr, hxS⟩
          by_cases hxT : x ∈ T
          · exact Or.inr ⟨hxS, hxT⟩
          · exact Or.inl ⟨hxr, hxS, hxT⟩
        · rintro (⟨hxr, hxS, _⟩ | ⟨hxS, hxT⟩)
          · exact ⟨hxr, hxS⟩
          · exact ⟨fun h ↦ hrnotT (h ▸ hxT), hxS⟩
      have hS_disj : Disjoint ((S \ T).erase r) (S ∩ T) :=
        (disjoint_sdiff_self_left.mono_left (erase_subset _ _)).mono_right inter_subset_right
      conv_lhs => rw [hT_split, hS_split]
      rw [invCount_union_right hT_disj, invCount_union_right hS_disj]
      push_cast; ring
    · refine sum_congr rfl fun r hr ↦ ?_
      congr 2
      have hS_split : S = (S \ T) ∪ (S ∩ T) := by
        ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
      have hS_disj : Disjoint (S \ T) (S ∩ T) :=
        disjoint_sdiff_self_left.mono_right inter_subset_right
      have hT_split : T.erase r = ((T \ S).erase r) ∪ (S ∩ T) := by
        ext x
        simp only [mem_erase, mem_union, mem_sdiff, mem_inter]
        have hrnotS : r ∉ S := (mem_sdiff.mp hr).2
        constructor
        · rintro ⟨hxr, hxT⟩
          by_cases hxS : x ∈ S
          · exact Or.inr ⟨hxS, hxT⟩
          · exact Or.inl ⟨hxr, hxT, hxS⟩
        · rintro (⟨hxr, hxT, _⟩ | ⟨hxS, hxT⟩)
          · exact ⟨hxr, hxT⟩
          · exact ⟨fun h ↦ hrnotS (h ▸ hxS), hxT⟩
      have hT_disj : Disjoint ((T \ S).erase r) (S ∩ T) :=
        (disjoint_sdiff_self_left.mono_left (erase_subset _ _)).mono_right inter_subset_left
      conv_lhs => rw [hS_split, hT_split]
      rw [invCount_union_right hS_disj, invCount_union_right hT_disj]
      push_cast; ring
  intro A B hAB
  induction hn : min A.card B.card generalizing A B with
  | zero =>
    rcases Nat.min_eq_zero_iff.mp hn with hA | hB
    · rw [card_eq_zero.mp hA]
      simp only [sum_empty, zero_sub, card_empty, Nat.cast_zero, sub_zero,
        quantumInteger_neg, mul_neg, neg_inj, invCount_empty_right]
      let e : Fin B.card ≃o B := B.orderIsoOfFin rfl
      have hsum : ∑ r ∈ B, q ^ (2 * (-(0 : ℤ) + (invCount {r} (B.erase r) : ℤ) + 1)) =
          ∑ j : Fin B.card, q ^ (2 * ((B.card - 1 - j.1 : ℕ) : ℤ) + 2) := by
        refine sum_bij' (fun r hr ↦ e.symm ⟨r, hr⟩) (fun j _ ↦ (e j).1)
          (fun _ _ ↦ mem_univ _) (fun j _ ↦ (e j).2) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) ?_
        intro r hr
        rw [invCount_singleton_erase_eq_sub B r hr]; congr 1; ring
      rw [hsum, quantumInteger_natCast_eq_sum hq, mul_sum,
        Fin.sum_univ_eq_sum_range (fun j ↦ q ^ (2 * ((B.card - 1 - j : ℕ) : ℤ) + 2))]
      rw [← sum_range_reflect (fun j ↦ q ^ (2 * ((B.card - 1 - j : ℕ) : ℤ) + 2)) B.card]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hj
      rw [← zpow_add₀ hq0]
      congr 1
      have h1 : B.card - 1 - (B.card - 1 - j) = j := by omega
      rw [h1]; ring
    · rw [card_eq_zero.mp hB]
      simp only [sum_empty, sub_zero, card_empty, Nat.cast_zero, zero_sub, invCount_empty_right]
      let e : Fin A.card ≃o A := A.orderIsoOfFin rfl
      have hsum : ∑ r ∈ A, q ^ (2 * -(invCount {r} (A.erase r) : ℤ)) =
          ∑ j : Fin A.card, q ^ (-(2 * ((A.card - 1 - j.1 : ℕ) : ℤ))) := by
        refine sum_bij' (fun r hr ↦ e.symm ⟨r, hr⟩) (fun j _ ↦ (e j).1)
          (fun _ _ ↦ mem_univ _) (fun j _ ↦ (e j).2) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) ?_
        intro r hr
        rw [invCount_singleton_erase_eq_sub A r hr]; congr 1; ring
      rw [hsum, quantumInteger_natCast_eq_sum hq, mul_sum,
        Fin.sum_univ_eq_sum_range (fun j ↦ q ^ (-(2 * ((A.card - 1 - j : ℕ) : ℤ))))]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [mem_range] at hj
      rw [← zpow_add₀ hq0]
      congr 1
      have h1 : ((A.card - 1 - j : ℕ) : ℤ) = (A.card : ℤ) - 1 - j := by omega
      rw [h1]; ring
  | succ m ih =>
    have hA_ne : A.Nonempty := card_pos.mp (by omega)
    have hB_ne : B.Nonempty := card_pos.mp (by omega)
    rcases exists_adjacent_pair hAB hA_ne hB_ne with ⟨s, hs, t, ht, hst | hts⟩
    · set A' := A.erase s
      set B' := B.erase t
      have hdisj' : Disjoint A' B' := hAB.mono (erase_subset _ _) (erase_subset _ _)
      have hmin' : min A'.card B'.card = m := by
        rw [card_erase_of_mem hs, card_erase_of_mem ht]; omega
      have hih := ih A' B' hdisj' hmin'
      have hcardA : (A'.card : ℤ) = (A.card : ℤ) - 1 := by
        rw [card_erase_of_mem hs, Nat.cast_sub (Finset.one_le_card.mpr hA_ne)]; simp
      have hcardB : (B'.card : ℤ) = (B.card : ℤ) - 1 := by
        rw [card_erase_of_mem ht, Nat.cast_sub (Finset.one_le_card.mpr hB_ne)]; simp
      rw [hcardA, hcardB] at hih
      rw [show (B.card : ℤ) - 1 - ((A.card : ℤ) - 1) + 1 = (B.card : ℤ) - A.card + 1 by ring,
          show (A.card : ℤ) - 1 - ((B.card : ℤ) - 1) = (A.card : ℤ) - B.card by ring] at hih
      rw [← hih, ← add_sum_erase _ _ hs, ← add_sum_erase _ _ ht]
      have hs_t_cancel : (invCount {s} B : ℤ) - invCount {s} (A.erase s) =
          -(invCount {t} A : ℤ) + invCount {t} (B.erase t) + 1 := by
        have h1 : invCount {s} B = invCount {t} (B.erase t) + 1 := by
          rw [invCount_singleton_left, invCount_singleton_left]
          have hfil : B.filter (fun j ↦ s < j) =
              insert t ((B.erase t).filter (fun j ↦ t < j)) := by
            ext x; simp only [mem_filter, mem_insert, mem_erase]
            constructor
            · rintro ⟨hxB, hxs⟩
              by_cases hxt : x = t
              · exact Or.inl hxt
              · right; refine ⟨⟨hxt, hxB⟩, ?_⟩
                rcases lt_or_gt_of_ne hxt with hlt | hgt
                · exact absurd ⟨hxs, hlt⟩ (hst.2 x (mem_union_right A hxB))
                · exact hgt
            · rintro (rfl | ⟨⟨_, hxB⟩, hxt⟩)
              · exact ⟨ht, hst.1⟩
              · exact ⟨hxB, lt_trans hst.1 hxt⟩
          rw [hfil, card_insert_of_notMem]; simp
        have h2 : invCount {s} (A.erase s) = invCount {t} A := by
          rw [invCount_singleton_left, invCount_singleton_left]
          congr 1; ext x; simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨⟨_, hxA⟩, hxs⟩
            refine ⟨hxA, ?_⟩
            have hne : x ≠ t := fun heq ↦ Finset.disjoint_left.mp hAB hxA (heq ▸ ht)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact absurd ⟨hxs, hlt⟩ (hst.2 x (mem_union_left B hxA))
            · exact hgt
          · rintro ⟨hxA, hxt⟩
            exact ⟨⟨(lt_trans hst.1 hxt).ne', hxA⟩, lt_trans hst.1 hxt⟩
        omega
      have hlt_iff_of : ∀ r ∈ A ∪ B, r ≠ s → r ≠ t → (r < s ↔ r < t) := by
        intro r hr hrs _
        constructor
        · intro h; exact lt_trans h hst.1
        · intro h
          rcases lt_or_gt_of_ne hrs with hlt | hgt
          · exact hlt
          · exact absurd ⟨hgt, h⟩ (hst.2 r hr)
      have hA'_eq : ∑ r ∈ A', q ^ (2 * ((invCount {r} B : ℤ) - invCount {r} (A.erase r))) =
          ∑ r ∈ A', q ^ (2 * ((invCount {r} B' : ℤ) - invCount {r} (A'.erase r))) := by
        refine sum_congr rfl fun r hr ↦ ?_
        congr 2
        have hrs : r ≠ s := (mem_erase.mp hr).1
        have hrA : r ∈ A := (mem_erase.mp hr).2
        have hrt : r ≠ t := fun heq ↦ Finset.disjoint_left.mp hAB hrA (heq ▸ ht)
        have hlt := hlt_iff_of r (mem_union_left B hrA) hrs hrt
        rw [invCount_singleton_erase_step (r := r) ht,
          invCount_singleton_erase_step (r := r) (mem_erase.mpr ⟨hrs.symm, hs⟩),
          Finset.erase_right_comm]
        simp only [hlt]; push_cast; ring
      have hB'_eq : ∑ r ∈ B', q ^ (2 * (-(invCount {r} A : ℤ) + invCount {r} (B.erase r) + 1)) =
          ∑ r ∈ B', q ^ (2 * (-(invCount {r} A' : ℤ) + invCount {r} (B'.erase r) + 1)) := by
        refine sum_congr rfl fun r hr ↦ ?_
        congr 2
        have hrt : r ≠ t := (mem_erase.mp hr).1
        have hrB : r ∈ B := (mem_erase.mp hr).2
        have hrs : r ≠ s := fun heq ↦ Finset.disjoint_right.mp hAB hrB (heq ▸ hs)
        have hlt := hlt_iff_of r (mem_union_right A hrB) hrs hrt
        rw [invCount_singleton_erase_step (r := r) hs,
          invCount_singleton_erase_step (r := r) (mem_erase.mpr ⟨hrt.symm, ht⟩),
          Finset.erase_right_comm]
        simp only [hlt]; push_cast; ring
      rw [hA'_eq, hB'_eq, hs_t_cancel]; ring
    · set A' := A.erase s
      set B' := B.erase t
      have hdisj' : Disjoint A' B' := hAB.mono (erase_subset _ _) (erase_subset _ _)
      have hmin' : min A'.card B'.card = m := by
        rw [card_erase_of_mem hs, card_erase_of_mem ht]; omega
      have hih := ih A' B' hdisj' hmin'
      have hcardA : (A'.card : ℤ) = (A.card : ℤ) - 1 := by
        rw [card_erase_of_mem hs, Nat.cast_sub (Finset.one_le_card.mpr hA_ne)]; simp
      have hcardB : (B'.card : ℤ) = (B.card : ℤ) - 1 := by
        rw [card_erase_of_mem ht, Nat.cast_sub (Finset.one_le_card.mpr hB_ne)]; simp
      rw [hcardA, hcardB] at hih
      rw [show (B.card : ℤ) - 1 - ((A.card : ℤ) - 1) + 1 = (B.card : ℤ) - A.card + 1 by ring,
          show (A.card : ℤ) - 1 - ((B.card : ℤ) - 1) = (A.card : ℤ) - B.card by ring] at hih
      rw [← hih, ← add_sum_erase _ _ hs, ← add_sum_erase _ _ ht]
      have hs_t_cancel : (invCount {s} B : ℤ) - invCount {s} (A.erase s) =
          -(invCount {t} A : ℤ) + invCount {t} (B.erase t) + 1 := by
        have h1 : invCount {s} B = invCount {t} (B.erase t) := by
          rw [invCount_singleton_left, invCount_singleton_left]
          congr 1; ext x; simp only [mem_filter, mem_erase]
          constructor
          · rintro ⟨hxB, hxs⟩
            exact ⟨⟨(lt_trans hts.1 hxs).ne', hxB⟩, lt_trans hts.1 hxs⟩
          · rintro ⟨⟨_, hxB⟩, hxt⟩
            refine ⟨hxB, ?_⟩
            have hne : x ≠ s := fun heq ↦ Finset.disjoint_right.mp hAB hxB (heq ▸ hs)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact absurd ⟨hxt, hlt⟩ (hts.2 x (mem_union_right A hxB))
            · exact hgt
        have h2 : invCount {t} A = invCount {s} (A.erase s) + 1 := by
          rw [invCount_singleton_left, invCount_singleton_left]
          have hfil : A.filter (fun j ↦ t < j) =
              insert s ((A.erase s).filter (fun j ↦ s < j)) := by
            ext x; simp only [mem_filter, mem_insert, mem_erase]
            constructor
            · rintro ⟨hxA, hxt⟩
              by_cases hxs : x = s
              · exact Or.inl hxs
              · right; refine ⟨⟨hxs, hxA⟩, ?_⟩
                rcases lt_or_gt_of_ne hxs with hlt | hgt
                · exact absurd ⟨hxt, hlt⟩ (hts.2 x (mem_union_left B hxA))
                · exact hgt
            · rintro (rfl | ⟨⟨_, hxA⟩, hxs⟩)
              · exact ⟨hs, hts.1⟩
              · exact ⟨hxA, lt_trans hts.1 hxs⟩
          rw [hfil, card_insert_of_notMem]; simp
        omega
      have hlt_iff_of : ∀ r ∈ A ∪ B, r ≠ s → r ≠ t → (r < s ↔ r < t) := by
        intro r hr _ hrt
        constructor
        · intro h
          rcases lt_or_gt_of_ne hrt with hlt | hgt
          · exact hlt
          · exact absurd ⟨hgt, h⟩ (hts.2 r hr)
        · intro h; exact lt_trans h hts.1
      have hA'_eq : ∑ r ∈ A', q ^ (2 * ((invCount {r} B : ℤ) - invCount {r} (A.erase r))) =
          ∑ r ∈ A', q ^ (2 * ((invCount {r} B' : ℤ) - invCount {r} (A'.erase r))) := by
        refine sum_congr rfl fun r hr ↦ ?_
        congr 2
        have hrs : r ≠ s := (mem_erase.mp hr).1
        have hrA : r ∈ A := (mem_erase.mp hr).2
        have hrt : r ≠ t := fun heq ↦ Finset.disjoint_left.mp hAB hrA (heq ▸ ht)
        have hlt := hlt_iff_of r (mem_union_left B hrA) hrs hrt
        rw [invCount_singleton_erase_step (r := r) ht,
          invCount_singleton_erase_step (r := r) (mem_erase.mpr ⟨hrs.symm, hs⟩),
          Finset.erase_right_comm]
        simp only [hlt]; push_cast; ring
      have hB'_eq : ∑ r ∈ B', q ^ (2 * (-(invCount {r} A : ℤ) + invCount {r} (B.erase r) + 1)) =
          ∑ r ∈ B', q ^ (2 * (-(invCount {r} A' : ℤ) + invCount {r} (B'.erase r) + 1)) := by
        refine sum_congr rfl fun r hr ↦ ?_
        congr 2
        have hrt : r ≠ t := (mem_erase.mp hr).1
        have hrB : r ∈ B := (mem_erase.mp hr).2
        have hrs : r ≠ s := fun heq ↦ Finset.disjoint_right.mp hAB hrB (heq ▸ hs)
        have hlt := hlt_iff_of r (mem_union_right A hrB) hrs hrt
        rw [invCount_singleton_erase_step (r := r) hs,
          invCount_singleton_erase_step (r := r) (mem_erase.mpr ⟨hrt.symm, ht⟩),
          Finset.erase_right_comm]
        simp only [hlt]; push_cast; ring
      rw [hA'_eq, hB'_eq, hs_t_cancel]; ring

/-- Disjoint specialization of Eq. (3.7) (`toprove`). -/
theorem commutator_subset_sum_disjoint {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0)
    {n : ℕ} {S T : Finset (Fin n)} (hST : Disjoint S T) :
    (∑ r ∈ S, q ^ (2 * ((invCount {r} T : ℤ) - invCount {r} (S.erase r)))) -
    (∑ r ∈ T, q ^ (2 * (-(invCount {r} S : ℤ) + invCount {r} (T.erase r) + 1))) =
      q ^ ((T.card : ℤ) - S.card + 1) * quantumInteger q ((S.card : ℤ) - T.card) := by
  simpa [sdiff_eq_self_of_disjoint hST, sdiff_eq_self_of_disjoint hST.symm] using
    commutator_subset_sum hq S T

end InvCount

end Papers.arxiv_1210_6437

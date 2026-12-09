/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Quotient.Linear
public import Mathlib.CategoryTheory.Quotient.Preadditive
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathfrak{gl}_m$ Weights, Dominance Order, and $K$-Linear Quotient Categories

Develops the weight combinatorics and categorical quotient infrastructure used in §4 of
Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):

1. Weights `GlWeight m`, simple roots `simpleRoot`, Cartan pairing `weightPairing`, coordinate sum
   `weightSum`, $n$-boundedness `IsNBounded`, dominance `IsDominant`, dominance order
   `DominanceLe` (characterized via partial sums in `dominanceLe_iff_partialSums`), Weyl-orbit
   dominance `Dominates`, finiteness of `dominatedFinset`, and the maximal $n$-bounded weight
   `maxWeight m n K` with `isNBounded_and_sum_iff_dominates_maxWeight`.
2. Reusable $K$-linear quotient category `LinearIdealQuot K P` with `Category`, `Preadditive`,
   `Linear K`, projection `toLinearQuot`, and universal property `LinearIdealQuot.lift`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset

namespace Papers.arxiv_1210_6437

universe u v w

/-! ### 1. Weights, Simple Roots, and Dominance Order for $\mathfrak{gl}_m$ -/

section GlWeights

/-- Weights of $\mathfrak{gl}_m$, represented as tuples $\underline{k} \in \mathbb{Z}^m$. -/
abbrev GlWeight (m : ℕ) : Type := Fin m → ℤ

/-- The $i$-th simple root $\alpha_i = \varepsilon_i - \varepsilon_{i+1} \in \mathbb{Z}^m$
for $0 \le i < m - 1$. -/
@[expose] def simpleRoot {m : ℕ} (i : Fin (m - 1)) : GlWeight m :=
  fun j ↦ if (j : ℕ) = i.val then 1 else if (j : ℕ) = i.val + 1 then -1 else 0

/-- Cartan pairing $\langle \underline{k}, \alpha_i \rangle = k_i - k_{i+1}$. -/
@[expose] def weightPairing {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) : ℤ :=
  k ⟨i.val, by omega⟩ - k ⟨i.val + 1, by omega⟩

/-- Sum of coordinates $\sum_{j=0}^{m-1} k_j$ of a $\mathfrak{gl}_m$-weight. -/
@[expose] def weightSum {m : ℕ} (k : GlWeight m) : ℤ :=
  ∑ j : Fin m, k j

/-- A weight $\underline{k} \in \mathbb{Z}^m$ is $n$-bounded if $0 \le k_j \le n$ for all $j$. -/
@[expose] def IsNBounded (n : ℕ) {m : ℕ} (k : GlWeight m) : Prop :=
  ∀ j : Fin m, 0 ≤ k j ∧ k j ≤ n

instance instDecidablePredIsNBounded (n m : ℕ) : DecidablePred (IsNBounded n (m := m)) :=
  fun _ ↦ Fintype.decidableForallFintype

/-- A weight $\lambda \in \mathbb{Z}^m$ is dominant if $\lambda_0 \ge \lambda_1 \ge \dots$. -/
@[expose] def IsDominant {m : ℕ} (lam : GlWeight m) : Prop :=
  ∀ i : Fin (m - 1), lam ⟨i.val + 1, by omega⟩ ≤ lam ⟨i.val, by omega⟩

instance instDecidablePredIsDominant (m : ℕ) : DecidablePred (IsDominant (m := m)) :=
  fun _ ↦ Fintype.decidableForallFintype

theorem isDominant_antitone {m : ℕ} {lam : GlWeight m} (h : IsDominant lam) :
    Antitone lam := by
  intro a b hab
  have haux : ∀ d : ℕ, ∀ (x y : Fin m), y.val = x.val + d → lam y ≤ lam x := by
    intro d
    induction d with
    | zero =>
      intro x y hxy
      have : x = y := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      intro x y hxy
      have h1 : x.val + d < m := by omega
      have h2 : x.val + d < m - 1 := by omega
      have hstep := h ⟨x.val + d, h2⟩
      have heq : y = ⟨x.val + d + 1, by omega⟩ := Fin.ext (by omega)
      rw [heq]
      exact hstep.trans (ih x ⟨x.val + d, h1⟩ rfl)
  exact haux (b.val - a.val) a b (by omega)

theorem isDominant_iff_antitone {m : ℕ} {lam : GlWeight m} :
    IsDominant lam ↔ Antitone lam :=
  ⟨isDominant_antitone, fun h i ↦ h (Fin.mk_le_mk.mpr (Nat.le_succ i.val))⟩

@[simp]
theorem weightSum_simpleRoot {m : ℕ} (i : Fin (m - 1)) :
    weightSum (simpleRoot i) = 0 := by
  unfold weightSum simpleRoot
  have ha : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [Finset.sum_eq_add (a := ⟨i.val, by omega⟩) (b := ⟨i.val + 1, by omega⟩) ha]
  · simp
  · intro c _ hne
    have h1 : (c : ℕ) ≠ i.val := fun h ↦ hne.left (Fin.ext h)
    have h2 : (c : ℕ) ≠ i.val + 1 := fun h ↦ hne.right (Fin.ext h)
    simp [h1, h2]
  · simp
  · simp

@[simp]
theorem weightSum_add {m : ℕ} (k l : GlWeight m) :
    weightSum (k + l) = weightSum k + weightSum l := by
  simp [weightSum, Finset.sum_add_distrib]

@[simp]
theorem weightSum_sub {m : ℕ} (k l : GlWeight m) :
    weightSum (k - l) = weightSum k - weightSum l := by
  simp [weightSum, Finset.sum_sub_distrib]

theorem weightSum_smul {m : ℕ} (c : ℤ) (k : GlWeight m) :
    weightSum (c • k) = c * weightSum k := by
  simp [weightSum, Finset.mul_sum]

theorem weightSum_nsmul {m : ℕ} (r : ℕ) (k : GlWeight m) :
    weightSum (r • k) = (r : ℤ) * weightSum k := by
  simp [weightSum, Finset.mul_sum]

@[simp]
theorem weightSum_comp_perm {m : ℕ} (k : GlWeight m) (σ : Equiv.Perm (Fin m)) :
    weightSum (k ∘ σ) = weightSum k :=
  Equiv.sum_comp σ k

theorem weightPairing_simpleRoot_self {m : ℕ} (i : Fin (m - 1)) :
    weightPairing (simpleRoot i) i = 2 := by
  simp [weightPairing, simpleRoot]

theorem weightPairing_add {m : ℕ} (k l : GlWeight m) (i : Fin (m - 1)) :
    weightPairing (k + l) i = weightPairing k i + weightPairing l i := by
  simp only [weightPairing, Pi.add_apply]; ring

theorem weightPairing_sub {m : ℕ} (k l : GlWeight m) (i : Fin (m - 1)) :
    weightPairing (k - l) i = weightPairing k i - weightPairing l i := by
  simp only [weightPairing, Pi.sub_apply]; ring

theorem weightPairing_nsmul {m : ℕ} (r : ℕ) (k : GlWeight m) (i : Fin (m - 1)) :
    weightPairing (r • k) i = (r : ℤ) * weightPairing k i := by
  simp only [weightPairing, Pi.smul_apply, nsmul_eq_mul]; ring

/-- Dominance partial order on weights: $\mu \le \lambda$ iff $\lambda - \mu$ is a
nonnegative integer combination of simple roots $\alpha_i$. -/
@[expose] def DominanceLe {m : ℕ} (mu lam : GlWeight m) : Prop :=
  ∃ c : Fin (m - 1) → ℕ, lam = mu + ∑ i : Fin (m - 1), (c i : ℤ) • simpleRoot i

theorem dominanceLe_refl {m : ℕ} (k : GlWeight m) : DominanceLe k k :=
  ⟨0, by simp⟩

theorem dominanceLe_trans {m : ℕ} {a b c : GlWeight m}
    (hab : DominanceLe a b) (hbc : DominanceLe b c) : DominanceLe a c := by
  rcases hab with ⟨c₁, rfl⟩
  rcases hbc with ⟨c₂, rfl⟩
  refine ⟨c₁ + c₂, ?_⟩
  ext j
  simp [Finset.sum_add_distrib, add_smul, add_assoc]

/-- Partial sum $\sum_{j \le r} k_j$. -/
def partialSum {m : ℕ} (k : GlWeight m) (r : Fin m) : ℤ :=
  ∑ j : Fin m with j ≤ r, k j

theorem partialSum_simpleRoot {m : ℕ} (i : Fin (m - 1)) (r : Fin m) :
    partialSum (simpleRoot i) r = if r.val = i.val then 1 else 0 := by
  unfold partialSum simpleRoot
  by_cases hri : r.val < i.val
  · have h0 : ∀ j : Fin m, j ≤ r → (j : ℕ) ≠ i.val ∧ (j : ℕ) ≠ i.val + 1 := by
      intro j hj; have : j.val ≤ r.val := hj; omega
    have hsum : ∑ j : Fin m with j ≤ r,
        (if (j : ℕ) = i.val then (1 : ℤ) else if (j : ℕ) = i.val + 1 then -1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have := h0 j (Finset.mem_filter.mp hj).right
      simp [this.left, this.right]
    rw [hsum]; simp only [show r.val ≠ i.val by omega, ↓reduceIte]
  · by_cases heq : r.val = i.val
    · simp only [heq, ↓reduceIte]
      rw [Finset.sum_eq_single (⟨i.val, by omega⟩ : Fin m)]
      · simp
      · intro j hj hne
        have hle : j.val ≤ r.val := (Finset.mem_filter.mp hj).right
        have hj1 : j.val ≠ i.val := fun h ↦ hne (Fin.ext h)
        have hj2 : j.val ≠ i.val + 1 := by omega
        simp [hj1, hj2]
      · intro hnot
        exfalso; apply hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.mk_le_mk.mpr (by omega)
    · simp only [heq, ↓reduceIte]
      have ha : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [Finset.sum_eq_add (a := ⟨i.val, by omega⟩) (b := ⟨i.val + 1, by omega⟩) ha]
      · simp
      · intro c _ hne
        have h1 : (c : ℕ) ≠ i.val := fun h ↦ hne.left (Fin.ext h)
        have h2 : (c : ℕ) ≠ i.val + 1 := fun h ↦ hne.right (Fin.ext h)
        simp [h1, h2]
      · intro hnot
        exfalso; apply hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
      · intro hnot
        exfalso; apply hnot
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega

/-- Characterization of dominance order via equal coordinate sums and partial-sum inequalities. -/
theorem dominanceLe_iff_partialSums {m : ℕ} {mu lam : GlWeight m} :
    DominanceLe mu lam ↔
      weightSum mu = weightSum lam ∧ ∀ r : Fin m, partialSum mu r ≤ partialSum lam r := by
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨?_, fun r ↦ ?_⟩
    · simp only [weightSum_add]
      have h0 : weightSum (∑ i : Fin (m - 1), (c i : ℤ) • simpleRoot i) = 0 := by
        unfold weightSum
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro i _
        rw [← Finset.mul_sum]
        have := weightSum_simpleRoot i
        unfold weightSum at this
        rw [this, mul_zero]
      linarith
    · unfold partialSum
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      have hnn : 0 ≤ ∑ j : Fin m with j ≤ r,
          (∑ i : Fin (m - 1), (c i : ℤ) • simpleRoot i) j := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_nonneg; intro i _
        rw [← Finset.mul_sum]
        have hps := partialSum_simpleRoot i r
        unfold partialSum at hps
        rw [hps]
        split_ifs <;> positivity
      linarith
  · rintro ⟨hsum, hps⟩
    refine ⟨fun i ↦ (partialSum lam ⟨i.val, by omega⟩ -
        partialSum mu ⟨i.val, by omega⟩).toNat, ?_⟩
    have hcoeff : ∀ i : Fin (m - 1),
        (((partialSum lam ⟨i.val, by omega⟩ - partialSum mu ⟨i.val, by omega⟩).toNat : ℕ) : ℤ) =
          partialSum lam ⟨i.val, by omega⟩ - partialSum mu ⟨i.val, by omega⟩ := fun i ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (hps ⟨i.val, by omega⟩))
    ext j
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcoeff]
    have hsum_step : ∀ (k : GlWeight m) (j : Fin m),
        k j = partialSum k j - if h : 0 < j.val then partialSum k ⟨j.val - 1, by omega⟩ else 0 := by
      intro k j
      unfold partialSum
      split_ifs with hj
      · have hfilt : Finset.univ.filter (fun x : Fin m ↦ x ≤ j) =
            insert j (Finset.univ.filter (fun x : Fin m ↦ x ≤ ⟨j.val - 1, by omega⟩)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_iff_val_le_val, Fin.ext_iff]; omega
        have hnot : j ∉ Finset.univ.filter (fun x : Fin m ↦ x ≤ ⟨j.val - 1, by omega⟩) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
        rw [hfilt, Finset.sum_insert hnot]; ring
      · have hfilt : Finset.univ.filter (fun x : Fin m ↦ x ≤ j) = {j} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.le_iff_val_le_val, Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_singleton, sub_zero]
    have hpart_last : ∀ (k : GlWeight m), j.val = m - 1 → partialSum k j = weightSum k := by
      intro k hj
      unfold partialSum weightSum
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        Fin.le_iff_val_le_val]; omega
    have hdiff_sum : ∑ i : Fin (m - 1),
        (partialSum lam ⟨i.val, by omega⟩ - partialSum mu ⟨i.val, by omega⟩) * simpleRoot i j =
        (if h : j.val < m - 1 then
          partialSum lam j - partialSum mu j else 0) -
        (if h : 0 < j.val then
          partialSum lam ⟨j.val - 1, by omega⟩ - partialSum mu ⟨j.val - 1, by omega⟩ else 0) := by
      unfold simpleRoot
      have hsplit : ∀ i : Fin (m - 1),
          (partialSum lam ⟨i.val, by omega⟩ - partialSum mu ⟨i.val, by omega⟩) *
            (if (j : ℕ) = i.val then (1 : ℤ) else if (j : ℕ) = i.val + 1 then -1 else 0) =
          (if (j : ℕ) = i.val then
            partialSum lam ⟨i.val, by omega⟩ - partialSum mu ⟨i.val, by omega⟩ else 0) -
          (if (j : ℕ) = i.val + 1 then
            partialSum lam ⟨i.val, by omega⟩ - partialSum mu ⟨i.val, by omega⟩ else 0) := by
        intro i; split_ifs with h1 h2
        · omega
        · ring
        · ring
        · ring
      simp_rw [hsplit, Finset.sum_sub_distrib]
      congr 1
      · split_ifs with hlt
        · rw [Finset.sum_eq_single (⟨j.val, hlt⟩ : Fin (m - 1))]
          · simp
          · intro b _ hne
            simp only [show (j : ℕ) ≠ b.val from fun h ↦ hne (Fin.ext h.symm), ↓reduceIte]
          · simp
        · apply Finset.sum_eq_zero; intro b _
          simp only [show (j : ℕ) ≠ b.val by omega, ↓reduceIte]
      · split_ifs with hpos
        · rw [Finset.sum_eq_single (⟨j.val - 1, by omega⟩ : Fin (m - 1))]
          · split_ifs with h1
            · rfl
            · dsimp at h1; omega
          · intro b _ hne
            have hnb : (j : ℕ) ≠ b.val + 1 := fun h ↦ hne (Fin.ext (by dsimp; omega))
            simp only [hnb, ↓reduceIte]
          · simp
        · apply Finset.sum_eq_zero; intro b _
          have hnb : (j : ℕ) ≠ b.val + 1 := by omega
          simp only [hnb, ↓reduceIte]
    rw [hdiff_sum]
    have hlam := hsum_step lam j
    have hmu := hsum_step mu j
    by_cases hlt : j.val < m - 1
    · simp only [hlt, ↓reduceDIte]
      split_ifs at hlam hmu ⊢ <;> linarith
    · simp only [hlt, ↓reduceDIte]
      have hlast : j.val = m - 1 := by omega
      have hpl := hpart_last lam hlast
      have hpm := hpart_last mu hlast
      split_ifs at hlam hmu ⊢ <;> linarith

theorem dominanceLe_antisymm {m : ℕ} {a b : GlWeight m}
    (hab : DominanceLe a b) (hba : DominanceLe b a) : a = b := by
  rw [dominanceLe_iff_partialSums] at hab hba
  have hps : ∀ r : Fin m, partialSum a r = partialSum b r := fun r ↦
    le_antisymm (hab.right r) (hba.right r)
  ext j
  have hstep : ∀ (k : GlWeight m),
      k j = partialSum k j - if h : 0 < j.val then partialSum k ⟨j.val - 1, by omega⟩ else 0 := by
    intro k; unfold partialSum; split_ifs with hj
    · have hfilt : Finset.univ.filter (fun x : Fin m ↦ x ≤ j) =
          insert j (Finset.univ.filter (fun x : Fin m ↦ x ≤ ⟨j.val - 1, by omega⟩)) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_iff_val_le_val, Fin.ext_iff]; omega
      have hnot : j ∉ Finset.univ.filter (fun x : Fin m ↦ x ≤ ⟨j.val - 1, by omega⟩) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
      rw [hfilt, Finset.sum_insert hnot]; ring
    · have hfilt : Finset.univ.filter (fun x : Fin m ↦ x ≤ j) = {j} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_iff_val_le_val, Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_singleton, sub_zero]
  rw [hstep a, hstep b, hps j]
  split_ifs with hj
  · rw [hps ⟨j.val - 1, by omega⟩]
  · rfl

/-- A dominant weight $\lambda$ dominates $\nu$ if $\nu$ lies in the $S_m$-orbit of a dominant
weight $\mu \le \lambda$. -/
@[expose] def Dominates {m : ℕ} (lam nu : GlWeight m) : Prop :=
  ∃ σ : Equiv.Perm (Fin m), IsDominant (nu ∘ σ) ∧ DominanceLe (nu ∘ σ) lam

theorem dominates_refl {m : ℕ} {lam : GlWeight m} (hlam : IsDominant lam) :
    Dominates lam lam :=
  ⟨1, by simpa using hlam, dominanceLe_refl lam⟩

theorem dominates_comp_perm {m : ℕ} {lam nu : GlWeight m} (σ : Equiv.Perm (Fin m)) :
    Dominates lam (nu ∘ σ) ↔ Dominates lam nu := by
  constructor
  · rintro ⟨τ, hdom, hle⟩
    refine ⟨σ * τ, ?_, ?_⟩
    · have h : nu ∘ ⇑(σ * τ) = (nu ∘ σ) ∘ τ := by ext x; simp
      rw [h]; exact hdom
    · have h : nu ∘ ⇑(σ * τ) = (nu ∘ σ) ∘ τ := by ext x; simp
      rw [h]; exact hle
  · rintro ⟨τ, hdom, hle⟩
    refine ⟨σ⁻¹ * τ, ?_, ?_⟩
    · have h : (nu ∘ σ) ∘ ⇑(σ⁻¹ * τ) = nu ∘ τ := by ext x; simp
      rw [h]; exact hdom
    · have h : (nu ∘ σ) ∘ ⇑(σ⁻¹ * τ) = nu ∘ τ := by ext x; simp
      rw [h]; exact hle

/-- Sorting any weight `nu` into weakly decreasing order produces a permutation `σ` with
`IsDominant (nu ∘ σ)`. -/
theorem exists_perm_isDominant {m : ℕ} (nu : GlWeight m) :
    ∃ σ : Equiv.Perm (Fin m), IsDominant (nu ∘ σ) := by
  let f : Fin m → ℤᵒᵈ := fun j ↦ OrderDual.toDual (nu j)
  let σ : Equiv.Perm (Fin m) := Tuple.sort f
  refine ⟨σ, isDominant_iff_antitone.mpr ?_⟩
  intro a b hab
  exact Tuple.monotone_sort f hab

/-- If `ν` is any permutation of a dominant weight `μ`, then `ν ≤ μ` in dominance order. -/
theorem dominanceLe_of_perm_dominant {m : ℕ} {mu : GlWeight m} (hmu : IsDominant mu)
    (σ : Equiv.Perm (Fin m)) : DominanceLe (mu ∘ σ) mu := by
  rw [dominanceLe_iff_partialSums]
  refine ⟨weightSum_comp_perm mu σ, fun r ↦ ?_⟩
  unfold partialSum
  have hant : Antitone mu := isDominant_antitone hmu
  let S : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ j ≤ r)
  let T : Finset (Fin m) := S.image σ
  have hsumT : ∑ j ∈ S, mu (σ j) = ∑ x ∈ T, mu x := by
    rw [Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
  rw [show (∑ j ∈ S, (mu ∘ σ) j) = ∑ x ∈ T, mu x from hsumT]
  have hcard : T.card = S.card := Finset.card_image_of_injective S σ.injective
  have hdiff_card : (T \ S).card = (S \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T S
    have h2 := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm] at h2; omega
  have h1 : ∑ x ∈ T, mu x = ∑ x ∈ T \ S, mu x + ∑ x ∈ T ∩ S, mu x := by
    have hdisj : Disjoint (T \ S) (T ∩ S) := Finset.disjoint_sdiff_inter T S
    rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]
  have h2 : ∑ x ∈ S, mu x = ∑ x ∈ S \ T, mu x + ∑ x ∈ S ∩ T, mu x := by
    have hdisj : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_sdiff_inter S T
    rw [← Finset.sum_union hdisj, Finset.sdiff_union_inter]
  rw [h1, h2, Finset.inter_comm S T]
  have hle_out : ∑ x ∈ T \ S, mu x ≤ (T \ S).card • mu r := by
    calc ∑ x ∈ T \ S, mu x ≤ ∑ _x ∈ T \ S, mu r := by
          apply Finset.sum_le_sum; intro x hx
          have hnotS : ¬ x ≤ r := by
            intro hle
            exact (Finset.mem_sdiff.mp hx).right (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
          exact hant (le_of_lt (not_le.mp hnotS))
      _ = (T \ S).card • mu r := by simp
  have hge_in : (S \ T).card • mu r ≤ ∑ x ∈ S \ T, mu x := by
    calc (S \ T).card • mu r = ∑ _x ∈ S \ T, mu r := by simp
      _ ≤ ∑ x ∈ S \ T, mu x := by
          apply Finset.sum_le_sum; intro x hx
          have hS : x ≤ r := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).left).right
          exact hant hS
  linarith [hdiff_card ▸ hle_out]

theorem dominanceLe_of_dominates {m : ℕ} {lam nu : GlWeight m} (h : Dominates lam nu) :
    DominanceLe nu lam := by
  rcases h with ⟨σ, hdom, hle⟩
  have hperm : DominanceLe nu (nu ∘ σ) := by
    have h1 := dominanceLe_of_perm_dominant hdom σ⁻¹
    simpa [Function.comp_assoc] using h1
  exact dominanceLe_trans hperm hle

theorem dominates_trans {m : ℕ} {lam mu nu : GlWeight m}
    (h1 : Dominates lam mu) (h2 : Dominates mu nu) : Dominates lam nu := by
  rcases h2 with ⟨σ, hdomσ, hleσ⟩
  exact ⟨σ, hdomσ, dominanceLe_trans hleσ (dominanceLe_of_dominates h1)⟩

theorem weightSum_eq_of_dominates {m : ℕ} {lam nu : GlWeight m} (h : Dominates lam nu) :
    weightSum nu = weightSum lam :=
  (dominanceLe_iff_partialSums.mp (dominanceLe_of_dominates h)).left

/-- Every coordinate of a weight dominated by a dominant weight $\lambda$ lies between
$\lambda_{m-1}$ and $\lambda_0$. -/
theorem coord_bounds_of_dominates {m : ℕ} {lam nu : GlWeight m}
    (h : Dominates lam nu) (j : Fin m) :
    lam ⟨m - 1, by have := j.isLt; omega⟩ ≤ nu j ∧ nu j ≤ lam ⟨0, by have := j.isLt; omega⟩ := by
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rcases h with ⟨σ, hdom, hle⟩
  have hps := (dominanceLe_iff_partialSums.mp hle).right
  have hsum := (dominanceLe_iff_partialSums.mp hle).left
  have hant_nu : Antitone (nu ∘ σ) := isDominant_antitone hdom
  have h0_le : (nu ∘ σ) ⟨0, hm_pos⟩ ≤ lam ⟨0, hm_pos⟩ := by
    have h0 := hps ⟨0, hm_pos⟩
    unfold partialSum at h0
    have hf : ∀ (k : GlWeight m),
        ∑ x : Fin m with x ≤ ⟨0, hm_pos⟩, k x = k ⟨0, hm_pos⟩ := by
      intro k; rw [Finset.sum_eq_single (⟨0, hm_pos⟩ : Fin m)]
      · intro b hb hne; exfalso
        have hle0 : b.val ≤ 0 := (Finset.mem_filter.mp hb).right
        exact hne (Fin.ext (by dsimp; omega))
      · intro hnot; exfalso; exact hnot (by simp)
    rw [hf, hf] at h0; exact h0
  have hlast_ge : lam ⟨m - 1, by omega⟩ ≤ (nu ∘ σ) ⟨m - 1, by omega⟩ := by
    by_cases hm1 : m = 1
    · have heq : (⟨m - 1, by omega⟩ : Fin m) = ⟨0, hm_pos⟩ := Fin.ext (by omega)
      have hws : ∀ k : GlWeight m, weightSum k = k ⟨0, hm_pos⟩ := by
        intro k; unfold weightSum; rw [Finset.sum_eq_single (⟨0, hm_pos⟩ : Fin m)]
        · intro b _ hne; exfalso; exact hne (Fin.ext (by omega))
        · simp
      rw [heq, ← hws lam, ← hws (nu ∘ σ), hsum]
    · have hprev := hps ⟨m - 2, by omega⟩
      have hsplit : ∀ (k : GlWeight m),
          weightSum k = partialSum k ⟨m - 2, by omega⟩ + k ⟨m - 1, by omega⟩ := by
        intro k; unfold weightSum partialSum
        have huniv : (Finset.univ : Finset (Fin m)) =
            insert ⟨m - 1, by omega⟩
              (Finset.univ.filter fun x : Fin m ↦ x ≤ ⟨m - 2, by omega⟩) := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            Fin.ext_iff, Fin.le_iff_val_le_val, true_iff]; omega
        have hnot : (⟨m - 1, by omega⟩ : Fin m) ∉
            Finset.univ.filter (fun x : Fin m ↦ x ≤ ⟨m - 2, by omega⟩) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega
        conv_lhs => rw [huniv, Finset.sum_insert hnot]
        ring
      have h1 := hsplit (nu ∘ σ)
      have h2 := hsplit lam
      linarith
  have hupper : nu j ≤ (nu ∘ σ) ⟨0, hm_pos⟩ := by
    have h0le : (⟨0, hm_pos⟩ : Fin m) ≤ σ⁻¹ j := Fin.mk_le_mk.mpr (Nat.zero_le _)
    have := hant_nu h0le
    simpa [Function.comp] using this
  have hlower : (nu ∘ σ) ⟨m - 1, by omega⟩ ≤ nu j := by
    have hle_last : σ⁻¹ j ≤ ⟨m - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
    have := hant_nu hle_last
    simpa [Function.comp] using this
  exact ⟨hlast_ge.trans hlower, hupper.trans h0_le⟩

/-- The set of weights dominated by a dominant weight $\lambda$ is finite. -/
theorem finite_dominates {m : ℕ} {lam : GlWeight m} :
    Set.Finite {nu : GlWeight m | Dominates lam nu} := by
  by_cases hm : m = 0
  · subst hm; exact Set.toFinite _
  · let lo : ℤ := lam ⟨m - 1, by omega⟩
    let hi : ℤ := lam ⟨0, by omega⟩
    let box : Set (GlWeight m) := Set.pi Set.univ fun _ ↦ Set.Icc lo hi
    have hbox : box.Finite := Set.Finite.pi fun _ ↦ Set.finite_Icc lo hi
    refine hbox.subset fun nu hnu j _ ↦ ?_
    exact coord_bounds_of_dominates hnu j

/-- The finite set $\Pi(\lambda)$ of weights dominated by $\lambda$. -/
def dominatedFinset {m : ℕ} (lam : GlWeight m) : Finset (GlWeight m) :=
  (finite_dominates (lam := lam)).toFinset

@[simp]
theorem mem_dominatedFinset {m : ℕ} (lam : GlWeight m) {nu : GlWeight m} :
    nu ∈ dominatedFinset lam ↔ Dominates lam nu :=
  Set.Finite.mem_toFinset _

/-- The maximal $n$-bounded dominant weight $\lambda(K) = (n, \dots, n, K \bmod n, 0, \dots, 0)$
of total sum $K$ (for $0 \le K \le m n$). -/
@[expose] def maxWeight (m n K : ℕ) : GlWeight m :=
  fun j ↦
    if n = 0 then 0
    else if j.val < K / n then (n : ℤ)
    else if j.val = K / n then ((K % n : ℕ) : ℤ)
    else 0

theorem isDominant_maxWeight (m n K : ℕ) : IsDominant (maxWeight m n K) := by
  intro i
  unfold maxWeight
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hmod : K % n < n := Nat.mod_lt K (Nat.pos_of_ne_zero hn)
    split_ifs <;> omega

theorem isNBounded_maxWeight (m n K : ℕ) : IsNBounded n (maxWeight m n K) := by
  intro j; unfold maxWeight
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hmod : K % n < n := Nat.mod_lt K (Nat.pos_of_ne_zero hn)
    split_ifs <;> omega

theorem weightSum_maxWeight {m n K : ℕ} (hK : K ≤ m * n) :
    weightSum (maxWeight m n K) = (K : ℤ) := by
  unfold weightSum maxWeight
  by_cases hn : n = 0
  · subst hn; have : K = 0 := by omega
    subst this; simp
  · simp only [hn, ↓reduceIte]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hq_le : K / n ≤ m := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hK)
    have hmod_zero_of_eq : K / n = m → K % n = 0 := by
      intro hdiv
      have hdm := Nat.div_add_mod K n
      rw [hdiv, mul_comm] at hdm
      omega
    have hsum1 : ∑ j : Fin m, (if j.val < K / n then (n : ℤ)
        else if j.val = K / n then ((K % n : ℕ) : ℤ) else 0) =
        ∑ j : Fin m, (if j.val < K / n then (n : ℤ) else 0) +
        ∑ j : Fin m, (if j.val = K / n then ((K % n : ℕ) : ℤ) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> omega
    rw [hsum1]
    have hcard : (Finset.univ.filter (fun j : Fin m ↦ j.val < K / n)).card = K / n := by
      have hbi : Finset.univ.filter (fun j : Fin m ↦ j.val < K / n) =
          (Finset.range (K / n)).attach.image (fun x ↦ ⟨x.val, by
            have := Finset.mem_range.mp x.property; omega⟩) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hj; exact ⟨j.val, hj, rfl⟩
        · rintro ⟨a, ha, hja⟩; have := congrArg Fin.val hja; dsimp at this; omega
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hpart1 : ∑ j : Fin m, (if j.val < K / n then (n : ℤ) else 0) = (K / n : ℤ) * (n : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, hcard]; simp
    have hpart2 : ∑ j : Fin m, (if j.val = K / n then ((K % n : ℕ) : ℤ) else 0) =
        ((K % n : ℕ) : ℤ) := by
      by_cases hlt : K / n < m
      · rw [Finset.sum_eq_single (⟨K / n, hlt⟩ : Fin m)]
        · simp
        · intro b _ hne; simp only [show b.val ≠ K / n from fun h ↦ hne (Fin.ext h), ↓reduceIte]
        · simp
      · have heq : K / n = m := by omega
        rw [hmod_zero_of_eq heq]
        simp
    rw [hpart1, hpart2]
    have hdm : K / n * n + K % n = K := by rw [mul_comm]; exact Nat.div_add_mod K n
    exact_mod_cast hdm

/-- Key combinatorial equivalence of §4.4: for $0 \le K \le m n$, the $n$-bounded weights of sum
$K$ are precisely the weights dominated by `maxWeight m n K`. -/
theorem isNBounded_and_sum_iff_dominates_maxWeight {m n K : ℕ} (hK : K ≤ m * n)
    (nu : GlWeight m) :
    (IsNBounded n nu ∧ weightSum nu = (K : ℤ)) ↔ Dominates (maxWeight m n K) nu := by
  constructor
  · rintro ⟨hb, hsum⟩
    obtain ⟨σ, hdom⟩ := exists_perm_isDominant nu
    refine ⟨σ, hdom, ?_⟩
    rw [dominanceLe_iff_partialSums]
    refine ⟨by rw [weightSum_comp_perm, hsum, weightSum_maxWeight hK], fun r ↦ ?_⟩
    have hbσ : IsNBounded n (nu ∘ σ) := fun j ↦ hb (σ j)
    have hsumσ : weightSum (nu ∘ σ) = (K : ℤ) := by rw [weightSum_comp_perm, hsum]
    have hcard_r : (Finset.univ.filter (fun j : Fin m ↦ j ≤ r)).card = r.val + 1 := by
      have hbi : Finset.univ.filter (fun j : Fin m ↦ j ≤ r) =
          (Finset.range (r.val + 1)).attach.image (fun x ↦ ⟨x.val, by
            have := Finset.mem_range.mp x.property; omega⟩) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.le_iff_val_le_val]
        constructor
        · intro hj; exact ⟨j.val, by omega, rfl⟩
        · rintro ⟨a, ha, hja⟩; have := congrArg Fin.val hja; dsimp at this; omega
      rw [hbi, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    have hle_n : partialSum (nu ∘ σ) r ≤ ((r.val + 1 : ℕ) : ℤ) * (n : ℤ) := by
      unfold partialSum
      calc ∑ j : Fin m with j ≤ r, (nu ∘ σ) j
          ≤ ∑ _j : Fin m with _j ≤ r, (n : ℤ) :=
            Finset.sum_le_sum fun j _ ↦ (hbσ j).right
        _ = (Finset.univ.filter (fun j : Fin m ↦ j ≤ r)).card • (n : ℤ) := by simp
        _ = ((r.val + 1 : ℕ) : ℤ) * (n : ℤ) := by rw [hcard_r]; simp
    have hle_K : partialSum (nu ∘ σ) r ≤ (K : ℤ) := by
      rw [← hsumσ]
      unfold partialSum weightSum
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro j _ _; exact (hbσ j).left
    by_cases hn : n = 0
    · subst hn
      have hK0 : K = 0 := by omega
      subst hK0
      have hzero : ∀ j, nu (σ j) = 0 := fun j ↦ by have := hbσ j; dsimp at this; omega
      simp [partialSum, maxWeight, hzero]
    · have hmax_ps : partialSum (maxWeight m n K) r =
          min (((r.val + 1 : ℕ) : ℤ) * (n : ℤ)) (K : ℤ) := by
        unfold partialSum maxWeight
        simp only [hn, ↓reduceIte]
        have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        have hdm := Nat.div_add_mod K n
        have hmod := Nat.mod_lt K hn_pos
        by_cases hr : r.val < K / n
        · have hmin : min (((r.val + 1 : ℕ) : ℤ) * (n : ℤ)) (K : ℤ) =
              ((r.val + 1 : ℕ) : ℤ) * (n : ℤ) := min_eq_left (by
                have h1 : (r.val + 1) * n ≤ (K / n) * n := Nat.mul_le_mul_right n (by omega)
                rw [mul_comm] at hdm
                have : (r.val + 1) * n ≤ K := by omega
                exact_mod_cast this)
          rw [hmin]
          have heq : ∑ j : Fin m with j ≤ r,
              (if j.val < K / n then (n : ℤ) else if j.val = K / n then ↑(K % n) else 0) =
              ∑ _j : Fin m with _j ≤ r, (n : ℤ) := by
            apply Finset.sum_congr rfl; intro j hj
            have : j.val ≤ r.val := (Finset.mem_filter.mp hj).right
            simp only [show j.val < K / n by omega, ↓reduceIte]
          rw [heq, Finset.sum_const, hcard_r]; simp
        · have hmin : min (((r.val + 1 : ℕ) : ℤ) * (n : ℤ)) (K : ℤ) = (K : ℤ) :=
            min_eq_right (by
              have h1 : (K / n + 1) * n ≤ (r.val + 1) * n := Nat.mul_le_mul_right n (by omega)
              rw [add_mul, one_mul, mul_comm (K / n)] at h1
              have : K ≤ (r.val + 1) * n := by omega
              exact_mod_cast this)
          rw [hmin, ← weightSum_maxWeight hK]
          unfold weightSum maxWeight
          simp only [hn, ↓reduceIte]
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro j _ hjnot
          have hgt : r.val < j.val :=
            not_le.mp (fun hle ↦ hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
          simp only [show ¬ (j.val < K / n) by omega, show j.val ≠ K / n by omega, ↓reduceIte]
      rw [hmax_ps]
      exact le_min hle_n hle_K
  · intro hdom
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hcb := coord_bounds_of_dominates hdom j
      have hbm := isNBounded_maxWeight m n K
      exact ⟨(hbm ⟨m - 1, by omega⟩).left.trans hcb.left, hcb.right.trans (hbm ⟨0, hm_pos⟩).right⟩
    · rw [weightSum_eq_of_dominates hdom, weightSum_maxWeight hK]

/-- For a dominant weight $\lambda$, $\lambda + \alpha_i$ is never dominated by $\lambda$. -/
theorem not_dominates_add_simpleRoot {m : ℕ} {lam : GlWeight m}
    (i : Fin (m - 1)) : ¬ Dominates lam (lam + simpleRoot i) := by
  intro h
  have hle := dominanceLe_of_dominates h
  have hps := (dominanceLe_iff_partialSums.mp hle).right ⟨i.val, by omega⟩
  unfold partialSum at hps
  simp only [Pi.add_apply, Finset.sum_add_distrib] at hps
  have hsr := partialSum_simpleRoot i ⟨i.val, by omega⟩
  unfold partialSum at hsr
  simp only [↓reduceIte] at hsr
  rw [hsr] at hps
  linarith

/-- For a dominant weight $\lambda$, $\lambda - (\langle \lambda, \alpha_i \rangle + 1)\alpha_i$
lies in the $S_m$-orbit of $\lambda + \alpha_i$, hence is never dominated by $\lambda$. -/
theorem not_dominates_sub_pairing_succ_simpleRoot {m : ℕ} {lam : GlWeight m}
    (hlam : IsDominant lam) (i : Fin (m - 1)) :
    ¬ Dominates lam (lam - ((weightPairing lam i + 1).toNat : ℕ) • simpleRoot i) := by
  have hnn : 0 ≤ weightPairing lam i := sub_nonneg.mpr (hlam i)
  have htoNat : (((weightPairing lam i + 1).toNat : ℕ) : ℤ) = weightPairing lam i + 1 :=
    Int.toNat_of_nonneg (by omega)
  let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
  have hcomp : (lam - ((weightPairing lam i + 1).toNat : ℕ) • simpleRoot i) ∘ σ =
      lam + simpleRoot i := by
    ext j
    simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply]
    have hli := hlam i
    by_cases h1 : j = ⟨i.val, by omega⟩
    · subst h1
      have hσ : σ ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ := Equiv.swap_apply_left _ _
      rw [hσ]
      simp only [weightPairing, simpleRoot, Nat.add_eq_left, one_ne_zero, ↓reduceIte, mul_neg,
        mul_one]
      omega
    · by_cases h2 : j = ⟨i.val + 1, by omega⟩
      · subst h2
        have hσ : σ ⟨i.val + 1, by omega⟩ = ⟨i.val, by omega⟩ := Equiv.swap_apply_right _ _
        rw [hσ]
        simp only [weightPairing, simpleRoot, ↓reduceIte, mul_one]
        omega
      · have hσ : σ j = j := Equiv.swap_apply_of_ne_of_ne h1 h2
        rw [hσ]
        have hj1 : j.val ≠ i.val := fun h ↦ h1 (Fin.ext h)
        have hj2 : j.val ≠ i.val + 1 := fun h ↦ h2 (Fin.ext h)
        simp [simpleRoot, hj1, hj2]
  intro hdom
  have hdom' := (dominates_comp_perm σ).mpr hdom
  rw [hcomp] at hdom'
  exact not_dominates_add_simpleRoot i hdom'

/-- Strict height function $\mathrm{ht}(\nu) = \sum_{j=0}^{m-1} (m - j) \nu_j$, which increases by
$1$ when adding any simple root $\alpha_i$. -/
def weightHeight {m : ℕ} (nu : GlWeight m) : ℤ :=
  ∑ j : Fin m, ((m - j.val : ℕ) : ℤ) * nu j

@[simp]
theorem weightHeight_add {m : ℕ} (a b : GlWeight m) :
    weightHeight (a + b) = weightHeight a + weightHeight b := by
  simp [weightHeight, mul_add, Finset.sum_add_distrib]

@[simp]
theorem weightHeight_sub {m : ℕ} (a b : GlWeight m) :
    weightHeight (a - b) = weightHeight a - weightHeight b := by
  simp [weightHeight, mul_sub, Finset.sum_sub_distrib]

@[simp]
theorem weightHeight_simpleRoot {m : ℕ} (i : Fin (m - 1)) :
    weightHeight (simpleRoot i) = 1 := by
  unfold weightHeight simpleRoot
  have ha : (⟨i.val, by omega⟩ : Fin m) ≠ ⟨i.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [Finset.sum_eq_add (a := ⟨i.val, by omega⟩) (b := ⟨i.val + 1, by omega⟩) ha]
  · simp only [show i.val + 1 ≠ i.val by omega, ↓reduceIte, mul_one, mul_neg]
    have h1 : (m - i.val : ℕ) = (m - (i.val + 1) : ℕ) + 1 := by omega
    rw [h1]; push_cast; ring
  · intro c _ hne
    have h1 : (c : ℕ) ≠ i.val := fun h ↦ hne.left (Fin.ext h)
    have h2 : (c : ℕ) ≠ i.val + 1 := fun h ↦ hne.right (Fin.ext h)
    simp [h1, h2]
  · simp
  · simp

theorem finite_nBoundedSum (m n K_deg : ℕ) :
    {ν : GlWeight m | IsNBounded n ν ∧ weightSum ν = K_deg}.Finite :=
  (Set.Finite.pi (ι := Fin m) fun _ ↦ Set.finite_Icc (0 : ℤ) n).subset fun _ h j _ ↦ h.left j

/-- Finite set of $n$-bounded weights of coordinate sum $K$. -/
def nBoundedSumFinset (m n K_deg : ℕ) : Finset (GlWeight m) :=
  (finite_nBoundedSum m n K_deg).toFinset

@[simp]
theorem mem_nBoundedSumFinset {m n K_deg : ℕ} {ν : GlWeight m} :
    ν ∈ nBoundedSumFinset m n K_deg ↔ IsNBounded n ν ∧ weightSum ν = K_deg :=
  Set.Finite.mem_toFinset _

theorem nBoundedSumFinset_eq_dominatedFinset {m n K_deg : ℕ} (hK : K_deg ≤ m * n) :
    nBoundedSumFinset m n K_deg = dominatedFinset (maxWeight m n K_deg) := by
  ext ν
  rw [mem_nBoundedSumFinset, mem_dominatedFinset]
  exact isNBounded_and_sum_iff_dominates_maxWeight hK ν

end GlWeights

/-! ### 2. $K$-Linear Quotient Categories -/

section LinearQuotient

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Inductive closure of a morphism predicate under $0$, $+$, negation, scalar multiplication,
and left/right composition. -/
inductive LinearIdealGen (K : Type w) [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : ∀ {X Y : C}, (X ⟶ Y) → Prop
  | of {X Y : C} {f : X ⟶ Y} : P f → LinearIdealGen K P f
  | zero (X Y : C) : LinearIdealGen K P (0 : X ⟶ Y)
  | add {X Y : C} {f g : X ⟶ Y} :
      LinearIdealGen K P f → LinearIdealGen K P g → LinearIdealGen K P (f + g)
  | neg {X Y : C} {f : X ⟶ Y} :
      LinearIdealGen K P f → LinearIdealGen K P (-f)
  | smul {X Y : C} (c : K) {f : X ⟶ Y} :
      LinearIdealGen K P f → LinearIdealGen K P (c • f)
  | comp_left {X Y Z : C} (h : X ⟶ Y) {f : Y ⟶ Z} :
      LinearIdealGen K P f → LinearIdealGen K P (h ≫ f)
  | comp_right {X Y Z : C} {f : X ⟶ Y} (h : Y ⟶ Z) :
      LinearIdealGen K P f → LinearIdealGen K P (f ≫ h)

/-- Congruence relation induced by `LinearIdealGen K P`. -/
def linearIdealRel (K : Type w) [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : HomRel C :=
  fun _ _ f g ↦ LinearIdealGen K P (f - g)

instance instCongruenceLinearIdealRel (K : Type w) [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : Congruence (linearIdealRel K P) where
  equivalence :=
    { refl := fun f ↦ by simpa [linearIdealRel] using LinearIdealGen.zero _ _
      symm := fun {f g} h ↦ by
        have := LinearIdealGen.neg h
        simpa [linearIdealRel, neg_sub] using this
      trans := fun {f g h} h1 h2 ↦ by
        have := LinearIdealGen.add h1 h2
        simpa [linearIdealRel, sub_add_sub_cancel] using this }
  comp_left := fun f _ _ h ↦ by
    have := LinearIdealGen.comp_left f h
    simpa [linearIdealRel, Preadditive.comp_sub] using this
  comp_right := fun g h ↦ by
    have := LinearIdealGen.comp_right g h
    simpa [linearIdealRel, Preadditive.sub_comp] using this

theorem linearIdealRel_add (K : Type w) [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) ⦃X Y : C⦄ (f₁ f₂ g₁ g₂ : X ⟶ Y)
    (hf : linearIdealRel K P f₁ f₂) (hg : linearIdealRel K P g₁ g₂) :
    linearIdealRel K P (f₁ + g₁) (f₂ + g₂) := by
  have h := LinearIdealGen.add hf hg
  have heq : (f₁ - f₂) + (g₁ - g₂) = (f₁ + g₁) - (f₂ + g₂) := by abel
  rwa [heq] at h

theorem linearIdealRel_smul (K : Type w) [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) (c : K) ⦃X Y : C⦄ (f₁ f₂ : X ⟶ Y)
    (hf : linearIdealRel K P f₁ f₂) :
    linearIdealRel K P (c • f₁) (c • f₂) := by
  have h := LinearIdealGen.smul c hf
  rwa [smul_sub] at h

/-- The $K$-linear quotient category `C / ⟨P⟩`. -/
abbrev LinearIdealQuot (K : Type w) [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : Type u :=
  CategoryTheory.Quotient (linearIdealRel K P)

/-- The canonical projection functor `C ⥤ LinearIdealQuot K P`. -/
abbrev toLinearQuot (K : Type w) [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : C ⥤ LinearIdealQuot K P :=
  CategoryTheory.Quotient.functor (linearIdealRel K P)

instance instPreadditiveLinearIdealQuot (K : Type w) [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : Preadditive (LinearIdealQuot K P) :=
  CategoryTheory.Quotient.preadditive (linearIdealRel K P) (linearIdealRel_add K P)

instance instAdditiveToLinearQuot (K : Type w) [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : (toLinearQuot K P).Additive :=
  CategoryTheory.Quotient.functor_additive (linearIdealRel K P) (linearIdealRel_add K P)

instance instLinearLinearIdealQuot (K : Type w) [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : Linear K (LinearIdealQuot K P) :=
  CategoryTheory.Quotient.linear K (linearIdealRel K P) (linearIdealRel_smul K P)

instance instLinearToLinearQuot (K : Type w) [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) : (toLinearQuot K P).Linear K :=
  CategoryTheory.Quotient.linear_functor K (linearIdealRel K P) (linearIdealRel_smul K P)

theorem toLinearQuot_map_eq_zero {K : Type w} [CommRing K] [Linear K C]
    {P : ∀ {X Y : C}, (X ⟶ Y) → Prop} {X Y : C} {f : X ⟶ Y} (hf : P f) :
    (toLinearQuot K P).map f = 0 := by
  rw [← (toLinearQuot K P).map_zero]
  dsimp only [toLinearQuot]
  rw [CategoryTheory.Quotient.functor_map_eq_iff]
  simpa [linearIdealRel] using LinearIdealGen.of hf

theorem map_eq_zero_of_linearIdealGen {K : Type w} [CommRing K] [Linear K C]
    {P : ∀ {X Y : C}, (X ⟶ Y) → Prop} {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (F : C ⥤ D) [F.Additive] [F.Linear K]
    (hP : ∀ {X Y : C} {f : X ⟶ Y}, P f → F.map f = 0)
    {X Y : C} {f : X ⟶ Y} (hf : LinearIdealGen K P f) : F.map f = 0 := by
  induction hf with
  | of h => exact hP h
  | zero _ _ => exact F.map_zero _ _
  | add _ _ ih1 ih2 => rw [F.map_add, ih1, ih2, add_zero]
  | neg _ ih => rw [F.map_neg, ih, neg_zero]
  | smul c _ ih => rw [F.map_smul, ih, smul_zero]
  | comp_left h _ ih => rw [F.map_comp, ih, Limits.comp_zero]
  | comp_right h _ ih => rw [F.map_comp, ih, Limits.zero_comp]

/-- Universal property of `LinearIdealQuot K P`: any $K$-linear functor vanishing on `P`
factors uniquely through `toLinearQuot K P`. -/
@[expose] def LinearIdealQuot.lift {K : Type w} [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (F : C ⥤ D) [F.Additive] [F.Linear K]
    (hP : ∀ {X Y : C} {f : X ⟶ Y}, P f → F.map f = 0) :
    LinearIdealQuot K P ⥤ D :=
  CategoryTheory.Quotient.lift (linearIdealRel K P) F fun _ _ f g hfg ↦
    sub_eq_zero.mp <| by rw [← F.map_sub]; exact map_eq_zero_of_linearIdealGen F hP hfg

theorem LinearIdealQuot.lift_map_toLinearQuot {K : Type w} [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (F : C ⥤ D) [F.Additive] [F.Linear K]
    (hP : ∀ {X Y : C} {f : X ⟶ Y}, P f → F.map f = 0) {X Y : C} (f : X ⟶ Y) :
    (LinearIdealQuot.lift (K := K) P F hP).map ((toLinearQuot K P).map f) = F.map f := rfl

instance LinearIdealQuot.lift_additive {K : Type w} [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (F : C ⥤ D) [F.Additive] [F.Linear K]
    (hP : ∀ {X Y : C} {f : X ⟶ Y}, P f → F.map f = 0) :
    (LinearIdealQuot.lift (K := K) P F hP).Additive where
  map_add {X Y f g} := by
    obtain ⟨f', rfl⟩ := (toLinearQuot K P).map_surjective f
    obtain ⟨g', rfl⟩ := (toLinearQuot K P).map_surjective g
    rw [← (toLinearQuot K P).map_add, lift_map_toLinearQuot, lift_map_toLinearQuot,
      lift_map_toLinearQuot, F.map_add]
    rfl

instance LinearIdealQuot.lift_linear {K : Type w} [CommRing K] [Linear K C]
    (P : ∀ {X Y : C}, (X ⟶ Y) → Prop) {D : Type*} [Category* D] [Preadditive D] [Linear K D]
    (F : C ⥤ D) [F.Additive] [F.Linear K]
    (hP : ∀ {X Y : C} {f : X ⟶ Y}, P f → F.map f = 0) :
    (LinearIdealQuot.lift (K := K) P F hP).Linear K where
  map_smul {X Y f c} := by
    obtain ⟨f', rfl⟩ := (toLinearQuot K P).map_surjective f
    rw [← (toLinearQuot K P).map_smul, lift_map_toLinearQuot, lift_map_toLinearQuot, F.map_smul]
    rfl

end LinearQuotient

end Papers.arxiv_1210_6437

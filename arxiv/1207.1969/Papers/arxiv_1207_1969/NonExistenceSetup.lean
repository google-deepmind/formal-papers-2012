module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Bagheri Gh., Diane Donovan, E. S.
   Mahmoodian, "On the existence of 3-way k-homogeneous Latin trades", arXiv:1207.1969,
   https://arxiv.org/abs/1207.1969v1. Original paper copyright (c) 2012 the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.LatinTrade

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Setup and Normalization for `(3, 4, 6)` and `(3, 4, 7)` Non-Existence

Shared normalization, zero-entry alignment, transposition, and block-counting lemmas for `3`-way
`4`-homogeneous Latin trades of order `m ≥ 4`, supporting `NonExistenceFourSixSeven`, together with
double-counting helpers `sum_card_inter_eq`, `sum_le_mul_card`, `mul_card_le_sum`, and
`eq_of_sum_eq_mul_card`.
-/

public section
namespace Papers.arxiv_1207_1969
open LatinTrade

/-- A `3`-way partial Latin array on `Fin m`. -/
@[nolint defsWithUnderscore]
abbrev Trade (m : ℕ) := Fin 3 → Fin m → Fin m → Option (Fin m)
/-- Normalization: `0` occurs at `(i, j)` in some component iff `i, j < 4` and `i ≠ j`. -/
@[nolint defsWithUnderscore]
abbrev NormZeros {m : ℕ} [NeZero m] (T : Trade m) : Prop :=
  ∀ i j : Fin m, (∃ r : Fin 3, T r i j = some 0) ↔ i.val < 4 ∧ j.val < 4 ∧ i.val ≠ j.val

private lemma card_filter_prod_fst {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ((s ×ˢ t).filter fun p ↦ P p.1 p.2).card = ∑ a ∈ s, (t.filter (P a)).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
private lemma card_filter_prod_snd {α β : Type*} (s : Finset α) (t : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ((s ×ˢ t).filter fun p ↦ P p.1 p.2).card = ∑ b ∈ t, (s.filter fun a ↦ P a b).card := by
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
/-- Double counting of `∑ a ∈ I, (F a ∩ A).card` by swapping sums over `I` and `A`. -/
lemma sum_card_inter_eq {α β : Type*} [DecidableEq β] (I : Finset α) (A : Finset β)
    (F : α → Finset β) [∀ b, DecidablePred fun a ↦ b ∈ F a] :
    ∑ a ∈ I, (F a ∩ A).card = ∑ b ∈ A, (I.filter fun a ↦ b ∈ F a).card := by
  classical
  have hc : ∀ a ∈ I, (A.filter fun b ↦ b ∈ F a).card = (F a ∩ A).card := fun a _ ↦ by
    congr 1; ext b; simp [Finset.mem_inter, and_comm]
  rw [← Finset.sum_congr rfl hc, ← card_filter_prod_fst I A (fun a b ↦ b ∈ F a),
    card_filter_prod_snd I A (fun a b ↦ b ∈ F a)]
/-- Upper bound `∑ x ∈ s, f x ≤ s.card * b` from a pointwise bound `f x ≤ b`. -/
lemma sum_le_mul_card {α : Type*} (s : Finset α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ s, f x ≤ b) : ∑ x ∈ s, f x ≤ s.card * b :=
  (Finset.sum_le_sum h).trans (by rw [Finset.sum_const, smul_eq_mul])
/-- Lower bound `s.card * b ≤ ∑ x ∈ s, f x` from a pointwise bound `b ≤ f x`. -/
lemma mul_card_le_sum {α : Type*} (s : Finset α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ s, b ≤ f x) : s.card * b ≤ ∑ x ∈ s, f x := by
  simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum h
/-- Equality `f x = b` for `x ∈ s` when `f ≤ b` on `s` and `∑ x ∈ s, f x = s.card * b`. -/
lemma eq_of_sum_eq_mul_card {α : Type*} {s : Finset α} {f : α → ℕ} {b : ℕ}
    (hle : ∀ x ∈ s, f x ≤ b) (hsum : ∑ x ∈ s, f x = s.card * b) {x : α} (hx : x ∈ s) :
    f x = b := by
  classical
  have he := Finset.add_sum_erase s f hx
  have hr := (sum_le_mul_card (s.erase x) f b
    fun y hy ↦ hle y (Finset.mem_of_mem_erase hy)).trans_eq (by rw [Finset.card_erase_of_mem hx])
  have hmul : (s.card - 1) * b + b = s.card * b := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨x, hx⟩)]
  have := hle x hx; omega

private lemma exists_perm_of_card_eq {α : Type*} [Finite α] {A B : Finset α}
    (h : A.card = B.card) : ∃ e : Equiv.Perm α, ∀ x, e x ∈ B ↔ x ∈ A := by
  classical
  let _ := Fintype.ofFinite α
  let e₁ : {x : α // x ∈ A} ≃ {y : α // y ∈ B} := Fintype.equivOfCardEq (by simp [h])
  let e₂ : {x : α // x ∉ A} ≃ {y : α // y ∉ B} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_subtype_compl, h])
  exact ⟨⟨fun x ↦ if hx : x ∈ A then (e₁ ⟨x, hx⟩).1 else (e₂ ⟨x, hx⟩).1,
      fun y ↦ if hy : y ∈ B then (e₁.symm ⟨y, hy⟩).1 else (e₂.symm ⟨y, hy⟩).1,
      fun x ↦ by by_cases hx : x ∈ A <;> simp [hx, (e₁ ⟨x, _⟩).2, (e₂ ⟨x, _⟩).2],
      fun y ↦ by by_cases hy : y ∈ B <;> simp [hy, (e₁.symm ⟨y, _⟩).2, (e₂.symm ⟨y, _⟩).2]⟩,
    fun x ↦ by by_cases hx : x ∈ A <;> simp [hx, (e₁ ⟨x, _⟩).2, (e₂ ⟨x, _⟩).2]⟩
private def liftFin4Perm {m : ℕ} (hm : 4 ≤ m) (τ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin m) where
  toFun x := if hx : x.val < 4 then ⟨(τ ⟨x.val, hx⟩).val, by omega⟩ else x
  invFun x := if hx : x.val < 4 then ⟨(τ.symm ⟨x.val, hx⟩).val, by omega⟩ else x
  left_inv x := by by_cases hx : x.val < 4 <;> simp [hx, (τ ⟨x.val, _⟩).isLt]
  right_inv x := by by_cases hx : x.val < 4 <;> simp [hx, (τ.symm ⟨x.val, _⟩).isLt]
private lemma liftFin4Perm_val_lt_iff {m : ℕ} (hm : 4 ≤ m) (τ : Equiv.Perm (Fin 4)) (x : Fin m) :
    (liftFin4Perm hm τ x).val < 4 ↔ x.val < 4 := by
  by_cases hx : x.val < 4 <;> simp [liftFin4Perm, hx, (τ ⟨x.val, _⟩).isLt]
private lemma isHomogeneousLatinTrade_comp_perm {ι α : Type*} [Fintype α] {k : ℕ}
    {T : ι → α → α → Option α} (hT : IsHomogeneousLatinTrade k T) (eR eC : Equiv.Perm α) :
    IsHomogeneousLatinTrade k (fun r i j ↦ T r (eR i) (eC j)) := by
  convert hT.comp_equiv eR eC (Equiv.refl α) using 1; ext r i j; simp

/-- Transpose of a partial Latin trade `T` obtained by swapping rows and columns. -/
@[expose, nolint defsWithUnderscore]
def transposeTrade {ι α : Type*} (T : ι → α → α → Option α) :
    ι → α → α → Option α :=
  fun r i j ↦ T r j i
/-- Transposing a `k`-homogeneous Latin trade preserves `k`-homogeneity. -/
lemma isHomogeneousLatinTrade_transpose {ι α : Type*} [Fintype α] {k : ℕ}
    {T : ι → α → α → Option α} (hT : IsHomogeneousLatinTrade k T) :
    IsHomogeneousLatinTrade k (transposeTrade T) := by
  rw [isHomogeneousLatinTrade_iff]
  refine ⟨⟨fun r ↦ ?_, fun r₁ r₂ i j ↦ hT.isLatinTrade.isSome_iff r₁ r₂ j i,
      fun r₁ r₂ hr i j s hs ↦ hT.isLatinTrade.ne_of_ne hr hs,
      fun r₁ r₂ i ↦ ?_, fun r₁ r₂ j ↦ ?_⟩,
    hT.le_card, fun r i ↦ hT.col_card r i, fun r j ↦ hT.row_card r j, fun r s ↦ ?_⟩
  · have hP := isPartialLatinSquare_iff.mp (hT.isLatinTrade.isPartialLatinSquare r)
    exact isPartialLatinSquare_iff.mpr ⟨hP.2, hP.1⟩
  · ext s; simpa [transposeTrade, mem_partialRowSymbols_iff, mem_partialColSymbols_iff] using
      Set.ext_iff.mp (hT.isLatinTrade.partialColSymbols_eq r₁ r₂ i) s
  · ext s; simpa [transposeTrade, mem_partialRowSymbols_iff, mem_partialColSymbols_iff] using
      Set.ext_iff.mp (hT.isLatinTrade.partialRowSymbols_eq r₁ r₂ j) s
  · classical
    rw [← hT.sym_card_classical r s]
    convert (Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
      (fun q hq ↦ ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩) :
      (Finset.univ.filter fun p : α × α ↦ transposeTrade T r p.1 p.2 = some s).card =
        (Finset.univ.filter fun p : α × α ↦ T r p.1 p.2 = some s).card) using 1 <;>
      congr 1 <;> apply Finset.filter_congr_decidable
/-- Row symbol finset of `transposeTrade T r` equals the column symbol finset of `T r`. -/
lemma partialRowSymbolFinset_transpose {ι α : Type*} [Fintype α] [DecidableEq α]
    (T : ι → α → α → Option α) (r : ι) (i : α) :
    partialRowSymbolFinset (transposeTrade T r) i = partialColSymbolFinset (T r) i := by
  ext s; simp [transposeTrade]
/-- Column symbol finset of `transposeTrade T r` equals the row symbol finset of `T r`. -/
lemma partialColSymbolFinset_transpose {ι α : Type*} [Fintype α] [DecidableEq α]
    (T : ι → α → α → Option α) (r : ι) (j : α) :
    partialColSymbolFinset (transposeTrade T r) j = partialRowSymbolFinset (T r) j := by
  ext s; simp [transposeTrade]

/-- Finset of indices `i : Fin m` with `i.val < 4`. -/
@[expose, nolint defsWithUnderscore]
def idxLt4 (m : ℕ) : Finset (Fin m) := Finset.univ.filter fun i ↦ i.val < 4
/-- Finset of indices `i : Fin m` with `4 ≤ i.val`. -/
@[expose, nolint defsWithUnderscore]
def idxGe4 (m : ℕ) : Finset (Fin m) := Finset.univ.filter fun i ↦ 4 ≤ i.val
/-- Cardinality of `idxLt4 m` when `4 ≤ m`. -/
lemma card_idxLt4 {m : ℕ} (hm : 4 ≤ m) : (idxLt4 m).card = 4 := by
  symm; rw [← Finset.card_fin 4]
  exact Finset.card_bij (fun i _ ↦ Fin.castLE hm i)
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i.isLt]⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
/-- Partition of `Finset.univ.filter P` along `idxLt4 m` and `idxGe4 m`. -/
lemma card_filter_lt4_add_ge4 (m : ℕ) (P : Fin m → Prop) [DecidablePred P] :
    ((idxLt4 m).filter P).card + ((idxGe4 m).filter P).card = (Finset.univ.filter P).card := by
  have hdisj : Disjoint ((idxLt4 m).filter P) ((idxGe4 m).filter P) :=
    Finset.disjoint_left.mpr fun x hx hy ↦ by
      simp only [idxLt4, idxGe4, Finset.mem_filter] at hx hy; omega
  have hunion : (idxLt4 m).filter P ∪ (idxGe4 m).filter P = Finset.univ.filter P := by
    ext x; by_cases hx : x.val < 4 <;>
      simp [idxLt4, idxGe4, hx, Nat.not_le_of_gt, Nat.le_of_not_lt]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]
/-- Cardinality of `idxGe4 m` when `4 ≤ m`. -/
lemma card_idxGe4 {m : ℕ} (hm : 4 ≤ m) : (idxGe4 m).card = m - 4 := by
  have h := card_filter_lt4_add_ge4 m (fun _ ↦ True)
  simp only [Finset.filter_true, Finset.card_fin, card_idxLt4 hm] at h; omega

/-- If `T r i j = some u`, then `u ∈ partialRowSymbolFinset (T 0) i`. -/
lemma mem_rowSym_of_eq {m : ℕ} {T : Trade m} (hT : IsHomogeneousLatinTrade 4 T)
    {r : Fin 3} {i j u : Fin m} (h : T r i j = some u) : u ∈ partialRowSymbolFinset (T 0) i :=
  mem_partialRowSymbolFinset_iff.mpr (mem_partialRowSymbols_iff.mp
    (hT.isLatinTrade.partialRowSymbols_eq r 0 i ▸ mem_partialRowSymbols_iff.mpr ⟨j, h⟩))
/-- If `T r i j = some u`, then `u ∈ partialColSymbolFinset (T 0) j`. -/
lemma mem_colSym_of_eq {m : ℕ} {T : Trade m} (hT : IsHomogeneousLatinTrade 4 T)
    {r : Fin 3} {i j u : Fin m} (h : T r i j = some u) : u ∈ partialColSymbolFinset (T 0) j :=
  mem_partialColSymbolFinset_iff.mpr (mem_partialColSymbols_iff.mp
    (hT.isLatinTrade.partialColSymbols_eq r 0 j ▸ mem_partialColSymbols_iff.mpr ⟨i, h⟩))
/-- Transposition preserves `NormZeros`. -/
lemma normZeros_transpose {m : ℕ} [NeZero m] {T : Trade m} (h0 : NormZeros T) :
    NormZeros (transposeTrade T) :=
  fun a b ↦ by simp [transposeTrade, h0 b a, and_left_comm, ne_comm]

private lemma row_unique_miss_zero {m : ℕ} [NeZero m] {T : Trade m} (hm : 4 ≤ m)
    (hT : IsHomogeneousLatinTrade 4 T)
    (hbounds : ∀ r i j, T r i j = some 0 → i.val < 4 ∧ j.val < 4)
    (hrow_ex : ∀ r (i : Fin m), i.val < 4 → ∃! j : Fin m, T r i j = some 0) (i : Fin 4) :
    ∃! j : Fin 4, ∀ r : Fin 3, T r (Fin.castLE hm i) (Fin.castLE hm j) ≠ some 0 := by
  let zeroCols : Finset (Fin 4) := Finset.univ.filter fun j ↦
    ∃ r : Fin 3, T r (Fin.castLE hm i) (Fin.castLE hm j) = some 0
  let colOf : Fin 3 → Fin m := fun r ↦ (hrow_ex r (Fin.castLE hm i) i.isLt).choose
  have hcol_spec : ∀ r, T r (Fin.castLE hm i) (colOf r) = some 0 :=
    fun r ↦ (hrow_ex r (Fin.castLE hm i) i.isLt).choose_spec.1
  have hz_card : zeroCols.card = 3 := by
    symm; rw [← Finset.card_fin 3]
    exact Finset.card_bij (fun r _ ↦ ⟨(colOf r).val, (hbounds r _ _ (hcol_spec r)).2⟩)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, by
        have hlt : (colOf r).val < 4 := (hbounds r _ _ (hcol_spec r)).2
        rw [show Fin.castLE hm ⟨(colOf r).val, hlt⟩ = colOf r from Fin.ext rfl]
        exact hcol_spec r⟩⟩)
      (fun r₁ _ r₂ _ heq ↦ by
        by_contra hne
        have heq' : colOf r₁ = colOf r₂ := Fin.ext (congrArg (Fin.val : Fin 4 → ℕ) heq)
        exact hT.isLatinTrade.ne_of_ne hne (hcol_spec r₁) (heq' ▸ hcol_spec r₂))
      (fun j hj ↦ by
        obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hj).2
        have hu := (hrow_ex r (Fin.castLE hm i) i.isLt).choose_spec.2 (Fin.castLE hm j) hr
        exact ⟨r, Finset.mem_univ r, Fin.ext (congrArg (Fin.val : Fin m → ℕ) hu.symm)⟩)
  have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ zeroCols)
  rw [Finset.card_fin, hz_card] at hsub
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ \ zeroCols).card = 1)
  refine ⟨j₀, fun r hr ↦ (Finset.mem_sdiff.mp (hj₀ ▸ Finset.mem_singleton_self j₀)).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, hr⟩⟩), fun j hj ↦ ?_⟩
  have hj_m : j ∈ Finset.univ \ zeroCols := Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ _, fun hm ↦ let ⟨r, hr⟩ := (Finset.mem_filter.mp hm).2; hj r hr⟩
  rwa [hj₀, Finset.mem_singleton] at hj_m

/-- Each symbol `u` appears in `4` columns of component `0` of a `4`-homogeneous trade. -/
lemma norm_card_col_contains {m : ℕ} {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (u : Fin m) :
    (Finset.univ.filter fun j ↦ u ∈ partialColSymbolFinset (T 0) j).card = 4 := by
  classical
  rw [← hT.sym_card 0 u]; symm
  have hP0 := isPartialLatinSquare_iff.mp (hT.isLatinTrade.isPartialLatinSquare 0)
  exact Finset.card_bij (fun p _ ↦ p.2)
    (fun p hp ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, mem_partialColSymbolFinset_iff.mpr ⟨p.1, (Finset.mem_filter.mp hp).2⟩⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ Prod.ext (hP0.2 p₁.2 p₁.1 p₂.1 u
      (Finset.mem_filter.mp hp₁).2 (heq ▸ (Finset.mem_filter.mp hp₂).2)) heq)
    (fun j hj ↦ let ⟨i, hi⟩ := mem_partialColSymbolFinset_iff.mp (Finset.mem_filter.mp hj).2
      ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)

/-- Every `(3, 4, m)` trade can be row/column-permuted to satisfy `NormZeros`. -/
lemma exists_normalized_three_four {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) :
    ∃ T' : Trade m, IsHomogeneousLatinTrade 4 T' ∧ NormZeros T' := by
  classical
  have hm : 4 ≤ m := by simpa using hT.le_card
  have hR₀_card : (Finset.univ.filter fun i : Fin m ↦ 0 ∈ partialRowSymbolFinset (T 0) i).card =
      4 := by
    simpa [partialColSymbolFinset_transpose] using
      norm_card_col_contains (isHomogeneousLatinTrade_transpose hT) 0
  obtain ⟨eR, heR⟩ := exists_perm_of_card_eq ((card_idxLt4 hm).trans hR₀_card.symm)
  obtain ⟨eC₁, heC₁⟩ :=
    exists_perm_of_card_eq ((card_idxLt4 hm).trans (norm_card_col_contains hT 0).symm)
  let T₁ : Trade m := fun r i j ↦ T r (eR i) (eC₁ j)
  have hT₁ : IsHomogeneousLatinTrade 4 T₁ := isHomogeneousLatinTrade_comp_perm hT eR eC₁
  have hT₁_bounds : ∀ r i j, T₁ r i j = some 0 → i.val < 4 ∧ j.val < 4 := fun r i j hij ↦ by
    obtain ⟨j', hj'⟩ := mem_partialRowSymbolFinset_iff.mp (mem_rowSym_of_eq hT₁ hij)
    obtain ⟨i', hi'⟩ := mem_partialColSymbolFinset_iff.mp (mem_colSym_of_eq hT₁ hij)
    exact ⟨(Finset.mem_filter.mp ((heR i).mp (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mem_partialRowSymbolFinset_iff.mpr ⟨eC₁ j', hj'⟩⟩))).2,
      (Finset.mem_filter.mp ((heC₁ j).mp (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, mem_partialColSymbolFinset_iff.mpr ⟨eR i', hi'⟩⟩))).2⟩
  have h_ex : ∀ (T' : Trade m), IsHomogeneousLatinTrade 4 T' →
      (∀ i : Fin m, i.val < 4 → (0 : Fin m) ∈ partialRowSymbolFinset (T' 0) i) →
      ∀ r (i : Fin m), i.val < 4 → ∃! j : Fin m, T' r i j = some 0 :=
    fun T' hT' hmem r i hi ↦ by
      obtain ⟨j, hj⟩ := mem_partialRowSymbols_iff.mp
        ((hT'.isLatinTrade.partialRowSymbols_eq r 0 i).symm ▸
          mem_partialRowSymbols_iff.mpr (mem_partialRowSymbolFinset_iff.mp (hmem i hi)))
      have hP := isPartialLatinSquare_iff.mp (hT'.isLatinTrade.isPartialLatinSquare r)
      exact ⟨j, hj, fun j' hj' ↦ hP.1 i j' j 0 hj' hj⟩
  have hT₁_row_ex := h_ex T₁ hT₁ fun i hi ↦ by
    obtain ⟨j₀, hj₀⟩ := mem_partialRowSymbolFinset_iff.mp ((Finset.mem_filter.mp
      ((heR i).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩))).2)
    exact mem_partialRowSymbolFinset_iff.mpr ⟨eC₁.symm j₀, by simpa [T₁] using hj₀⟩
  have hT₁_col_ex := h_ex (transposeTrade T₁)
    (isHomogeneousLatinTrade_transpose hT₁) fun j hj ↦ by
      obtain ⟨i₀, hi₀⟩ := mem_partialColSymbolFinset_iff.mp ((Finset.mem_filter.mp
        ((heC₁ j).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))).2)
      rw [partialRowSymbolFinset_transpose]
      exact mem_partialColSymbolFinset_iff.mpr ⟨eR.symm i₀, by simpa [T₁] using hi₀⟩
  have hT₁_row_miss := row_unique_miss_zero hm hT₁ hT₁_bounds hT₁_row_ex
  have hT₁_col_miss : ∀ j : Fin 4, ∃! i : Fin 4,
      ∀ r : Fin 3, T₁ r (Fin.castLE hm i) (Fin.castLE hm j) ≠ some 0 := fun j ↦ by
    simpa [transposeTrade] using row_unique_miss_zero hm (isHomogeneousLatinTrade_transpose hT₁)
      (fun r a b hab ↦ (hT₁_bounds r b a hab).symm) hT₁_col_ex j
  let τFun : Fin 4 → Fin 4 := fun i ↦ (hT₁_row_miss i).choose
  let τ := Equiv.ofBijective τFun ((Finite.injective_iff_bijective).mp fun i₁ i₂ heq ↦
    ((hT₁_col_miss (τFun i₁)).choose_spec.2 i₁ (hT₁_row_miss i₁).choose_spec.1).trans
      ((hT₁_col_miss (τFun i₁)).choose_spec.2 i₂
        (heq ▸ (hT₁_row_miss i₂).choose_spec.1)).symm)
  let eC₂ := liftFin4Perm hm τ
  refine ⟨fun r i j ↦ T₁ r i (eC₂ j),
    isHomogeneousLatinTrade_comp_perm hT₁ (Equiv.refl (Fin m)) eC₂, fun i j ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨r, hr⟩; have hb := hT₁_bounds r i (eC₂ j) hr
    refine ⟨hb.1, (liftFin4Perm_val_lt_iff hm τ j).mp hb.2, fun hval ↦ ?_⟩
    have heC : eC₂ j = Fin.castLE hm (τFun ⟨i.val, hb.1⟩) := by
      ext; simp [eC₂, liftFin4Perm, show j.val < 4 from hval ▸ hb.1, hval, τ]
    have hr' : T₁ r (Fin.castLE hm ⟨i.val, hb.1⟩) (Fin.castLE hm (τFun ⟨i.val, hb.1⟩)) =
        some 0 := by
      rwa [← show i = Fin.castLE hm ⟨i.val, hb.1⟩ from Fin.ext rfl, ← heC]
    exact (hT₁_row_miss ⟨i.val, hb.1⟩).choose_spec.1 r hr'
  · rintro ⟨hi_lt, hj_lt, hne⟩; by_contra hnone; push Not at hnone
    have hmiss : ∀ r : Fin 3,
        T₁ r (Fin.castLE hm ⟨i.val, hi_lt⟩) (Fin.castLE hm (τ ⟨j.val, hj_lt⟩)) ≠ some 0 :=
      fun r ↦ by
        rw [show (Fin.castLE hm ⟨i.val, hi_lt⟩ : Fin m) = i from Fin.ext rfl,
          show Fin.castLE hm (τ ⟨j.val, hj_lt⟩) = eC₂ j from
            Fin.ext (by simp [eC₂, liftFin4Perm, hj_lt])]
        exact hnone r
    exact hne (congrArg Fin.val
      (τ.injective ((hT₁_row_miss ⟨i.val, hi_lt⟩).choose_spec.2 (τ ⟨j.val, hj_lt⟩) hmiss))).symm

/-- Every off-diagonal cell in the top-left `4 × 4` block of a normalized trade is filled. -/
lemma norm_offDiag_isSome {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T) {i j : Fin m}
    (hi : i.val < 4) (hj : j.val < 4) (hne : i ≠ j) : (T 0 i j).isSome := by
  obtain ⟨r, hr⟩ := (h0 i j).mpr ⟨hi, hj, Fin.val_ne_of_ne hne⟩
  exact (hT.isLatinTrade.isSome_iff r 0 i j).mp (Option.isSome_iff_exists.mpr ⟨0, hr⟩)
/-- Symbol `0` occurs in row `i` whenever `i.val < 4`. -/
lemma norm_zero_mem_row {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T) {i : Fin m} (hi : i.val < 4) :
    (0 : Fin m) ∈ partialRowSymbolFinset (T 0) i := by
  have hm : 4 ≤ m := by simpa using hT.le_card
  let j : Fin m := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  obtain ⟨r, hr⟩ := (h0 i j).mpr ⟨hi, by dsimp only [j]; split_ifs <;> simp,
    by dsimp only [j]; split_ifs with h <;> simp [h]⟩
  exact mem_rowSym_of_eq hT hr
/-- Symbol `0` does not occur in column `j` when `4 ≤ j.val`. -/
lemma norm_zero_not_mem_col_ge {m : ℕ} [NeZero m] {T : Trade m} (h0 : NormZeros T)
    {j : Fin m} (hj : 4 ≤ j.val) : (0 : Fin m) ∉ partialColSymbolFinset (T 0) j :=
  fun hm ↦ by
    obtain ⟨i, hi⟩ := mem_partialColSymbolFinset_iff.mp hm
    have hb := (h0 i j).mp ⟨0, hi⟩; omega
/-- Each row `i` with `i.val < 4` contains `3` nonzero symbols. -/
lemma norm_card_row_erase_zero {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T) {i : Fin m} (hi : i.val < 4) :
    ((partialRowSymbolFinset (T 0) i).erase 0).card = 3 := by
  rw [Finset.card_erase_of_mem (norm_zero_mem_row hT h0 hi),
    card_partialRowSymbolFinset (hT.isLatinTrade.isPartialLatinSquare 0) i, hT.row_card 0 i]
/-- Each column `j` with `j.val < 4` contains `3` nonzero symbols. -/
lemma norm_card_col_erase_zero {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T) {j : Fin m} (hj : j.val < 4) :
    ((partialColSymbolFinset (T 0) j).erase 0).card = 3 := by
  rw [← partialRowSymbolFinset_transpose]
  exact norm_card_row_erase_zero
    (isHomogeneousLatinTrade_transpose hT) (normZeros_transpose h0) hj
/-- Any symbol `u` in row `i` appears in `3` distinct columns `jCol r` across components `r`. -/
lemma norm_row_sym_cols {m : ℕ} {T : Trade m} (hT : IsHomogeneousLatinTrade 4 T)
    {i u : Fin m} (hu : u ∈ partialRowSymbolFinset (T 0) i) :
    ∃ jCol : Fin 3 → Fin m, Function.Injective jCol ∧
      (∀ r, T r i (jCol r) = some u) ∧ ∀ r j, T r i j = some u → j = jCol r := by
  classical
  have hex : ∀ r : Fin 3, ∃ j, T r i j = some u := fun r ↦ mem_partialRowSymbols_iff.mp
    ((hT.isLatinTrade.partialRowSymbols_eq r 0 i).symm ▸
      mem_partialRowSymbols_iff.mpr (mem_partialRowSymbolFinset_iff.mp hu))
  let jCol : Fin 3 → Fin m := fun r ↦ (hex r).choose
  have hj : ∀ r, T r i (jCol r) = some u := fun r ↦ (hex r).choose_spec
  exact ⟨jCol, fun r₁ r₂ heq ↦ by
      by_contra hne; exact hT.isLatinTrade.ne_of_ne hne (hj r₁) (heq ▸ hj r₂),
    hj, fun r j hTij ↦ (isPartialLatinSquare_iff.mp
      (hT.isLatinTrade.isPartialLatinSquare r)).1 i j _ u hTij (hj r)⟩
/-- If `((idxLt4 m).filter fun i ↦ (T 0 i i).isSome).card = 0`, all top-left diagonal cells
are empty. -/
lemma norm_diag_empty_of_card_zero {m : ℕ} {T : Trade m}
    (ht0 : ((idxLt4 m).filter fun i ↦ (T 0 i i).isSome).card = 0)
    (i : Fin m) (hi : i.val < 4) : ¬ (T 0 i i).isSome := fun hsome ↦ by
  have hpos : 0 < ((idxLt4 m).filter fun i ↦ (T 0 i i).isSome).card :=
    Finset.card_pos.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hsome⟩⟩
  omega

/-- Block-counting identities for a normalized `(3, 4, m)` homogeneous Latin trade. -/
lemma norm_block_counting {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T) :
    let t := ((idxLt4 m).filter fun i ↦ (T 0 i i).isSome).card
    let b := ((idxLt4 m ×ˢ idxGe4 m).filter fun p ↦ (T 0 p.1 p.2).isSome).card
    let c := ((idxGe4 m ×ˢ idxGe4 m).filter fun p ↦ (T 0 p.1 p.2).isSome).card
    12 + t + b = 16 ∧ b + c = 4 * (m - 4) ∧ c ≤ (m - 4) * (m - 4) := by
  intro t b c; have hm : 4 ≤ m := by simpa using hT.le_card
  let a := ((idxLt4 m ×ˢ idxLt4 m).filter fun p ↦ (T 0 p.1 p.2).isSome).card
  have ha_eq : a = 12 + t := by
    rw [show a = ∑ i ∈ idxLt4 m, ((idxLt4 m).filter fun j ↦ (T 0 i j).isSome).card from
      card_filter_prod_fst (idxLt4 m) (idxLt4 m) (fun i j ↦ (T 0 i j).isSome)]
    have hc : ∀ i ∈ idxLt4 m, ((idxLt4 m).filter fun j ↦ (T 0 i j).isSome).card =
        3 + if (T 0 i i).isSome then 1 else 0 := fun i hi ↦ by
      have hsub : (idxLt4 m).erase i ⊆ (idxLt4 m).filter fun j ↦ (T 0 i j).isSome :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hj,
          norm_offDiag_isSome hT h0 (Finset.mem_filter.mp hi).2
            (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
            (Finset.mem_erase.mp hj).1.symm⟩
      by_cases hd : (T 0 i i).isSome
      · have heq : (idxLt4 m).filter (fun j ↦ (T 0 i j).isSome) = idxLt4 m :=
          Finset.filter_true_of_mem fun j hj ↦ by
            rcases eq_or_ne j i with rfl | h
            · exact hd
            · exact (Finset.mem_filter.mp (hsub (Finset.mem_erase.mpr ⟨h, hj⟩))).2
        simp [heq, hd, card_idxLt4 hm]
      · have heq : (idxLt4 m).filter (fun j ↦ (T 0 i j).isSome) = (idxLt4 m).erase i :=
          Finset.eq_of_subset_of_card_le (fun j hj ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ hd (h ▸ (Finset.mem_filter.mp hj).2), (Finset.mem_filter.mp hj).1⟩)
            (Finset.card_le_card hsub)
        simp [heq, hd, Finset.card_erase_of_mem hi, card_idxLt4 hm]
    rw [Finset.sum_congr rfl hc, Finset.sum_add_distrib, Finset.sum_const, card_idxLt4 hm,
      smul_eq_mul, ← Finset.sum_filter (p := fun i ↦ (T 0 i i).isSome) (f := fun _ ↦ 1),
      Finset.sum_const, smul_eq_mul, mul_one]
  have hab : a + b = 16 := by
    dsimp only [a, b]
    rw [card_filter_prod_fst (idxLt4 m) (idxLt4 m) (fun i j ↦ (T 0 i j).isSome),
      card_filter_prod_fst (idxLt4 m) (idxGe4 m) (fun i j ↦ (T 0 i j).isSome),
      ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦
        (card_filter_lt4_add_ge4 m _).trans (hT.row_card 0 i),
      Finset.sum_const, card_idxLt4 hm, smul_eq_mul]
  have hbc : b + c = 4 * (m - 4) := by
    dsimp only [b, c]
    rw [card_filter_prod_snd (idxLt4 m) (idxGe4 m) (fun i j ↦ (T 0 i j).isSome),
      card_filter_prod_snd (idxGe4 m) (idxGe4 m) (fun i j ↦ (T 0 i j).isSome),
      ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦
        (card_filter_lt4_add_ge4 m _).trans (hT.col_card 0 j),
      Finset.sum_const, card_idxGe4 hm, smul_eq_mul, mul_comm]
  exact ⟨by omega, hbc, (Finset.card_le_card (Finset.filter_subset _ _)).trans
    (by rw [Finset.card_product, card_idxGe4 hm])⟩

/-- An empty-diagonal row `i` (`i.val < 4`) has a unique filled cell with `4 ≤ j.val`. -/
lemma norm_row_unique_ge_of_diag_empty {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T) {i : Fin m}
    (hi : i.val < 4) (hdiag : ¬ (T 0 i i).isSome) :
    ∃! j : Fin m, 4 ≤ j.val ∧ (T 0 i j).isSome := by
  let Slt := (idxLt4 m).filter fun j : Fin m ↦ (T 0 i j).isSome
  let Sge := (idxGe4 m).filter fun j : Fin m ↦ (T 0 i j).isSome
  have hm : 4 ≤ m := by simpa using hT.le_card
  have hSlt_eq : Slt = (idxLt4 m).erase i := by
    ext j
    simp only [Slt, idxLt4, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hl, hs⟩ ↦ ⟨fun heq ↦ hdiag (heq ▸ hs), hl⟩,
      fun ⟨hn, hl⟩ ↦ ⟨hl, norm_offDiag_isSome hT h0 hi hl hn.symm⟩⟩
  have hi_mem : i ∈ idxLt4 m := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have htot := card_filter_lt4_add_ge4 m (fun j ↦ (T 0 i j).isSome)
  rw [hT.row_card 0 i] at htot; dsimp only [Slt] at hSlt_eq
  rw [hSlt_eq, Finset.card_erase_of_mem hi_mem, card_idxLt4 hm] at htot
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by dsimp only [Sge]; omega : Sge.card = 1)
  have hj₀_m := Finset.mem_filter.mp (hj₀ ▸ Finset.mem_singleton_self j₀)
  refine ⟨j₀, ⟨(Finset.mem_filter.mp hj₀_m.1).2, hj₀_m.2⟩, fun j hj ↦ ?_⟩
  have hj_m : j ∈ Sge := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.1⟩, hj.2⟩
  rwa [hj₀, Finset.mem_singleton] at hj_m

/-- Nonzero symbol image of a filled cell `(i, j)` across a subset `S` of components. -/
lemma cell_image_non_zero {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) {i j : Fin m} (hfill : (T 0 i j).isSome)
    (S : Finset (Fin 3)) (hno0 : ∀ r ∈ S, T r i j ≠ some 0) :
    ∃ img : Finset (Fin m), img.card = S.card ∧
      img ⊆ (partialRowSymbolFinset (T 0) i).erase 0 ∧
      img ⊆ (partialColSymbolFinset (T 0) j).erase 0 ∧
      ∀ u ∈ img, ∃ r ∈ S, T r i j = some u := by
  classical
  have hsome : ∀ r : Fin 3, ∃ s, T r i j = some s := fun r ↦
    Option.isSome_iff_exists.mp ((hT.isLatinTrade.isSome_iff 0 r i j).mp hfill)
  let f : Fin 3 → Fin m := fun r ↦ (hsome r).choose
  have hf_spec : ∀ r, T r i j = some (f r) := fun r ↦ (hsome r).choose_spec
  have hf_inj : Function.Injective f := fun r₁ r₂ heq ↦ by
    by_contra hne; exact hT.isLatinTrade.ne_of_ne hne (hf_spec r₁) (heq ▸ hf_spec r₂)
  exact ⟨S.image f, Finset.card_image_of_injective S hf_inj,
    fun s hs ↦ let ⟨r, hr, hrf⟩ := Finset.mem_image.mp hs; Finset.mem_erase.mpr
      ⟨fun h ↦ hno0 r hr ((hrf.trans h) ▸ hf_spec r), hrf ▸ mem_rowSym_of_eq hT (hf_spec r)⟩,
    fun s hs ↦ let ⟨r, hr, hrf⟩ := Finset.mem_image.mp hs; Finset.mem_erase.mpr
      ⟨fun h ↦ hno0 r hr ((hrf.trans h) ▸ hf_spec r), hrf ▸ mem_colSym_of_eq hT (hf_spec r)⟩,
    fun _ hu ↦ let ⟨r, hr, hru⟩ := Finset.mem_image.mp hu; ⟨r, hr, hru ▸ hf_spec r⟩⟩
/-- A filled cell `(i, j)` (`i.val < 4`) avoiding `0` covers all nonzero symbols of row `i`. -/
lemma norm_cell_no_zero_covers_row {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T) {i j : Fin m}
    (hi : i.val < 4) (hfill : (T 0 i j).isSome) (hno0 : ∀ r : Fin 3, T r i j ≠ some 0) :
    (partialRowSymbolFinset (T 0) i).erase 0 ⊆ partialColSymbolFinset (T 0) j ∧
    ∀ u ∈ (partialRowSymbolFinset (T 0) i).erase 0, ∃ r₀ : Fin 3, T r₀ i j = some u := by
  obtain ⟨img, hcard, hsubR, hsubC, hex⟩ := cell_image_non_zero hT hfill Finset.univ
    fun r _ ↦ hno0 r
  have heq : img = (partialRowSymbolFinset (T 0) i).erase 0 := Finset.eq_of_subset_of_card_le
    hsubR (by rw [hcard, Finset.card_fin, norm_card_row_erase_zero hT h0 hi])
  exact ⟨fun s hs ↦ Finset.mem_of_mem_erase (hsubC (heq.symm ▸ hs)),
    fun u hu ↦ let ⟨r₀, _, hr₀⟩ := hex u (heq.symm ▸ hu); ⟨r₀, hr₀⟩⟩
/-- An empty-diagonal row `i` (`i.val < 4`) has a filled cell `(i, j)` (`4 ≤ j.val`) whose
column covers all nonzero symbols of row `i`. -/
lemma norm_row_diag_empty_col_cover {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T) {i : Fin m}
    (hi : i.val < 4) (hdiag : ¬ (T 0 i i).isSome) :
    ∃ j : Fin m, 4 ≤ j.val ∧ (T 0 i j).isSome ∧
      (partialRowSymbolFinset (T 0) i).erase 0 ⊆ partialColSymbolFinset (T 0) j := by
  obtain ⟨j, hj, _⟩ := norm_row_unique_ge_of_diag_empty hT h0 hi hdiag
  exact ⟨j, hj.1, hj.2, (norm_cell_no_zero_covers_row hT h0 hi hj.2
    fun r hr ↦ by have hb := (h0 i j).mp ⟨r, hr⟩; omega).1⟩

/-- Every nonzero symbol `u ≠ 0` in an empty-diagonal row `i` (`i.val < 4`) occurs twice in the
first `4` columns across the `3` components. -/
lemma norm_row_occ_of_diag_empty {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T) {i : Fin m}
    (hi : i.val < 4) (hdiag : ¬ (T 0 i i).isSome) {u : Fin m} (hu : u ≠ 0) :
    (((Finset.univ : Finset (Fin 3)) ×ˢ idxLt4 m).filter fun q ↦ T q.1 i q.2 = some u).card =
      if u ∈ partialRowSymbolFinset (T 0) i then 2 else 0 := by
  classical
  by_cases hmem : u ∈ partialRowSymbolFinset (T 0) i
  · simp only [hmem, ↓reduceIte]
    obtain ⟨j₀, hj₀_spec, hj₀_uniq⟩ := norm_row_unique_ge_of_diag_empty hT h0 hi hdiag
    obtain ⟨r₀, hr₀_eq⟩ := (norm_cell_no_zero_covers_row hT h0 hi hj₀_spec.2
      fun r hr ↦ by have hb := (h0 i j₀).mp ⟨r, hr⟩; omega).2 u
      (Finset.mem_erase.mpr ⟨hu, hmem⟩)
    obtain ⟨jCol, _, hjCol_spec, hjCol_uniq⟩ := norm_row_sym_cols hT hmem
    rw [← show (Finset.univ.erase r₀ : Finset (Fin 3)).card = 2 by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]]; symm
    refine Finset.card_bij (fun r _ ↦ (r, jCol r))
      (fun r hr ↦ ?_) (fun _ _ _ _ heq ↦ (Prod.mk.inj heq).1) (fun q hq ↦ ?_)
    · have hj_ne : jCol r ≠ j₀ := fun heq ↦
        hT.isLatinTrade.ne_of_ne (Finset.mem_erase.mp hr).1 (heq ▸ hjCol_spec r) hr₀_eq
      have hj_lt : (jCol r).val < 4 := by
        by_contra hge; push Not at hge
        exact hj_ne (hj₀_uniq _ ⟨hge, (hT.isLatinTrade.isSome_iff r 0 i _).mp
          (Option.isSome_iff_exists.mpr ⟨u, hjCol_spec r⟩)⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩⟩, hjCol_spec r⟩
    · obtain ⟨_, hq_eq⟩ := Finset.mem_filter.mp hq
      have hq_ne : q.1 ≠ r₀ := fun heq ↦ by
        have heq_j := (isPartialLatinSquare_iff.mp (hT.isLatinTrade.isPartialLatinSquare r₀)).1
          i q.2 j₀ u (heq ▸ hq_eq) hr₀_eq
        have hjq := (Finset.mem_filter.mp
          (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2).2
        omega
      exact ⟨q.1, Finset.mem_erase.mpr ⟨hq_ne, Finset.mem_univ _⟩,
        Prod.ext rfl (hjCol_uniq q.1 q.2 hq_eq).symm⟩
  · simp only [hmem, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun _ _ hq_eq ↦ hmem (mem_rowSym_of_eq hT hq_eq)

/-- When all top-left diagonal cells are empty, each `u ≠ 0` occurs in equally many rows `< 4`
and columns `< 4`. -/
lemma norm_row_count_eq_col_count {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T)
    (hdiag : ∀ i : Fin m, i.val < 4 → ¬ (T 0 i i).isSome) {u : Fin m} (hu : u ≠ 0) :
    ((idxLt4 m).filter fun i ↦ u ∈ partialRowSymbolFinset (T 0) i).card =
      ((idxLt4 m).filter fun j ↦ u ∈ partialColSymbolFinset (T 0) j).card := by
  classical
  have sum_eq : ∀ (T' : Trade m), IsHomogeneousLatinTrade 4 T' → NormZeros T' →
      (∀ i : Fin m, i.val < 4 → ¬ (T' 0 i i).isSome) →
      ((idxLt4 m ×ˢ ((Finset.univ : Finset (Fin 3)) ×ˢ idxLt4 m)).filter
        fun p ↦ T' p.2.1 p.1 p.2.2 = some u).card =
      2 * ((idxLt4 m).filter fun i ↦ u ∈ partialRowSymbolFinset (T' 0) i).card :=
    fun T' hT' h0' hd' ↦ by
      rw [card_filter_prod_fst (idxLt4 m) ((Finset.univ : Finset (Fin 3)) ×ˢ idxLt4 m)
        (fun i q ↦ T' q.1 i q.2 = some u)]
      have hc : ∀ i ∈ idxLt4 m, (((Finset.univ : Finset (Fin 3)) ×ˢ idxLt4 m).filter
            fun q ↦ T' q.1 i q.2 = some u).card =
          if u ∈ partialRowSymbolFinset (T' 0) i then 2 else 0 := fun i hi ↦
        norm_row_occ_of_diag_empty hT' h0' (Finset.mem_filter.mp hi).2
          (hd' i (Finset.mem_filter.mp hi).2) hu
      rw [Finset.sum_congr rfl hc, ← Finset.sum_filter
        (p := fun i ↦ u ∈ partialRowSymbolFinset (T' 0) i) (f := fun _ ↦ 2),
        Finset.sum_const, smul_eq_mul, mul_comm]
  have hbij : ((idxLt4 m ×ˢ ((Finset.univ : Finset (Fin 3)) ×ˢ idxLt4 m)).filter
      fun p ↦ T p.2.1 p.1 p.2.2 = some u).card =
      ((idxLt4 m ×ˢ ((Finset.univ : Finset (Fin 3)) ×ˢ idxLt4 m)).filter
        fun p ↦ transposeTrade T p.2.1 p.1 p.2.2 = some u).card :=
    Finset.card_bij (fun p _ ↦ (p.2.2, (p.2.1, p.1)))
      (fun p hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun _ _ _ _ h ↦ by
        simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.2 (Prod.ext h.2.1 h.1))
      (fun q hq ↦ by
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨(q.2.2, (q.2.1, q.1)), ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩, rfl⟩)
  have hr1 := sum_eq T hT h0 hdiag
  have hr2 := sum_eq (transposeTrade T) (isHomogeneousLatinTrade_transpose hT)
    (normZeros_transpose h0) hdiag
  simp only [partialRowSymbolFinset_transpose] at hr2; omega

/-- Total incidence count of nonzero symbols across rows `i` with `i.val < 4` equals `12`. -/
lemma norm_sum_row_counts {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T) :
    ∑ u ∈ (Finset.univ : Finset (Fin m)).erase 0,
        ((idxLt4 m).filter fun i ↦ u ∈ partialRowSymbolFinset (T 0) i).card = 12 := by
  classical
  have hm : 4 ≤ m := by simpa using hT.le_card
  rw [← sum_card_inter_eq (idxLt4 m) ((Finset.univ : Finset (Fin m)).erase 0)
    (partialRowSymbolFinset (T 0)), Finset.sum_congr rfl fun i hi ↦ by
      rw [show partialRowSymbolFinset (T 0) i ∩ (Finset.univ : Finset (Fin m)).erase 0 =
          (partialRowSymbolFinset (T 0) i).erase 0 by
        ext u; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_univ]; tauto,
        norm_card_row_erase_zero hT h0 (Finset.mem_filter.mp hi).2],
    Finset.sum_const, card_idxLt4 hm, smul_eq_mul]

/-- When top-left diagonal cells are empty and each `j ∈ idxGe4 m` has `≤ 2` filled cells in
`idxLt4 m`, each nonzero symbol `u ≠ 0` occurs in at most `2` rows of `idxLt4 m`. -/
lemma norm_row_sym_count_le_two {m : ℕ} [NeZero m] {T : Trade m}
    (hT : IsHomogeneousLatinTrade 4 T) (h0 : NormZeros T)
    (hdiag : ∀ i : Fin m, i.val < 4 → ¬ (T 0 i i).isSome)
    (hcol_le2 : ∀ j ∈ idxGe4 m, ((idxLt4 m).filter fun i ↦ (T 0 i j).isSome).card ≤ 2)
    {u : Fin m} (hu : u ≠ 0) :
    ((idxLt4 m).filter fun i ↦ u ∈ partialRowSymbolFinset (T 0) i).card ≤ 2 := by
  classical
  let R := partialRowSymbolFinset (T 0); let C := partialColSymbolFinset (T 0)
  let c : Fin m → Fin m := fun i ↦
    if hi : i.val < 4 then (norm_row_diag_empty_col_cover hT h0 hi (hdiag i hi)).choose else i
  have hc_spec : ∀ i : Fin m, i.val < 4 →
      4 ≤ (c i).val ∧ (T 0 i (c i)).isSome ∧ (R i).erase 0 ⊆ C (c i) := fun i hi ↦ by
    have hsp := (norm_row_diag_empty_col_cover hT h0 hi (hdiag i hi)).choose_spec
    rwa [show c i = (norm_row_diag_empty_col_cover hT h0 hi (hdiag i hi)).choose by simp [c, hi]]
  let Su := (idxLt4 m).filter fun i ↦ u ∈ R i
  by_contra hgt; have hge3 : 3 ≤ Su.card := by dsimp only [Su, R]; omega
  have hnc := (norm_row_count_eq_col_count hT h0 hdiag hu).symm
  have himg_ge2 : 2 ≤ (Su.image c).card := by
    by_contra himg_lt; obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < Su.card)
    have hpos := Finset.card_pos.mpr ⟨c i₀, Finset.mem_image_of_mem c hi₀⟩
    obtain ⟨jstar, hjstar⟩ := Finset.card_eq_one.mp (by omega : (Su.image c).card = 1)
    obtain ⟨i₁, hi₁, rfl⟩ := Finset.mem_image.mp (hjstar ▸ Finset.mem_singleton_self jstar)
    have hci₁_ge : c i₁ ∈ idxGe4 m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hc_spec i₁ (Finset.mem_filter.mp (Finset.mem_filter.mp hi₁).1).2).1⟩
    have hsub : Su ⊆ (idxLt4 m).filter fun i ↦ (T 0 i (c i₁)).isSome := fun i hi ↦ by
      have himg_i := hjstar ▸ Finset.mem_image_of_mem c hi
      rw [Finset.mem_singleton] at himg_i
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
        himg_i ▸ (hc_spec i (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2).2.1⟩
    have hle := (Finset.card_le_card hsub).trans (hcol_le2 (c i₁) hci₁_ge); omega
  have hge_cols := himg_ge2.trans (Finset.card_le_card (fun j hj ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; have hi_mem := Finset.mem_filter.mp hi
    have hi_lt : i.val < 4 := (Finset.mem_filter.mp hi_mem.1).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hc_spec i hi_lt).1⟩,
      (hc_spec i hi_lt).2.2 (Finset.mem_erase.mpr ⟨hu, hi_mem.2⟩)⟩ :
    Su.image c ⊆ (idxGe4 m).filter fun j ↦ u ∈ C j))
  have htot := card_filter_lt4_add_ge4 m (fun j ↦ u ∈ partialColSymbolFinset (T 0) j)
  rw [norm_card_col_contains hT u] at htot; dsimp only [Su, R, C] at *; omega

/-- Lower bound `(m - 5) * (m - 4) + 2` on the `(idxGe4 m) × (idxGe4 m)` filled block forces each
column `j ∈ idxGe4 m` to contain at most `2` filled cells in `idxLt4 m`. -/
lemma norm_col_ge_le2 {m : ℕ} {T : Trade m} (hT : IsHomogeneousLatinTrade 4 T)
    (hm4 : 4 ≤ m)
    (hbound : (m - 5) * (m - 4) + 2 ≤
      ((idxGe4 m ×ˢ idxGe4 m).filter fun p ↦ (T 0 p.1 p.2).isSome).card)
    {j : Fin m} (hj : j ∈ idxGe4 m) :
    ((idxLt4 m).filter fun i ↦ (T 0 i j).isSome).card ≤ 2 := by
  have hsum_le := (card_filter_prod_snd (idxGe4 m) (idxGe4 m) (fun i j ↦ (T 0 i j).isSome)).symm
  have hj_sum := Finset.add_sum_erase (idxGe4 m)
    (fun j' ↦ ((idxGe4 m).filter fun i ↦ (T 0 i j').isSome).card) hj
  have hrest_le := (sum_le_mul_card ((idxGe4 m).erase j)
    (fun j' ↦ ((idxGe4 m).filter fun i ↦ (T 0 i j').isSome).card) (m - 4) fun _ _ ↦
      (Finset.card_le_card (Finset.filter_subset _ _)).trans
        (le_of_eq (card_idxGe4 hm4))).trans_eq (by
    rw [Finset.card_erase_of_mem hj, card_idxGe4 hm4, show m - 4 - 1 = m - 5 by omega])
  have htot := card_filter_lt4_add_ge4 m (fun i ↦ (T 0 i j).isSome)
  rw [hT.col_card 0 j] at htot; omega

end Papers.arxiv_1207_1969

end

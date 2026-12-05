module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lemire, Owen Kaser, "Strongly
   universal string hashing is fast", arXiv:1202.4961, https://arxiv.org/abs/1202.4961, DOI:
   https://doi.org/10.1093/comjnl/bxt070. Original paper copyright (c) 2012 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Probability.HashFamily
public import CslibFrontier.Probability.PairwiseIndependentHash
public import CslibFrontier.Probability.UniversalHash
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Probability.PairwiseIndependentHash.Shift
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundations, Section 1 Examples, Stinson's Bound, and Finite-Field Multilinear Families

This module formalizes the foundational hashing properties and counterexamples in Section 1
and Section 2 of Daniel Lemire and Owen Kaser, "Strongly universal
string hashing is fast" (`arXiv:1202.4961`), reusing `Cslib.Probability.IsPairwiseIndependentHash`,
`Cslib.Probability.IsUniversalHash`, and `Cslib.Probability.IsTwoUniversal`.

## Main definitions

* `Papers.arxiv_1202_4961.NonZeroEndingString`: variable-length strings of bounded length not
  ending with `0`, with injective zero-padding (`zeroPad`) and `appendOne` encodings.
* `Papers.arxiv_1202_4961.introNonUniformFamily`, `Papers.arxiv_1202_4961.introIdentityFamily`:
  the two Section 1 counterexample families.
* `Papers.arxiv_1202_4961.fieldMultilinear`, `Papers.arxiv_1202_4961.fieldMultilinearVar`,
  `Papers.arxiv_1202_4961.fieldMultilinearHM`, `Papers.arxiv_1202_4961.fieldMultilinearHMOdd`,
  `Papers.arxiv_1202_4961.fieldMultilinearHMVar`,
  `Papers.arxiv_1202_4961.fieldMultilinearHMPadded`,
  `Papers.arxiv_1202_4961.fieldSquareHash`: Section 2 finite-field string hash families.

## Main results

* `Papers.arxiv_1202_4961.isPairwiseIndependentHash_comp_balanced`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_restrictBits`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_lowBits`: strong universality is preserved
  under balanced projections, any subset of output bits, and least-significant bit truncations.
* `Papers.arxiv_1202_4961.isTwoUniversal_introNonUniformFamily`,
  `Papers.arxiv_1202_4961.not_isPairwiseIndependentHash_introNonUniformFamily`: Section 1
  universal-but-not-uniform family.
* `Papers.arxiv_1202_4961.isTwoUniversal_introIdentityFamily`,
  `Papers.arxiv_1202_4961.not_isUniversalHash_introIdentityFamily_lowBits`: Section 1 universal
  family whose least-significant-bit truncation fails to be almost universal.
* `Papers.arxiv_1202_4961.stinson_lower_bound`: Stinson's bound
  `1 + |X| * (|Y| - 1) ≤ |ι|` for any strongly universal hash family.
* `Papers.arxiv_1202_4961.isPairwiseIndependentHash_fieldMultilinear`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_fieldMultilinearVar`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_fieldMultilinearHM`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_fieldMultilinearHMOdd`,
  `Papers.arxiv_1202_4961.not_isPairwiseIndependentHash_fieldMultilinearHMVar`,
  `Papers.arxiv_1202_4961.not_isTwoUniversal_fieldMultilinearHMVar`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_fieldMultilinearHMPadded`,
  `Papers.arxiv_1202_4961.not_isUniversalHash_fieldSquareHash`: Section 2 finite-field results,
  including the variable-length HM counterexample and its padded repair, and the characteristic-2
  squaring failure.
-/

public section

namespace Papers.arxiv_1202_4961

open Cslib Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Variable-length strings not ending with zero -/

/-- A variable-length string of length at most `N` over an alphabet `α` with a distinguished zero
character, constrained not to end with `0`. -/
@[ext]
structure NonZeroEndingString (α : Type*) [Zero α] (N : ℕ) where
  /-- The underlying list of characters. -/
  data : List α
  /-- Length bound `data.length ≤ N`. -/
  length_le : data.length ≤ N
  /-- The string does not end with the zero character `0`. -/
  last_ne_zero : data.getLast? ≠ some 0

namespace NonZeroEndingString

variable {α : Type*} [Zero α] {N : ℕ}

/-- Zero-pad a bounded-length string to a fixed length `N`. -/
def zeroPad (s : NonZeroEndingString α N) : Fin N → α :=
  fun i => if h : i.val < s.data.length then s.data[i.val] else 0

@[simp]
theorem zeroPad_of_lt (s : NonZeroEndingString α N) {i : Fin N} (hi : i.val < s.data.length) :
    s.zeroPad i = s.data[i.val] :=
  dite_eq_left hi

@[simp]
theorem zeroPad_of_ge (s : NonZeroEndingString α N) {i : Fin N} (hi : s.data.length ≤ i.val) :
    s.zeroPad i = 0 :=
  dite_eq_right (Nat.not_lt.2 hi)

/-- Zero-padding is injective on strings of length at most `N` that do not end with `0`. -/
theorem zeroPad_injective : Function.Injective (zeroPad (α := α) (N := N)) := by
  have hle : ∀ {a b : NonZeroEndingString α N}, a.zeroPad = b.zeroPad →
      a.data.length ≤ b.data.length := by
    intro a b hab
    by_contra hgt
    have hlt : b.data.length < a.data.length := Nat.lt_of_not_ge hgt
    let idx : Fin N := ⟨a.data.length - 1, by have := a.length_le; omega⟩
    have hval := congrFun hab idx
    have ha_lt : idx.val < a.data.length := by simp only [idx]; omega
    have hb_ge : b.data.length ≤ idx.val := by simp only [idx]; omega
    rw [zeroPad_of_lt a ha_lt, zeroPad_of_ge b hb_ge] at hval
    have hlast : a.data.getLast? = some a.data[idx.val] := by
      rw [List.getLast?_eq_getElem?]
      simp [idx, ha_lt]
    exact a.last_ne_zero (hlast.trans (congrArg some hval))
  intro s t hst
  have hlen : s.data.length = t.data.length := le_antisymm (hle hst) (hle hst.symm)
  apply NonZeroEndingString.ext
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hiN : i < N := hi₁.trans_le s.length_le
  have hval := congrFun hst ⟨i, hiN⟩
  rw [zeroPad_of_lt s (i := ⟨i, hiN⟩) hi₁, zeroPad_of_lt t (i := ⟨i, hiN⟩) hi₂] at hval
  exact hval

/-- Append `1` to an arbitrary string of length at most `N` to produce a string of length at most
`N + 1` that does not end with `0`. -/
def appendOne [One α] [NeZero (1 : α)] (s : {l : List α // l.length ≤ N}) :
    NonZeroEndingString α (N + 1) where
  data := s.val ++ [1]
  length_le := by simp [s.property]
  last_ne_zero := by
    simp [NeZero.ne]

/-- Appending `1` is injective on bounded-length strings. -/
theorem appendOne_injective [One α] [NeZero (1 : α)] :
    Function.Injective (appendOne (α := α) (N := N)) := by
  intro s t h
  have hd : s.val ++ [1] = t.val ++ [1] := congrArg NonZeroEndingString.data h
  exact Subtype.ext (List.append_cancel_right hd)

end NonZeroEndingString

/-! ### Helper criteria and Section 1 properties of strong universality -/

/-- Construct `IsPairwiseIndependentHash` from exact cardinalities of single-point and
two-point seed fibers. -/
theorem isPairwiseIndependentHash_of_card_eq {ι X Y : Type*} [Fintype ι] [Nonempty ι]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] {h : ι → X → Y}
    (h1 : ∀ x y, #{i | h i x = y} * Fintype.card Y = Fintype.card ι)
    (h2 : ∀ ⦃x₁ x₂⦄, x₁ ≠ x₂ → ∀ y₁ y₂,
      #{i | h i x₁ = y₁ ∧ h i x₂ = y₂} * Fintype.card Y ^ 2 = Fintype.card ι) :
    IsPairwiseIndependentHash h where
  dens_filter_apply_eq x y := by
    have hι : (Fintype.card ι : ℚ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hY : (Fintype.card Y : ℚ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [dens, div_eq_iff hι]
    have hq : (#{i | h i x = y} : ℚ≥0) * Fintype.card Y = Fintype.card ι := by
      exact_mod_cast h1 x y
    calc (#{i | h i x = y} : ℚ≥0)
        = (#{i | h i x = y} : ℚ≥0) * Fintype.card Y * (Fintype.card Y : ℚ≥0)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hY, mul_one]
      _ = (Fintype.card Y : ℚ≥0)⁻¹ * Fintype.card ι := by rw [hq, mul_comm]
  dens_filter_apply_eq_and_apply_eq {x₁ x₂} hx y₁ y₂ := by
    have hι : (Fintype.card ι : ℚ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hY2 : (Fintype.card Y : ℚ≥0) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by exact_mod_cast Fintype.card_ne_zero)
    rw [dens, div_eq_iff hι]
    have hq : (#{i | h i x₁ = y₁ ∧ h i x₂ = y₂} : ℚ≥0) * (Fintype.card Y : ℚ≥0) ^ 2 =
        Fintype.card ι := by
      exact_mod_cast h2 hx y₁ y₂
    calc (#{i | h i x₁ = y₁ ∧ h i x₂ = y₂} : ℚ≥0)
        = (#{i | h i x₁ = y₁ ∧ h i x₂ = y₂} : ℚ≥0) * (Fintype.card Y : ℚ≥0) ^ 2 *
            ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hY2, mul_one]
      _ = ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹ * Fintype.card ι := by rw [hq, mul_comm]

/-- Post-composing a strongly universal hash family with any balanced map `π : Y → Z` (every fiber
having cardinality `|Y| / |Z|`) yields a strongly universal hash family. -/
theorem isPairwiseIndependentHash_comp_balanced {ι X Y Z : Type*} [Fintype ι] [Fintype Y]
    [Nonempty Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z] {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) (π : Y → Z)
    (hπ : ∀ z : Z, #{y : Y | π y = z} * Fintype.card Z = Fintype.card Y) :
    IsPairwiseIndependentHash (fun i x => π (h i x)) where
  dens_filter_apply_eq x z := by
    classical
    have hY_ne : (Fintype.card Y : ℚ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hZ : (Fintype.card Z : ℚ≥0) ≠ 0 := by
      have : Nonempty Z := ⟨z⟩
      exact_mod_cast Fintype.card_ne_zero
    have hfib : (univ.filter fun i : ι => π (h i x) = z) =
        (univ.filter fun y : Y => π y = z).biUnion
          (fun y => univ.filter fun i : ι => h i x = y) := by
      ext i
      simp
    have hdisj : Set.PairwiseDisjoint (↑(univ.filter fun y : Y => π y = z) : Set Y)
        (fun y => univ.filter fun i : ι => h i x = y) := by
      intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
      exact hne (hi₁.symm.trans hi₂)
    have hcard : #{i : ι | π (h i x) = z} =
        ∑ y ∈ univ.filter (fun y : Y => π y = z), #{i : ι | h i x = y} := by
      rw [hfib, card_biUnion hdisj]
    have hdens : dens {i : ι | π (h i x) = z} =
        ∑ y ∈ univ.filter (fun y : Y => π y = z), dens {i : ι | h i x = y} := by
      simp only [dens, hcard, Nat.cast_sum, Finset.sum_div]
    rw [hdens, Finset.sum_congr rfl (fun y _ => hh.dens_filter_apply_eq x y), Finset.sum_const,
      nsmul_eq_mul]
    have hq : (#{y : Y | π y = z} : ℚ≥0) * Fintype.card Z = Fintype.card Y := by
      exact_mod_cast hπ z
    calc (#{y : Y | π y = z} : ℚ≥0) * (Fintype.card Y : ℚ≥0)⁻¹
        = (#{y : Y | π y = z} : ℚ≥0) * Fintype.card Z * (Fintype.card Z : ℚ≥0)⁻¹ *
            (Fintype.card Y : ℚ≥0)⁻¹ := by
          rw [mul_assoc (#{y : Y | π y = z} : ℚ≥0), mul_inv_cancel₀ hZ, mul_one]
      _ = (Fintype.card Z : ℚ≥0)⁻¹ := by
          rw [hq, mul_assoc, mul_comm (Fintype.card Z : ℚ≥0)⁻¹, ← mul_assoc,
            mul_inv_cancel₀ hY_ne, one_mul]
  dens_filter_apply_eq_and_apply_eq {x₁ x₂} hx z₁ z₂ := by
    classical
    have hY_ne : (Fintype.card Y : ℚ≥0) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hZ : (Fintype.card Z : ℚ≥0) ≠ 0 := by
      have : Nonempty Z := ⟨z₁⟩
      exact_mod_cast Fintype.card_ne_zero
    have hfib : (univ.filter fun i : ι => π (h i x₁) = z₁ ∧ π (h i x₂) = z₂) =
        ((univ.filter fun y : Y => π y = z₁) ×ˢ (univ.filter fun y : Y => π y = z₂)).biUnion
          (fun p => univ.filter fun i : ι => h i x₁ = p.1 ∧ h i x₂ = p.2) := by
      ext i
      simp
    have hdisj : Set.PairwiseDisjoint
        (↑((univ.filter fun y : Y => π y = z₁) ×ˢ (univ.filter fun y : Y => π y = z₂)) :
          Set (Y × Y))
        (fun p => univ.filter fun i : ι => h i x₁ = p.1 ∧ h i x₂ = p.2) := by
      intro p₁ _ p₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
      exact hne (Prod.ext (hi₁.1.symm.trans hi₂.1) (hi₁.2.symm.trans hi₂.2))
    have hcard : #{i : ι | π (h i x₁) = z₁ ∧ π (h i x₂) = z₂} =
        ∑ p ∈ (univ.filter fun y : Y => π y = z₁) ×ˢ (univ.filter fun y : Y => π y = z₂),
          #{i : ι | h i x₁ = p.1 ∧ h i x₂ = p.2} := by
      rw [hfib, card_biUnion hdisj]
    have hdens : dens {i : ι | π (h i x₁) = z₁ ∧ π (h i x₂) = z₂} =
        ∑ p ∈ (univ.filter fun y : Y => π y = z₁) ×ˢ (univ.filter fun y : Y => π y = z₂),
          dens {i : ι | h i x₁ = p.1 ∧ h i x₂ = p.2} := by
      simp only [dens, hcard, Nat.cast_sum, Finset.sum_div]
    rw [hdens, Finset.sum_congr rfl (fun p _ => hh.dens_filter_apply_eq_and_apply_eq hx p.1 p.2),
      Finset.sum_const, card_product, nsmul_eq_mul, Nat.cast_mul]
    have hq₁ : (#{y : Y | π y = z₁} : ℚ≥0) * Fintype.card Z = Fintype.card Y := by
      exact_mod_cast hπ z₁
    have hq₂ : (#{y : Y | π y = z₂} : ℚ≥0) * Fintype.card Z = Fintype.card Y := by
      exact_mod_cast hπ z₂
    have hmul : (#{y : Y | π y = z₁} : ℚ≥0) * (#{y : Y | π y = z₂} : ℚ≥0) *
        (Fintype.card Z : ℚ≥0) ^ 2 = (Fintype.card Y : ℚ≥0) ^ 2 := by
      calc (#{y : Y | π y = z₁} : ℚ≥0) * (#{y : Y | π y = z₂} : ℚ≥0) *
            (Fintype.card Z : ℚ≥0) ^ 2
          = ((#{y : Y | π y = z₁} : ℚ≥0) * Fintype.card Z) *
              ((#{y : Y | π y = z₂} : ℚ≥0) * Fintype.card Z) := by ring
        _ = (Fintype.card Y : ℚ≥0) ^ 2 := by rw [hq₁, hq₂, sq]
    have hres : (#{y : Y | π y = z₁} : ℚ≥0) * (#{y : Y | π y = z₂} : ℚ≥0) *
        ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹ = ((Fintype.card Z : ℚ≥0) ^ 2)⁻¹ := by
      rw [← mul_left_inj' (pow_ne_zero 2 hZ), inv_mul_cancel₀ (pow_ne_zero 2 hZ)]
      calc (#{y : Y | π y = z₁} : ℚ≥0) * (#{y : Y | π y = z₂} : ℚ≥0) *
            ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹ * (Fintype.card Z : ℚ≥0) ^ 2
          = ((#{y : Y | π y = z₁} : ℚ≥0) * (#{y : Y | π y = z₂} : ℚ≥0) *
              (Fintype.card Z : ℚ≥0) ^ 2) * ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹ := by ring
        _ = (Fintype.card Y : ℚ≥0) ^ 2 * ((Fintype.card Y : ℚ≥0) ^ 2)⁻¹ := by rw [hmul]
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hY_ne)
    exact hres

/-- **Section 1 (bit-subset preservation)**: if an `L`-bit hash family is strongly universal over
`Fin (2 ^ L)`, then restricting its output to any subset `S : Finset (Fin L)` of bit positions
yields a strongly universal hash family. -/
theorem isPairwiseIndependentHash_restrictBits {ι X : Type*} [Fintype ι] {L : ℕ}
    {h : ι → X → Fin (2 ^ L)} (hh : IsPairwiseIndependentHash h) (S : Finset (Fin L)) :
    IsPairwiseIndependentHash (fun i x (j : S) => (h i x : ℕ).testBit j.val) := by
  classical
  have hbits : IsPairwiseIndependentHash (fun i x => (BitString.equivFin L).symm (h i x)) := by
    refine isPairwiseIndependentHash_comp_balanced hh (BitString.equivFin L).symm fun b => ?_
    have h1 : #{y : Fin (2 ^ L) | (BitString.equivFin L).symm y = b} = 1 := by
      have : (univ.filter fun y : Fin (2 ^ L) => (BitString.equivFin L).symm y = b) =
          {BitString.equivFin L b} := by
        ext y
        simp [Equiv.symm_apply_eq]
      change #(univ.filter fun y : Fin (2 ^ L) => (BitString.equivFin L).symm y = b) = 1
      rw [this, card_singleton]
    rw [h1, one_mul, BitString.card, Fintype.card_fin]
  have hproj : IsPairwiseIndependentHash
      (fun i x (j : S) => (BitString.equivFin L).symm (h i x) j.val) := by
    refine isPairwiseIndependentHash_comp_balanced hbits
      (fun (b : BitString L) (j : S) => b j.val) fun z => ?_
    let e : {b : BitString L // (fun j : S => b j.val) = z} ≃ ({j : Fin L // j ∉ S} → Bool) :=
      { toFun := fun b j => b.1 j.val
        invFun := fun f =>
          ⟨fun j => if hj : j ∈ S then z ⟨j, hj⟩ else f ⟨j, hj⟩,
           funext fun ⟨j, hj⟩ => dite_eq_left hj⟩
        left_inv := fun ⟨b, hb⟩ => Subtype.ext (funext fun j => by
          by_cases hj : j ∈ S
          · simp only [dite_eq_left hj]
            exact (congrFun hb ⟨j, hj⟩).symm
          · simp only [dite_eq_right hj])
        right_inv := fun f => funext fun ⟨j, hj⟩ => dite_eq_right hj }
    have hfib : #{b : BitString L | (fun j : S => b j.val) = z} = 2 ^ (L - #S) := by
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    have hZ : Fintype.card (S → Bool) = 2 ^ #S := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    have hS : #S ≤ L := by simpa [Fintype.card_fin] using Finset.card_le_univ S
    rw [hfib, hZ, BitString.card, ← pow_add, Nat.sub_add_cancel hS]
  simpa only [BitString.equivFin_symm_apply] using hproj

/-- **Section 1 (LSB truncation preservation)**: if an `L`-bit hash family is strongly universal,
keeping its `L'` least significant bits (`L' ≤ L`) remains strongly universal. -/
theorem isPairwiseIndependentHash_lowBits {ι X : Type*} [Fintype ι] {L L' : ℕ} (hL' : L' ≤ L)
    {h : ι → X → Fin (2 ^ L)} (hh : IsPairwiseIndependentHash h) :
    IsPairwiseIndependentHash (fun i x =>
      (⟨(h i x : ℕ) % 2 ^ L', Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ L'))) := by
  let π : Fin (2 ^ L) → Fin (2 ^ L') :=
    fun y => ⟨y.val % 2 ^ L', Nat.mod_lt _ (by positivity)⟩
  refine isPairwiseIndependentHash_comp_balanced hh π fun z => ?_
  have h2L' : 0 < 2 ^ L' := by positivity
  have h2L : 2 ^ L = 2 ^ L' * 2 ^ (L - L') := by rw [← pow_add, Nat.add_sub_cancel' hL']
  let e : Fin (2 ^ (L - L')) ≃ {y : Fin (2 ^ L) // π y = z} :=
    { toFun := fun q =>
        ⟨⟨2 ^ L' * q.val + z.val, by
          rw [h2L]
          calc 2 ^ L' * q.val + z.val < 2 ^ L' * q.val + 2 ^ L' := by have := z.isLt; omega
            _ = 2 ^ L' * (q.val + 1) := by ring
            _ ≤ 2 ^ L' * 2 ^ (L - L') := Nat.mul_le_mul_left _ q.isLt⟩,
         Fin.ext (by simp only [π]; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt])⟩
      invFun := fun y =>
        ⟨y.1.val / 2 ^ L', Nat.div_lt_of_lt_mul (h2L ▸ y.1.isLt)⟩
      left_inv := fun q => Fin.ext (by
        simp only
        rw [Nat.mul_add_div h2L', Nat.div_eq_of_lt z.isLt, Nat.add_zero])
      right_inv := fun y => Subtype.ext (Fin.ext (by
        simp only
        have hz : y.1.val % 2 ^ L' = z.val := congrArg Fin.val y.2
        rw [← hz]
        exact Nat.div_add_mod y.1.val (2 ^ L'))) }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, mul_comm, ← h2L]

/-! ### Section 1 counterexamples -/

/-- The Section 1 two-function family over 1-bit integers (`Fin 2`): `h 0 = id` and `h 1 = 0`. -/
def introNonUniformFamily : Fin 2 → Fin 2 → Fin 2
  | ⟨0, _⟩, x => x
  | ⟨1, _⟩, _ => 0

/-- **Section 1 (bullet 1)**: `introNonUniformFamily` is universal (collision probability `1 / 2`
for distinct 1-bit inputs). -/
theorem isTwoUniversal_introNonUniformFamily :
    IsTwoUniversal (PMF.uniformOfFintype (Fin 2)) introNonUniformFamily := by
  have hc : ∀ x x' : Fin 2, x ≠ x' →
      (Finset.univ.filter fun i : Fin 2 =>
        introNonUniformFamily i x = introNonUniformFamily i x').card ≤ 1 := by
    decide
  have h := IsUniversalHash.of_card_le hc
  simpa [IsTwoUniversal, Fintype.card_fin] using h

/-- **Section 1 (bullet 1)**: `introNonUniformFamily` is not uniform (`P(h(0) = 0) = 1 ≠ 1 / 2`)
and hence not strongly universal. -/
theorem not_isPairwiseIndependentHash_introNonUniformFamily :
    ¬ IsPairwiseIndependentHash introNonUniformFamily := by
  intro hh
  have hd := hh.dens_filter_apply_eq 0 0
  have h1 : dens {i : Fin 2 | introNonUniformFamily i 0 = 0} = 1 := by
    have hcard : #{i : Fin 2 | introNonUniformFamily i 0 = 0} = 2 := by decide
    simp [dens, hcard]
  rw [h1, Fintype.card_fin] at hd
  norm_num at hd

/-- The Section 1 singleton identity family `{h(x) = x}` over `L`-bit integers (`Fin (2 ^ L)`). -/
def introIdentityFamily (L : ℕ) : Fin 1 → Fin (2 ^ L) → Fin (2 ^ L) :=
  fun _ x => x

/-- **Section 1 (bullet 2)**: the singleton identity family `{h(x) = x}` is universal (zero
collisions on distinct inputs). -/
theorem isTwoUniversal_introIdentityFamily (L : ℕ) :
    IsTwoUniversal (PMF.uniformOfFintype (Fin 1)) (introIdentityFamily L) := by
  have hc : ∀ x x' : Fin (2 ^ L), x ≠ x' →
      (Finset.univ.filter fun i : Fin 1 =>
        introIdentityFamily L i x = introIdentityFamily L i x').card ≤ 0 := by
    intro x x' hne
    rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
    intro i _
    exact hne
  have h := IsUniversalHash.of_card_le hc
  exact h.mono (by simp)

/-- **Section 1 (bullet 2)**: keeping only the `L'` least significant bits (`0 < L' < L`) of the
singleton identity family fails to be `ε`-almost universal for every `ε < 1`, because `0` and
`2 ^ L'` always collide. -/
theorem not_isUniversalHash_introIdentityFamily_lowBits {L L' : ℕ} (hL' : L' < L)
    {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsUniversalHash (PMF.uniformOfFintype (Fin 1))
        (fun i (x : Fin (2 ^ L)) =>
          (⟨(introIdentityFamily L i x : ℕ) % 2 ^ L', Nat.mod_lt _ (by positivity)⟩ :
            Fin (2 ^ L')))
        ε := by
  intro hh
  let x₀ : Fin (2 ^ L) := ⟨0, by positivity⟩
  let x₁ : Fin (2 ^ L) := ⟨2 ^ L', Nat.pow_lt_pow_right (by norm_num) hL'⟩
  have hne : x₀ ≠ x₁ := by
    intro heq
    have hval : (0 : ℕ) = 2 ^ L' := congrArg Fin.val heq
    have hpos : 0 < 2 ^ L' := by positivity
    omega
  have hcoll : ∀ i : Fin 1,
      (⟨(introIdentityFamily L i x₀ : ℕ) % 2 ^ L', Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ L')) =
      ⟨(introIdentityFamily L i x₁ : ℕ) % 2 ^ L', Nat.mod_lt _ (by positivity)⟩ := by
    intro i
    exact Fin.ext (by simp [introIdentityFamily, x₀, x₁])
  exact hε.not_ge (hh.one_le_of_forall_eq hne hcoll)

/-! ### Stinson's lower bound (Section 2 & Section 3.2) -/

/-- **Stinson's lower bound** (Stinson 1994, cited in Section 2 and Section 3.2): any strongly
universal hash family `h : ι → X → Y` on finite types with `Nonempty X` and `Nonempty Y`
requires at least `1 + |X| * (|Y| - 1)` hash functions. -/
theorem stinson_lower_bound {ι X Y : Type*} [Fintype ι] [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] {h : ι → X → Y}
    (hh : IsPairwiseIndependentHash h) :
    1 + Fintype.card X * (Fintype.card Y - 1) ≤ Fintype.card ι := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hι_ne : Nonempty ι := hh.nonempty x₀ y₀
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hY_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.2 Fintype.card_pos
  have hcard1 : ∀ x y, (#{i : ι | h i x = y} : ℝ) = Fintype.card ι / Fintype.card Y := by
    intro x y
    have hd : ((dens {i : ι | h i x = y} : ℚ≥0) : ℝ) = ((Fintype.card Y : ℚ≥0)⁻¹ : ℚ≥0) := by
      exact_mod_cast hh.dens_filter_apply_eq x y
    simp only [dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_inv] at hd
    rw [div_eq_iff hι_pos.ne'] at hd
    rw [hd, inv_mul_eq_div]
  have hcard2 : ∀ ⦃x₁ x₂⦄, x₁ ≠ x₂ → ∀ y₁ y₂,
      (#{i : ι | h i x₁ = y₁ ∧ h i x₂ = y₂} : ℝ) =
        Fintype.card ι / (Fintype.card Y : ℝ) ^ 2 := by
    intro x₁ x₂ hx y₁ y₂
    have hd : ((dens {i : ι | h i x₁ = y₁ ∧ h i x₂ = y₂} : ℚ≥0) : ℝ) =
        (((Fintype.card Y : ℚ≥0) ^ 2)⁻¹ : ℚ≥0) := by
      exact_mod_cast hh.dens_filter_apply_eq_and_apply_eq hx y₁ y₂
    simp only [dens, NNRat.cast_div, NNRat.cast_natCast, NNRat.cast_inv, NNRat.cast_pow] at hd
    rw [div_eq_iff hι_pos.ne'] at hd
    rw [hd, inv_mul_eq_div]
  let J := Unit ⊕ (X × {y : Y // y ≠ y₀})
  let ind (x : X) (y : Y) (i : ι) : ℝ :=
    (if h i x = y then 1 else 0) - (Fintype.card Y : ℝ)⁻¹
  let v : J → (ι → ℝ)
    | Sum.inl () => fun _ => 1
    | Sum.inr (x, y) => ind x y.val
  have hsum_ind : ∀ x y, ∑ i : ι, ind x y i = 0 := by
    intro x y
    simp only [ind, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard1]
    field_simp
    ring
  have horth_ind : ∀ ⦃x₁ x₂⦄, x₁ ≠ x₂ → ∀ y₁ y₂,
      ∑ i : ι, ind x₁ y₁ i * ind x₂ y₂ i = 0 := by
    intro x₁ x₂ hx y₁ y₂
    have hprod_sum :
        ∑ i : ι, (if h i x₁ = y₁ then (1 : ℝ) else 0) * (if h i x₂ = y₂ then 1 else 0) =
          #{i : ι | h i x₁ = y₁ ∧ h i x₂ = y₂} := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : h i x₁ = y₁ <;> by_cases h2 : h i x₂ = y₂ <;> simp [h1, h2]
    have hexpand : ∀ i : ι, ind x₁ y₁ i * ind x₂ y₂ i =
        (if h i x₁ = y₁ then (1 : ℝ) else 0) * (if h i x₂ = y₂ then 1 else 0) -
        (Fintype.card Y : ℝ)⁻¹ * (if h i x₁ = y₁ then 1 else 0) -
        (Fintype.card Y : ℝ)⁻¹ * (if h i x₂ = y₂ then 1 else 0) +
        ((Fintype.card Y : ℝ)⁻¹) ^ 2 := fun i => by simp only [ind]; ring
    simp only [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hprod_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard1,
      hcard2 hx]
    field_simp
    ring
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    -- Step 1: extract `c (Sum.inl ()) = 0` by summing over `i : ι`
    have hc_unit : c (Sum.inl ()) = 0 := by
      have htot : ∑ i : ι, (∑ j : J, c j • v j) i = 0 := by rw [hc]; simp
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at htot
      rw [Finset.sum_comm] at htot
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type] at htot
      have hright :
          ∑ x : X, ∑ y : {y : Y // y ≠ y₀},
            ∑ i : ι, c (Sum.inr (x, y)) * v (Sum.inr (x, y)) i = 0 := by
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
        rw [← Finset.mul_sum]
        simp only [v, hsum_ind, mul_zero]
      rw [hright, add_zero] at htot
      simp only [v, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
      exact (mul_eq_zero.1 htot).resolve_left hι_pos.ne'
    -- Step 2: define per-input linear combinations `w x` and prove `∀ x i, w x i = 0`
    let w (x : X) (i : ι) : ℝ :=
      ∑ y : {y : Y // y ≠ y₀}, c (Sum.inr (x, y)) * ind x y.val i
    have hw_sum : ∀ i : ι, ∑ x : X, w x i = 0 := by
      intro i
      have hi := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type, hc_unit,
        zero_mul, zero_add] at hi
      exact hi
    have hw_orth : ∀ x₁ x₂ : X, x₁ ≠ x₂ → ∑ i : ι, w x₁ i * w x₂ i = 0 := by
      intro x₁ x₂ hx
      have hstep : ∀ i : ι, w x₁ i * w x₂ i =
          ∑ y₁ : {y : Y // y ≠ y₀}, ∑ y₂ : {y : Y // y ≠ y₀},
            (c (Sum.inr (x₁, y₁)) * c (Sum.inr (x₂, y₂))) *
              (ind x₁ y₁.val i * ind x₂ y₂.val i) := by
        intro i
        dsimp only [w]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ => by ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y₂ _ => ?_
      rw [← Finset.mul_sum, horth_ind hx, mul_zero]
    have hw_sq_sum : ∑ x : X, ∑ i : ι, w x i ^ 2 = 0 := by
      have h0 : ∑ i : ι, (∑ x : X, w x i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hw_sum i, zero_pow two_ne_zero]
      have hexp : ∑ i : ι, (∑ x : X, w x i) ^ 2 =
          ∑ x₁ : X, ∑ x₂ : X, ∑ i : ι, w x₁ i * w x₂ i := by
        have hstep : ∀ i : ι, (∑ x : X, w x i) ^ 2 = ∑ x₁ : X, ∑ x₂ : X, w x₁ i * w x₂ i := by
          intro i
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.mul_sum _ _ _
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
      rw [hexp] at h0
      have hdiag : ∀ x₁ : X, ∑ x₂ : X, ∑ i : ι, w x₁ i * w x₂ i = ∑ i : ι, w x₁ i ^ 2 := by
        intro x₁
        rw [Finset.sum_eq_single x₁]
        · simp_rw [sq]
        · intro x₂ _ hne
          exact hw_orth x₁ x₂ hne.symm
        · intro hmem
          exact absurd (mem_univ x₁) hmem
      simp_rw [hdiag] at h0
      exact h0
    have hw_zero : ∀ x : X, ∀ i : ι, w x i = 0 := by
      intro x i
      have hx0 : ∑ i' : ι, w x i' ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun x' _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).1 hw_sq_sum x (mem_univ x)
      have hi0 : w x i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hx0 i (mem_univ i)
      exact sq_eq_zero_iff.1 hi0
    -- Step 3: evaluate `w x` at seeds hitting `y₀` and each `y ≠ y₀`
    have hexists_seed : ∀ x : X, ∀ y : Y, ∃ i : ι, h i x = y := by
      intro x y
      have hpos : (0 : ℝ) < #{i : ι | h i x = y} := by
        rw [hcard1]; positivity
      have hne : ({i : ι | h i x = y} : Finset ι).Nonempty :=
        Finset.card_pos.1 (by exact_mod_cast hpos)
      obtain ⟨i, hi⟩ := hne
      exact ⟨i, (Finset.mem_filter.1 hi).2⟩
    intro j
    rcases j with ⟨⟩ | ⟨x, y⟩
    · exact hc_unit
    · obtain ⟨i₀, hi₀⟩ := hexists_seed x y₀
      obtain ⟨iy, hiy⟩ := hexists_seed x y.val
      have hw0 := hw_zero x i₀
      have hwy := hw_zero x iy
      have hsum_c : ∑ y' : {y' : Y // y' ≠ y₀}, c (Sum.inr (x, y')) = 0 := by
        have hterm : ∀ y' : {y' : Y // y' ≠ y₀},
            c (Sum.inr (x, y')) * ind x y'.val i₀ =
              -(Fintype.card Y : ℝ)⁻¹ * c (Sum.inr (x, y')) := by
          intro y'
          have hne : h i₀ x ≠ y'.val := hi₀ ▸ y'.property.symm
          simp only [ind, ite_eq_right hne]
          ring
        simp only [w, hterm, ← Finset.mul_sum] at hw0
        have hneg : -(Fintype.card Y : ℝ)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hY_pos.ne')
        exact (mul_eq_zero.1 hw0).resolve_left hneg
      have hterm_y : ∀ y' : {y' : Y // y' ≠ y₀},
          c (Sum.inr (x, y')) * ind x y'.val iy =
            (if y' = y then c (Sum.inr (x, y')) else 0) -
              (Fintype.card Y : ℝ)⁻¹ * c (Sum.inr (x, y')) := by
        intro y'
        by_cases hy' : y' = y
        · subst hy'
          simp only [ind, hiy, ↓reduceIte]
          ring
        · have hne : y.val ≠ y'.val := fun heq => hy' (Subtype.ext heq.symm)
          simp only [ind, hiy, ite_eq_right hne, ite_eq_right hy']
          ring
      simp only [w, hterm_y, Finset.sum_sub_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
        ← Finset.mul_sum, hsum_c, mul_zero, sub_zero] at hwy
      exact hwy
  have hle := hli.fintype_card_le_finrank
  rw [Module.finrank_pi] at hle
  have hcard_neq : Fintype.card {y : Y // y ≠ y₀} = Fintype.card Y - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hcardJ : Fintype.card J = 1 + Fintype.card X * (Fintype.card Y - 1) := by
    simp only [J, Fintype.card_sum, Fintype.card_unique, Fintype.card_prod, hcard_neq]
  omega

/-! ### Section 2: Finite-field Multilinear, Multilinear-HM, and Squaring Failure -/

section FiniteFieldDefs

variable {F : Type*} [Field F]

/-- Section 2 finite-field **Multilinear** hash family over fixed-length strings `Fin n → F`:
`h m s = m 0 + ∑ i : Fin n, m (i + 1) * s i`. -/
def fieldMultilinear (n : ℕ) (m : Fin (n + 1) → F) (s : Fin n → F) : F :=
  m 0 + ∑ i : Fin n, m i.succ * s i

/-- Evaluation formula for `fieldMultilinear`. -/
theorem fieldMultilinear_eq (n : ℕ) (m : Fin (n + 1) → F) (s : Fin n → F) :
    fieldMultilinear n m s = m 0 + ∑ i : Fin n, m i.succ * s i := by rfl

/-- Section 2 finite-field **Multilinear** hash family over variable-length strings of length at
most `N` not ending with `0`, summing only up to `s.data.length`. -/
def fieldMultilinearVar (N : ℕ) (m : Fin (N + 1) → F) (s : NonZeroEndingString F N) : F :=
  m 0 + ∑ i : Fin s.data.length, m ⟨i.val + 1, by have := s.length_le; omega⟩ * s.data[i.val]

/-- On strings not ending with `0`, `fieldMultilinearVar` equals `fieldMultilinear` evaluated on
the zero-padded string. -/
theorem fieldMultilinearVar_eq_zeroPad (N : ℕ) (m : Fin (N + 1) → F)
    (s : NonZeroEndingString F N) :
    fieldMultilinearVar N m s = fieldMultilinear N m s.zeroPad := by
  simp only [fieldMultilinearVar, fieldMultilinear]
  congr 1
  have hsub : ∑ i : Fin N, m i.succ * s.zeroPad i =
      ∑ i ∈ univ.filter (fun i : Fin N => i.val < s.data.length),
        m i.succ * s.zeroPad i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < s.data.length
    · simp [hi]
    · simp [hi, NonZeroEndingString.zeroPad_of_ge s (Nat.not_lt.1 hi)]
  rw [hsub]
  symm
  refine Finset.sum_bij
    (fun (i : Fin N) (hi : i ∈ univ.filter (fun i : Fin N => i.val < s.data.length)) =>
      (⟨i.val, (mem_filter.1 hi).2⟩ : Fin s.data.length)) ?_ ?_ ?_ ?_
  · intro i _
    exact mem_univ _
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro j _
    exact ⟨⟨j.val, j.isLt.trans_le s.length_le⟩, by simp [j.isLt], Fin.ext rfl⟩
  · intro i hi
    have hlt : i.val < s.data.length := (mem_filter.1 hi).2
    simp only [NonZeroEndingString.zeroPad_of_lt s hlt]
    rfl

/-- Section 2 Equation (1): finite-field **Multilinear-HM** hash family over
fixed-length strings of even length `2 * k`:
`h m s = m 0 + ∑ i : Fin k, (m (2 * i + 1) + s (2 * i)) * (m (2 * i + 2) + s (2 * i + 1))`. -/
def fieldMultilinearHM (k : ℕ) (m : Fin (2 * k + 1) → F) (s : Fin (2 * k) → F) : F :=
  m 0 + ∑ i : Fin k,
    (m ⟨2 * i.val + 1, by omega⟩ + s ⟨2 * i.val, by omega⟩) *
      (m ⟨2 * i.val + 2, by omega⟩ + s ⟨2 * i.val + 1, by omega⟩)

/-- Evaluation formula for `fieldMultilinearHM`. -/
theorem fieldMultilinearHM_eq (k : ℕ) (m : Fin (2 * k + 1) → F) (s : Fin (2 * k) → F) :
    fieldMultilinearHM k m s =
      m 0 + ∑ i : Fin k,
        (m ⟨2 * i.val + 1, by omega⟩ + s ⟨2 * i.val, by omega⟩) *
          (m ⟨2 * i.val + 2, by omega⟩ + s ⟨2 * i.val + 1, by omega⟩) := by rfl

/-- Pad an odd-length string `Fin (2 * k + 1) → α` with one trailing zero to length `2 * (k + 1)`.
-/
def padOddWithZero {α : Type*} [Zero α] (k : ℕ) (s : Fin (2 * k + 1) → α) :
    Fin (2 * (k + 1)) → α :=
  fun i => if h : i.val < 2 * k + 1 then s ⟨i.val, h⟩ else 0

/-- Appending one trailing zero to odd-length strings is injective. -/
theorem padOddWithZero_injective {α : Type*} [Zero α] (k : ℕ) :
    Function.Injective (padOddWithZero (α := α) k) := by
  intro s₁ s₂ h
  funext i
  have hi := congrFun h ⟨i.val, by omega⟩
  simpa only [padOddWithZero, i.isLt, ↓reduceDIte] using hi

/-- Literal variable-length evaluation of finite-field `Multilinear-HM`, summing only over the
`⌈s.data.length / 2⌉` character pairs of `s` (padding an odd length with one trailing zero). -/
def fieldMultilinearHMVar (N : ℕ) (m : Fin (2 * N + 1) → F)
    (s : NonZeroEndingString F (2 * N)) : F :=
  let pairs := (s.data.length + 1) / 2
  m 0 + ∑ i : Fin pairs,
    (m ⟨2 * i.val + 1, by have := s.length_le; omega⟩ +
      s.zeroPad ⟨2 * i.val, by have := s.length_le; omega⟩) *
    (m ⟨2 * i.val + 2, by have := s.length_le; omega⟩ +
      s.zeroPad ⟨2 * i.val + 1, by have := s.length_le; omega⟩)

/-- **Sharp repair for variable-length finite-field `Multilinear-HM`**: zero-padding every string
of length at most `2 * N` (not ending with `0`) to the common even length `2 * N` before summing
over all `N` pairs gives a strongly universal hash family. -/
def fieldMultilinearHMPadded (N : ℕ) (m : Fin (2 * N + 1) → F)
    (s : NonZeroEndingString F (2 * N)) : F :=
  fieldMultilinearHM N m s.zeroPad

/-- Section 2 squaring hash family `h m s = m 0 + ∑ i : Fin n, (m (i + 1) + s i) ^ 2`. -/
def fieldSquareHash (n : ℕ) (m : Fin (n + 1) → F) (s : Fin n → F) : F :=
  m 0 + ∑ i : Fin n, (m i.succ + s i) ^ 2

/-- **Section 2 (binary-field squaring failure)**: in characteristic `2`, `fieldSquareHash`
splits additively into a key-only term and a string-only term `∑ i, s i ^ 2`. -/
theorem fieldSquareHash_eq_add_sum_sq [CharP F 2] (n : ℕ) (m : Fin (n + 1) → F)
    (s : Fin n → F) :
    fieldSquareHash n m s = m 0 + (∑ i : Fin n, m i.succ ^ 2) + ∑ i : Fin n, s i ^ 2 := by
  have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have hsq : ∀ a b : F, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [add_sq, h2, zero_mul, zero_mul, add_zero]
  simp only [fieldSquareHash, hsq, Finset.sum_add_distrib, add_assoc]

/-- **Section 2**: over a characteristic-`2` field, `fieldSquareHash` assigns the same hash to
`![a, b]` and `![b, a]` for every key `m`. -/
theorem fieldSquareHash_swap_eq [CharP F 2] (m : Fin 3 → F) (a b : F) :
    fieldSquareHash 2 m ![a, b] = fieldSquareHash 2 m ![b, a] := by
  rw [fieldSquareHash_eq_add_sum_sq, fieldSquareHash_eq_add_sum_sq]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Section 2**: for any `2 ≤ n` and any characteristic-`2` field `F`, `fieldSquareHash` fails
to be `ε`-universal for every `ε < 1` (since swapping the first two coordinates gives a
key-independent collision). -/
theorem not_isUniversalHash_fieldSquareHash [CharP F 2] {n : ℕ} (hn : 2 ≤ n)
    (seed : PMF (Fin (n + 1) → F)) {ε : ℝ≥0∞} (hε : ε < 1) :
    ¬ IsUniversalHash seed (fieldSquareHash (F := F) n) ε := by
  intro hh
  let s₁ : Fin n → F := fun i => if i.val = 0 then 0 else if i.val = 1 then 1 else 0
  let s₂ : Fin n → F := fun i => if i.val = 0 then 1 else if i.val = 1 then 0 else 0
  have hne : s₁ ≠ s₂ := by
    intro heq
    have h0 := congrFun heq ⟨0, by omega⟩
    simp [s₁, s₂] at h0
  have hcoll : ∀ m : Fin (n + 1) → F, fieldSquareHash n m s₁ = fieldSquareHash n m s₂ := by
    intro m
    rw [fieldSquareHash_eq_add_sum_sq, fieldSquareHash_eq_add_sum_sq]
    congr 1
    let e : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have hperm : ∀ i : Fin n, s₂ i = s₁ (e i) := by
      intro i
      by_cases h0 : i = ⟨0, by omega⟩
      · subst h0
        simp [e, s₁, s₂]
      · by_cases h1 : i = ⟨1, by omega⟩
        · subst h1
          simp [e, s₁, s₂]
        · have he : e i = i := Equiv.swap_apply_of_ne_of_ne h0 h1
          have hv0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
          have hv1 : i.val ≠ 1 := fun h => h1 (Fin.ext h)
          simp [he, s₁, s₂, hv0, hv1]
    simp only [hperm]
    exact (Equiv.sum_comp e (fun i => s₁ i ^ 2)).symm
  exact hε.not_ge (hh.one_le_of_forall_eq hne hcoll)

end FiniteFieldDefs

section FiniteFieldUniversal

variable {F : Type*} [Field F] [Fintype F]

/-- **Section 2**: `fieldMultilinear` is strongly universal over fixed-length strings `Fin n → F`.
-/
theorem isPairwiseIndependentHash_fieldMultilinear [DecidableEq F] (n : ℕ) :
    IsPairwiseIndependentHash (fieldMultilinear (F := F) n) := by
  let e : (Fin n → F) × F ≃ (Fin (n + 1) → F) :=
    { toFun := fun p => Fin.cons p.2 p.1
      invFun := fun m => (fun i => m i.succ, m 0)
      left_inv := fun ⟨v, a⟩ => by ext i <;> simp
      right_inv := fun m => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp }
  let g : (Fin n → F) →+ (Fin n → F) → F :=
    { toFun := fun k s => ∑ i : Fin n, k i * s i
      map_zero' := by ext s; simp
      map_add' := fun k₁ k₂ => by ext s; simp [add_mul, Finset.sum_add_distrib] }
  have hpi : IsPairwiseIndependentHash (fun (p : (Fin n → F) × F) (s : Fin n → F) =>
      g p.1 s + p.2) := by
    refine isPairwiseIndependentHash_add_of_surjective g fun s₁ s₂ hs y => ?_
    have hex : ∃ j : Fin n, s₁ j ≠ s₂ j := by
      by_contra hall
      push Not at hall
      exact hs (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hdiff : s₁ j - s₂ j ≠ 0 := sub_ne_zero.2 hj
    refine ⟨fun i => if i = j then y * (s₁ j - s₂ j)⁻¹ else 0, ?_⟩
    simp only [g, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ← mul_sub,
      ite_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte, mul_assoc,
      inv_mul_cancel₀ hdiff, mul_one]
  have hrew : fieldMultilinear (F := F) n =
      fun m s => g (e.symm m).1 s + (e.symm m).2 := by
    funext m s
    simp only [fieldMultilinear, g, e, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Equiv.coe_fn_symm_mk]
    ring
  rw [hrew]
  exact hpi.comp_seedEquiv e.symm

/-- **Section 2**: `fieldMultilinearVar` is strongly universal over variable-length strings of
length at most `N` that do not end with `0`. -/
theorem isPairwiseIndependentHash_fieldMultilinearVar [DecidableEq F] (N : ℕ) :
    IsPairwiseIndependentHash (fieldMultilinearVar (F := F) N) := by
  have h : (fieldMultilinearVar (F := F) N) =
      fun m => fieldMultilinear (F := F) N m ∘ NonZeroEndingString.zeroPad := by
    funext m s
    exact fieldMultilinearVar_eq_zeroPad N m s
  rw [h]
  exact (isPairwiseIndependentHash_fieldMultilinear (F := F) N).comp
    NonZeroEndingString.zeroPad_injective

/-- **Section 2 (append-1 corollary)**: appending `1 : F` makes `fieldMultilinearVar` strongly
universal over arbitrary variable-length strings of length at most `N`. -/
theorem isPairwiseIndependentHash_fieldMultilinearVar_appendOne [DecidableEq F] (N : ℕ) :
    IsPairwiseIndependentHash
      (fun (m : Fin (N + 2) → F) (s : {l : List F // l.length ≤ N}) =>
        fieldMultilinearVar (N + 1) m (NonZeroEndingString.appendOne s)) :=
  (isPairwiseIndependentHash_fieldMultilinearVar (F := F) (N + 1)).comp
    NonZeroEndingString.appendOne_injective

/-- **Section 2, Equation (1)**: `fieldMultilinearHM` is strongly universal over fixed-length
even strings `Fin (2 * k) → F`. -/
theorem isPairwiseIndependentHash_fieldMultilinearHM [DecidableEq F] (k : ℕ) :
    IsPairwiseIndependentHash (fieldMultilinearHM (F := F) k) := by
  let e : (Fin (2 * k) → F) × F ≃ (Fin (2 * k + 1) → F) :=
    { toFun := fun p => Fin.cons p.2 p.1
      invFun := fun m => (fun i => m i.succ, m 0)
      left_inv := fun ⟨v, a⟩ => by ext i <;> simp
      right_inv := fun m => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp }
  let g : (Fin (2 * k) → F) → (Fin (2 * k) → F) → F := fun r s =>
    ∑ i : Fin k,
      (r ⟨2 * i.val, by omega⟩ + s ⟨2 * i.val, by omega⟩) *
        (r ⟨2 * i.val + 1, by omega⟩ + s ⟨2 * i.val + 1, by omega⟩)
  have hpi : IsPairwiseIndependentHash (fun (p : (Fin (2 * k) → F) × F) (s : Fin (2 * k) → F) =>
      g p.1 s + p.2) := by
    refine isPairwiseIndependentHash_add_of_shift g fun s₁ s₂ hs c => ?_
    have hex : ∃ j : Fin (2 * k), s₁ j ≠ s₂ j := by
      by_contra hall
      push Not at hall
      exact hs (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hdiff : s₁ j - s₂ j ≠ 0 := sub_ne_zero.2 hj
    let p : Fin k := ⟨j.val / 2, by omega⟩
    let δ : F := c * (s₁ j - s₂ j)⁻¹
    have hδ : δ * (s₁ j - s₂ j) = c := by
      simp only [δ, mul_assoc, inv_mul_cancel₀ hdiff, mul_one]
    by_cases hpar : j.val % 2 = 0
    · let idx : Fin (2 * k) := ⟨2 * p.val + 1, by omega⟩
      let shift : Fin (2 * k) → F := fun t => if t = idx then δ else 0
      refine ⟨Equiv.addRight shift, fun r => ?_⟩
      change g (r + shift) s₁ - g (r + shift) s₂ = g r s₁ - g r s₂ + c
      simp only [g, ← Finset.sum_sub_distrib, Pi.add_apply]
      have hterm : ∀ i : Fin k,
          ((r ⟨2 * i.val, by omega⟩ + shift ⟨2 * i.val, by omega⟩ + s₁ ⟨2 * i.val, by omega⟩) *
            (r ⟨2 * i.val + 1, by omega⟩ + shift ⟨2 * i.val + 1, by omega⟩ +
              s₁ ⟨2 * i.val + 1, by omega⟩) -
           (r ⟨2 * i.val, by omega⟩ + shift ⟨2 * i.val, by omega⟩ + s₂ ⟨2 * i.val, by omega⟩) *
            (r ⟨2 * i.val + 1, by omega⟩ + shift ⟨2 * i.val + 1, by omega⟩ +
              s₂ ⟨2 * i.val + 1, by omega⟩)) =
          ((r ⟨2 * i.val, by omega⟩ + s₁ ⟨2 * i.val, by omega⟩) *
            (r ⟨2 * i.val + 1, by omega⟩ + s₁ ⟨2 * i.val + 1, by omega⟩) -
           (r ⟨2 * i.val, by omega⟩ + s₂ ⟨2 * i.val, by omega⟩) *
            (r ⟨2 * i.val + 1, by omega⟩ + s₂ ⟨2 * i.val + 1, by omega⟩)) +
          (if i = p then c else 0) := by
        intro i
        have hne_even : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ≠ idx := by
          intro heq
          have hval : 2 * i.val = 2 * p.val + 1 := congrArg Fin.val heq
          omega
        have hs_even : shift ⟨2 * i.val, by omega⟩ = 0 := ite_eq_right hne_even
        rw [hs_even]
        rcases eq_or_ne i p with rfl | hip
        · have hs_odd : shift ⟨2 * p.val + 1, by omega⟩ = δ := ite_eq_left rfl
          have heq_j : (⟨2 * p.val, by omega⟩ : Fin (2 * k)) = j :=
            Fin.ext (by simp only [p]; omega)
          rw [hs_odd, ite_eq_left rfl, heq_j]
          linear_combination hδ
        · have hne_odd : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ≠ idx := by
            intro heq
            have hval : 2 * i.val + 1 = 2 * p.val + 1 := congrArg Fin.val heq
            exact hip (Fin.ext (by omega))
          have hs_odd : shift ⟨2 * i.val + 1, by omega⟩ = 0 := ite_eq_right hne_odd
          rw [hs_odd, ite_eq_right hip]
          ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    · let idx : Fin (2 * k) := ⟨2 * p.val, by omega⟩
      let shift : Fin (2 * k) → F := fun t => if t = idx then δ else 0
      refine ⟨Equiv.addRight shift, fun r => ?_⟩
      change g (r + shift) s₁ - g (r + shift) s₂ = g r s₁ - g r s₂ + c
      simp only [g, ← Finset.sum_sub_distrib, Pi.add_apply]
      have hterm : ∀ i : Fin k,
          ((r ⟨2 * i.val, by omega⟩ + shift ⟨2 * i.val, by omega⟩ + s₁ ⟨2 * i.val, by omega⟩) *
            (r ⟨2 * i.val + 1, by omega⟩ + shift ⟨2 * i.val + 1, by omega⟩ +
              s₁ ⟨2 * i.val + 1, by omega⟩) -
           (r ⟨2 * i.val, by omega⟩ + shift ⟨2 * i.val, by omega⟩ + s₂ ⟨2 * i.val, by omega⟩) *
            (r ⟨2 * i.val + 1, by omega⟩ + shift ⟨2 * i.val + 1, by omega⟩ +
              s₂ ⟨2 * i.val + 1, by omega⟩)) =
          ((r ⟨2 * i.val, by omega⟩ + s₁ ⟨2 * i.val, by omega⟩) *
            (r ⟨2 * i.val + 1, by omega⟩ + s₁ ⟨2 * i.val + 1, by omega⟩) -
           (r ⟨2 * i.val, by omega⟩ + s₂ ⟨2 * i.val, by omega⟩) *
            (r ⟨2 * i.val + 1, by omega⟩ + s₂ ⟨2 * i.val + 1, by omega⟩)) +
          (if i = p then c else 0) := by
        intro i
        have hne_odd : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ≠ idx := by
          intro heq
          have hval : 2 * i.val + 1 = 2 * p.val := congrArg Fin.val heq
          omega
        have hs_odd : shift ⟨2 * i.val + 1, by omega⟩ = 0 := ite_eq_right hne_odd
        rw [hs_odd]
        rcases eq_or_ne i p with rfl | hip
        · have hs_even : shift ⟨2 * p.val, by omega⟩ = δ := ite_eq_left rfl
          have heq_j : (⟨2 * p.val + 1, by omega⟩ : Fin (2 * k)) = j :=
            Fin.ext (by simp only [p]; omega)
          rw [hs_even, ite_eq_left rfl, heq_j]
          linear_combination hδ
        · have hne_even : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ≠ idx := by
            intro heq
            have hval : 2 * i.val = 2 * p.val := congrArg Fin.val heq
            exact hip (Fin.ext (by omega))
          have hs_even : shift ⟨2 * i.val, by omega⟩ = 0 := ite_eq_right hne_even
          rw [hs_even, ite_eq_right hip]
          ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  have hrew : fieldMultilinearHM (F := F) k =
      fun m s => g (e.symm m).1 s + (e.symm m).2 := by
    funext m s
    simp only [fieldMultilinearHM, g, e, Equiv.coe_fn_symm_mk]
    rw [add_comm]
    congr 1
  rw [hrew]
  exact hpi.comp_seedEquiv e.symm

/-- **Section 2, Equation (1) (odd length)**: finite-field `Multilinear-HM` applied to fixed-length
odd strings padded with a trailing zero is strongly universal. -/
theorem isPairwiseIndependentHash_fieldMultilinearHMOdd [DecidableEq F] (k : ℕ) :
    IsPairwiseIndependentHash (fun (m : Fin (2 * (k + 1) + 1) → F) (s : Fin (2 * k + 1) → F) =>
      fieldMultilinearHM (F := F) (k + 1) m (padOddWithZero k s)) :=
  (isPairwiseIndependentHash_fieldMultilinearHM (F := F) (k + 1)).comp
    (padOddWithZero_injective k)

/-- **Counterexample to literal variable-length finite-field `Multilinear-HM`** (Section 2,
`main.tex:171-174`): when `2 ≤ N`, the two distinct non-zero-ending strings `[0, 1]` and
`[0, 1, 0, 1]` collide whenever `m 3 = 0` or `m 4 + 1 = 0`, giving collision probability
`(2 |F| - 1) / |F| ^ 2 > 1 / |F|`, so `fieldMultilinearHMVar` is neither universal nor strongly
universal over any finite field `F`. -/
theorem not_isTwoUniversal_fieldMultilinearHMVar {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsTwoUniversal (PMF.uniformOfFintype (Fin (2 * N + 1) → F))
        (fieldMultilinearHMVar (F := F) N) := by
  classical
  intro hh
  let s₁ : NonZeroEndingString F (2 * N) :=
    ⟨[0, 1], by simp; omega, by rw [List.getLast?_cons_cons, List.getLast?_singleton]; simp⟩
  let s₂ : NonZeroEndingString F (2 * N) :=
    ⟨[0, 1, 0, 1], by simp; omega, by
      rw [List.getLast?_cons_cons, List.getLast?_cons_cons, List.getLast?_cons_cons,
        List.getLast?_singleton]
      simp⟩
  have hne : s₁ ≠ s₂ := by
    intro heq
    have hd : ([0, 1] : List F).length = ([0, 1, 0, 1] : List F).length :=
      congrArg (fun s => s.data.length) heq
    simp at hd
  have hdiff : ∀ m : Fin (2 * N + 1) → F,
      fieldMultilinearHMVar N m s₂ - fieldMultilinearHMVar N m s₁ =
        m ⟨3, by omega⟩ * (m ⟨4, by omega⟩ + 1) := by
    intro m
    have hlen1 : (s₁.data.length + 1) / 2 = 1 := by simp [s₁]
    have hlen2 : (s₂.data.length + 1) / 2 = 2 := by simp [s₂]
    have hs1 : fieldMultilinearHMVar N m s₁ =
        m 0 + (m ⟨1, by omega⟩ + 0) * (m ⟨2, by omega⟩ + 1) := by
      dsimp only [fieldMultilinearHMVar]
      congr 1
      refine (Fintype.sum_equiv (finCongr hlen1) _ (fun i : Fin 1 =>
          (m ⟨2 * i.val + 1, by omega⟩ + s₁.zeroPad ⟨2 * i.val, by omega⟩) *
            (m ⟨2 * i.val + 2, by omega⟩ + s₁.zeroPad ⟨2 * i.val + 1, by omega⟩))
          (fun _ => rfl)).trans ?_
      rw [Fin.sum_univ_one]
      simp [NonZeroEndingString.zeroPad, s₁]
    have hs2 : fieldMultilinearHMVar N m s₂ =
        m 0 + ((m ⟨1, by omega⟩ + 0) * (m ⟨2, by omega⟩ + 1) +
          (m ⟨3, by omega⟩ + 0) * (m ⟨4, by omega⟩ + 1)) := by
      dsimp only [fieldMultilinearHMVar]
      congr 1
      refine (Fintype.sum_equiv (finCongr hlen2) _ (fun i : Fin 2 =>
          (m ⟨2 * i.val + 1, by omega⟩ + s₂.zeroPad ⟨2 * i.val, by omega⟩) *
            (m ⟨2 * i.val + 2, by omega⟩ + s₂.zeroPad ⟨2 * i.val + 1, by omega⟩))
          (fun _ => rfl)).trans ?_
      rw [Fin.sum_univ_two]
      simp [NonZeroEndingString.zeroPad, s₂]
    rw [hs1, hs2]
    ring
  have hcoll_iff : ∀ m : Fin (2 * N + 1) → F,
      fieldMultilinearHMVar N m s₁ = fieldMultilinearHMVar N m s₂ ↔
        m ⟨3, by omega⟩ = 0 ∨ m ⟨4, by omega⟩ = -1 := by
    intro m
    rw [eq_comm, ← sub_eq_zero, hdiff m, mul_eq_zero, add_eq_zero_iff_eq_neg]
  let idx3 : Fin (2 * N + 1) := ⟨3, by omega⟩
  let idx4 : Fin (2 * N + 1) := ⟨4, by omega⟩
  have hidx_ne : idx3 ≠ idx4 := by
    intro heq
    have hval : (3 : ℕ) = 4 := congrArg Fin.val heq
    omega
  let e : (Fin (2 * N + 1) → F) ≃
      (F × F) × ({i : Fin (2 * N + 1) // i ≠ idx3 ∧ i ≠ idx4} → F) :=
    { toFun := fun m => ((m idx3, m idx4), fun i => m i.val)
      invFun := fun p i =>
        if hi3 : i = idx3 then p.1.1
        else if hi4 : i = idx4 then p.1.2
        else p.2 ⟨i, hi3, hi4⟩
      left_inv := fun m => funext fun i => by
        by_cases hi3 : i = idx3
        · subst hi3; simp
        · by_cases hi4 : i = idx4
          · subst hi4; simp [hi3]
          · simp [hi3, hi4]
      right_inv := fun ⟨⟨a, b⟩, f⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) (funext fun ⟨i, hi3, hi4⟩ => ?_)
        · simp
        · simp [hidx_ne.symm]
        · simp [hi3, hi4] }
  have hcard_bad : #{m : Fin (2 * N + 1) → F | m idx3 = 0 ∨ m idx4 = -1} =
      (2 * Fintype.card F - 1) *
        Fintype.card ({i : Fin (2 * N + 1) // i ≠ idx3 ∧ i ≠ idx4} → F) := by
    have hset : #{m : Fin (2 * N + 1) → F | m idx3 = 0 ∨ m idx4 = -1} =
        #{p : (F × F) × ({i : Fin (2 * N + 1) // i ≠ idx3 ∧ i ≠ idx4} → F) |
          p.1.1 = 0 ∨ p.1.2 = -1} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv e fun _ => Iff.rfl)
    rw [hset]
    have hprod :
        (univ.filter fun p : (F × F) × ({i : Fin (2 * N + 1) // i ≠ idx3 ∧ i ≠ idx4} → F) =>
            p.1.1 = 0 ∨ p.1.2 = -1) =
          (univ.filter fun q : F × F => q.1 = 0 ∨ q.2 = -1) ×ˢ univ := by
      ext ⟨q, f⟩; simp
    change #(univ.filter fun p : (F × F) × ({i : Fin (2 * N + 1) // i ≠ idx3 ∧ i ≠ idx4} → F) =>
        p.1.1 = 0 ∨ p.1.2 = -1) = _
    rw [hprod, card_product, card_univ]
    congr 1
    have hunion : (univ.filter fun q : F × F => q.1 = 0 ∨ q.2 = -1) =
        (univ.filter fun q : F × F => q.1 = 0) ∪ (univ.filter fun q : F × F => q.2 = -1) := by
      ext q; simp
    have hinter : (univ.filter fun q : F × F => q.1 = 0) ∩
        (univ.filter fun q : F × F => q.2 = -1) = {(0, -1)} := by
      ext ⟨a, b⟩; simp
    have hc1 : #(univ.filter fun q : F × F => q.1 = 0) = Fintype.card F := by
      have h : (univ.filter fun q : F × F => q.1 = 0) = {(0 : F)} ×ˢ (univ : Finset F) := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [h, card_product, card_singleton, one_mul, card_univ]
    have hc2 : #(univ.filter fun q : F × F => q.2 = -1) = Fintype.card F := by
      have h : (univ.filter fun q : F × F => q.2 = -1) = (univ : Finset F) ×ˢ {(-1 : F)} := by
        ext ⟨a, b⟩; simp [eq_comm]
      rw [h, card_product, card_singleton, mul_one, card_univ]
    have hinc := Finset.card_union_add_card_inter
      (univ.filter fun q : F × F => q.1 = 0) (univ.filter fun q : F × F => q.2 = -1)
    rw [← hunion, hinter, card_singleton, hc1, hc2] at hinc
    omega
  have hcard_tot : Fintype.card (Fin (2 * N + 1) → F) =
      (Fintype.card F * Fintype.card F) *
        Fintype.card ({i : Fin (2 * N + 1) // i ≠ idx3 ∧ i ≠ idx4} → F) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod]
  have hbound := hh.sum_ite_le hne
  have hsum :
      (∑ m : Fin (2 * N + 1) → F,
          if fieldMultilinearHMVar N m s₁ = fieldMultilinearHMVar N m s₂ then
            ((PMF.uniformOfFintype (Fin (2 * N + 1) → F) m).toReal)
          else 0) =
        (#{m : Fin (2 * N + 1) → F | m idx3 = 0 ∨ m idx4 = -1} : ℝ) /
          Fintype.card (Fin (2 * N + 1) → F) := by
    have hcongr : ∀ m : Fin (2 * N + 1) → F,
        (if fieldMultilinearHMVar N m s₁ = fieldMultilinearHMVar N m s₂ then
            ((PMF.uniformOfFintype (Fin (2 * N + 1) → F) m).toReal) else 0) =
        (if m idx3 = 0 ∨ m idx4 = -1 then (Fintype.card (Fin (2 * N + 1) → F) : ℝ)⁻¹ else 0) := by
      intro m
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcoll_iff]
      rfl
    rw [Finset.sum_congr rfl fun m _ => hcongr m, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, div_eq_mul_inv]
  have hbound' :
      (#{m : Fin (2 * N + 1) → F | m idx3 = 0 ∨ m idx4 = -1} : ℝ) /
          Fintype.card (Fin (2 * N + 1) → F) ≤ (Fintype.card F : ℝ)⁻¹ := by
    rw [← hsum]
    convert hbound using 1
  rw [hcard_bad, hcard_tot] at hbound'
  have hF2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hrest_pos :
      (0 : ℝ) < Fintype.card ({i : Fin (2 * N + 1) // i ≠ idx3 ∧ i ≠ idx4} → F) :=
    Nat.cast_pos.2 Fintype.card_pos
  have hF_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.2 Fintype.card_pos
  have hF_ge2 : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast hF2
  push_cast [Nat.cast_sub (show 1 ≤ 2 * Fintype.card F by omega)] at hbound'
  rw [div_le_iff₀ (by positivity)] at hbound'
  have hcancel :
      ((2 * (Fintype.card F : ℝ) - 1) *
          Fintype.card ({i : Fin (2 * N + 1) // i ≠ idx3 ∧ i ≠ idx4} → F)) ≤
        (Fintype.card F : ℝ) *
          Fintype.card ({i : Fin (2 * N + 1) // i ≠ idx3 ∧ i ≠ idx4} → F) := by
    have hmul : (Fintype.card F : ℝ)⁻¹ * ((Fintype.card F : ℝ) * Fintype.card F *
        Fintype.card ({i : Fin (2 * N + 1) // i ≠ idx3 ∧ i ≠ idx4} → F)) =
      Fintype.card F * Fintype.card ({i : Fin (2 * N + 1) // i ≠ idx3 ∧ i ≠ idx4} → F) := by
      field_simp
    linarith
  nlinarith

/-- Corollary: literal variable-length finite-field `Multilinear-HM` is not strongly universal. -/
theorem not_isPairwiseIndependentHash_fieldMultilinearHMVar [DecidableEq F] {N : ℕ} (hN : 2 ≤ N) :
    ¬ IsPairwiseIndependentHash (fieldMultilinearHMVar (F := F) N) := fun hh =>
  not_isTwoUniversal_fieldMultilinearHMVar hN hh.isTwoUniversal

/-- The zero-padded variable-length finite-field `Multilinear-HM` family is strongly universal. -/
theorem isPairwiseIndependentHash_fieldMultilinearHMPadded [DecidableEq F] (N : ℕ) :
    IsPairwiseIndependentHash (fieldMultilinearHMPadded (F := F) N) :=
  (isPairwiseIndependentHash_fieldMultilinearHM (F := F) N).comp
    NonZeroEndingString.zeroPad_injective

end FiniteFieldUniversal

end Papers.arxiv_1202_4961

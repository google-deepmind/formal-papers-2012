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

public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_1202_4961.AlmostInvertible
public import Papers.arxiv_1202_4961.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Strongly Universal Multilinear String Hashing in `ℤ / 2 ^ K ℤ`

This module formalizes Theorem 1 and the companion positive
results from Sections 3 and Appendix A of Daniel Lemire and Owen Kaser, "Strongly universal string
hashing is fast" (`arXiv:1202.4961`): fixed-length and variable-length **Multilinear**,
Dietzfelbinger's linear family, **Multilinear (2-by-2)**, and fixed-length even and padded-odd
**Multilinear-HM**.

## Main definitions

* `Papers.arxiv_1202_4961.shiftModDiv`: `(u % 2 ^ K) / 2 ^ (L - 1)` in `Fin (2 ^ (K + 1 - L))`.
* `Papers.arxiv_1202_4961.NonZeroEndingWord`: variable-length strings of `L`-bit characters
  (`Fin (2 ^ L)`) of bounded length not ending with `0`.
* `Papers.arxiv_1202_4961.multilinearHash`, `Papers.arxiv_1202_4961.multilinearVarHash`,
  `Papers.arxiv_1202_4961.dietzfelbingerHash`,
  `Papers.arxiv_1202_4961.multilinearTwoByTwoHash`: **Multilinear** variants.
* `Papers.arxiv_1202_4961.multilinearHMHash`, `Papers.arxiv_1202_4961.multilinearHMOddHash`:
  fixed-length even and padded-odd **Multilinear-HM**.

## Main results

* `Papers.arxiv_1202_4961.isPairwiseIndependentHash_of_almostLinear_diff`: reusable Theorem-1
  counting reduction via Proposition 1 (`card_filter_almostInvertible`).
* `Papers.arxiv_1202_4961.isPairwiseIndependentHash_multilinearHash`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_multilinearVarHash`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_multilinearVarHash_appendOne`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_dietzfelbingerHash`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_multilinearTwoByTwoHash`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_multilinearHMHash`,
  `isPairwiseIndependentHash_multilinearHMOddHash`: **Theorem 1** and its linear, 2-by-2, and
  odd-length consequences.
-/

public section

namespace Papers.arxiv_1202_4961

open Cslib.Probability Finset
open scoped BigOperators

/-! ### Core projection and variable-length `L`-bit word carrier -/

/-- The `(K - L + 1)`-bit hash output `(u % 2 ^ K) / 2 ^ (L - 1)` for `1 ≤ L` and `L - 1 ≤ K`. -/
def shiftModDiv (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (u : ℕ) : Fin (2 ^ (K + 1 - L)) :=
  ⟨(u % 2 ^ K) / 2 ^ (L - 1), by
    have h2K : 2 ^ K = 2 ^ (L - 1) * 2 ^ (K + 1 - L) := by
      rw [← pow_add]
      congr 1
      omega
    exact Nat.div_lt_of_lt_mul (h2K ▸ Nat.mod_lt u (by positivity))⟩

/-- Semantic evaluation of `shiftModDiv` on `.val`. -/
@[simp]
theorem shiftModDiv_val (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (u : ℕ) :
    (shiftModDiv K L hL hKL u).val = (u % 2 ^ K) / 2 ^ (L - 1) := by rfl

/-- A variable-length string of `L`-bit characters (`Fin (2 ^ L)`) of length at most `N` that does
not end with the zero character `0`. -/
@[ext]
structure NonZeroEndingWord (L N : ℕ) where
  /-- The underlying list of `L`-bit characters. -/
  data : List (Fin (2 ^ L))
  /-- Length bound `data.length ≤ N`. -/
  length_le : data.length ≤ N
  /-- The string does not end with the zero character `0`. -/
  last_ne_zero : data.getLast? ≠ some ⟨0, by positivity⟩

namespace NonZeroEndingWord

variable {L N : ℕ}

/-- Zero-pad a variable-length `L`-bit word to fixed length `N`. -/
def zeroPad (s : NonZeroEndingWord L N) : Fin N → Fin (2 ^ L) :=
  fun i => if h : i.val < s.data.length then s.data[i.val] else ⟨0, by positivity⟩

/-- `zeroPad` returns the character at index `i` when `i < s.data.length`. -/
@[simp]
theorem zeroPad_of_lt (s : NonZeroEndingWord L N) {i : Fin N} (hi : i.val < s.data.length) :
    s.zeroPad i = s.data[i.val] :=
  dite_eq_left hi

/-- `zeroPad` returns `0` at index `i` when `s.data.length ≤ i`. -/
@[simp]
theorem zeroPad_of_ge (s : NonZeroEndingWord L N) {i : Fin N} (hi : s.data.length ≤ i.val) :
    s.zeroPad i = ⟨0, by positivity⟩ :=
  dite_eq_right (Nat.not_lt.2 hi)

/-- Zero-padding is injective on `NonZeroEndingWord L N`. -/
theorem zeroPad_injective : Function.Injective (zeroPad (L := L) (N := N)) := by
  have hle : ∀ {a b : NonZeroEndingWord L N}, a.zeroPad = b.zeroPad →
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
  apply NonZeroEndingWord.ext
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hiN : i < N := hi₁.trans_le s.length_le
  have hval := congrFun hst ⟨i, hiN⟩
  rw [zeroPad_of_lt s (i := ⟨i, hiN⟩) hi₁, zeroPad_of_lt t (i := ⟨i, hiN⟩) hi₂] at hval
  exact hval

/-- Append the character `1` (for `1 ≤ L`) to an arbitrary word of length at most `N` to produce a
`NonZeroEndingWord L (N + 1)`. -/
def appendOne (hL : 1 ≤ L) (s : {l : List (Fin (2 ^ L)) // l.length ≤ N}) :
    NonZeroEndingWord L (N + 1) where
  data := s.val ++ [⟨1, Nat.one_lt_pow (by omega) (by norm_num)⟩]
  length_le := by simp [s.property]
  last_ne_zero := by
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ []), List.getLast?_singleton,
      ne_eq, Option.some.injEq, Fin.ext_iff]
    omega

/-- Appending `1` is injective on bounded-length `L`-bit words. -/
theorem appendOne_injective (hL : 1 ≤ L) :
    Function.Injective (appendOne (L := L) (N := N) hL) := by
  intro s t h
  have hd := congrArg NonZeroEndingWord.data h
  exact Subtype.ext (List.append_cancel_right hd)

end NonZeroEndingWord

/-! ### Reusable counting engine for Theorem 1 -/

/-- Modular addition by a fixed offset `c` is a permutation of `Fin (2 ^ K)`. -/
def addModTwoPowEquiv (K c : ℕ) : Fin (2 ^ K) ≃ Fin (2 ^ K) where
  toFun m := ⟨(m.val + c) % 2 ^ K, Nat.mod_lt _ (by positivity)⟩
  invFun z := ⟨(z.val + (2 ^ K - c % 2 ^ K)) % 2 ^ K, Nat.mod_lt _ (by positivity)⟩
  left_inv m := Fin.ext (by
    have h2K : 0 < 2 ^ K := by positivity
    have hcm : c % 2 ^ K < 2 ^ K := Nat.mod_lt c h2K
    have hmod : ((m.val + c) % 2 ^ K + (2 ^ K - c % 2 ^ K)) % 2 ^ K = m.val % 2 ^ K := by
      calc ((m.val + c) % 2 ^ K + (2 ^ K - c % 2 ^ K)) % 2 ^ K
          = ((m.val + c) + (2 ^ K - c % 2 ^ K)) % 2 ^ K := Nat.mod_add_mod _ _ _
        _ = (m.val + (c + (2 ^ K - c % 2 ^ K))) % 2 ^ K := by rw [add_assoc]
        _ = (m.val + (c + (2 ^ K - c % 2 ^ K)) % 2 ^ K) % 2 ^ K := (Nat.add_mod_mod _ _ _).symm
        _ = (m.val + (c % 2 ^ K + (2 ^ K - c % 2 ^ K)) % 2 ^ K) % 2 ^ K := by
            rw [Nat.mod_add_mod]
        _ = (m.val + (c % 2 ^ K + (2 ^ K - c % 2 ^ K))) % 2 ^ K := Nat.add_mod_mod _ _ _
        _ = (m.val + 2 ^ K) % 2 ^ K := by congr 2; omega
        _ = m.val % 2 ^ K := Nat.add_mod_right m.val (2 ^ K)
    simpa only [Nat.mod_eq_of_lt m.isLt] using hmod)
  right_inv z := Fin.ext (by
    have h2K : 0 < 2 ^ K := by positivity
    have hcm : c % 2 ^ K < 2 ^ K := Nat.mod_lt c h2K
    have hmod : ((z.val + (2 ^ K - c % 2 ^ K)) % 2 ^ K + c) % 2 ^ K = z.val % 2 ^ K := by
      calc ((z.val + (2 ^ K - c % 2 ^ K)) % 2 ^ K + c) % 2 ^ K
          = ((z.val + (2 ^ K - c % 2 ^ K)) + c) % 2 ^ K := Nat.mod_add_mod _ _ _
        _ = (z.val + ((2 ^ K - c % 2 ^ K) + c)) % 2 ^ K := by rw [add_assoc]
        _ = (z.val + ((2 ^ K - c % 2 ^ K) + c) % 2 ^ K) % 2 ^ K := (Nat.add_mod_mod _ _ _).symm
        _ = (z.val + ((2 ^ K - c % 2 ^ K) + c % 2 ^ K) % 2 ^ K) % 2 ^ K := by
            have hinner :
                ((2 ^ K - c % 2 ^ K) + c) % 2 ^ K =
                ((2 ^ K - c % 2 ^ K) + c % 2 ^ K) % 2 ^ K := (Nat.add_mod_mod _ _ _).symm
            rw [hinner]
        _ = (z.val + ((2 ^ K - c % 2 ^ K) + c % 2 ^ K)) % 2 ^ K := Nat.add_mod_mod _ _ _
        _ = (z.val + 2 ^ K) % 2 ^ K := by congr 2; omega
        _ = z.val % 2 ^ K := Nat.add_mod_right z.val (2 ^ K)
    simpa only [Nat.mod_eq_of_lt z.isLt] using hmod)

/-- Semantic evaluation of `addModTwoPowEquiv` on `.val`. -/
@[simp]
theorem addModTwoPowEquiv_val (K c : ℕ) (m : Fin (2 ^ K)) :
    (addModTwoPowEquiv K c m).val = (m.val + c) % 2 ^ K := by rfl

/-- Modular additive complement in `ℕ`: `u + ((2 ^ K - u % 2 ^ K) + v) ≡ v [MOD 2 ^ K]`. -/
theorem add_modComplement_mod (K u v : ℕ) :
    (u + ((2 ^ K - u % 2 ^ K) + v)) % 2 ^ K = v % 2 ^ K := by
  have h2K : 0 < 2 ^ K := by positivity
  have hum : u % 2 ^ K < 2 ^ K := Nat.mod_lt u h2K
  calc (u + ((2 ^ K - u % 2 ^ K) + v)) % 2 ^ K
      = (u % 2 ^ K + ((2 ^ K - u % 2 ^ K) + v)) % 2 ^ K := (Nat.mod_add_mod _ _ _).symm
    _ = (2 ^ K + v) % 2 ^ K := by congr 1; omega
    _ = v % 2 ^ K := Nat.add_mod_left (2 ^ K) v

/-- Helper: splitting off a single coordinate `j : Fin n` from `Fin n → α`. -/
def piSplitCoordEquiv {n : ℕ} {α : Type*} (j : Fin n) :
    α × ({i : Fin n // i ≠ j} → α) ≃ (Fin n → α) where
  toFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  invFun f := (f j, fun i => f i.val)
  left_inv p := Prod.ext (by simp) (funext fun ⟨i, hi⟩ => by simp [hi])
  right_inv f := funext fun i => by
    by_cases h : i = j
    · subst h; simp
    · simp [h]

/-- Evaluating `piSplitCoordEquiv j (a, r')` at the distinguished coordinate `j` yields `a`. -/
@[simp]
theorem piSplitCoordEquiv_apply_self {n : ℕ} {α : Type*} (j : Fin n)
    (p : α × ({i : Fin n // i ≠ j} → α)) :
    piSplitCoordEquiv j p j = p.1 :=
  dite_eq_left rfl

/-- Evaluating `piSplitCoordEquiv j (a, r')` at any coordinate `i ≠ j` yields `r' ⟨i, hij⟩`. -/
@[simp]
theorem piSplitCoordEquiv_apply_ne {n : ℕ} {α : Type*} {j i : Fin n} (hij : i ≠ j)
    (p : α × ({k : Fin n // k ≠ j} → α)) :
    piSplitCoordEquiv j p i = p.2 ⟨i, hij⟩ :=
  dite_eq_right hij

/-- First projection of `(piSplitCoordEquiv j).symm f` is `f j`. -/
@[simp]
theorem piSplitCoordEquiv_symm_fst {n : ℕ} {α : Type*} (j : Fin n) (f : Fin n → α) :
    ((piSplitCoordEquiv j).symm f).1 = f j := by rfl

/-- Second projection of `(piSplitCoordEquiv j).symm f` restricts `f` to `{k // k ≠ j}`. -/
@[simp]
theorem piSplitCoordEquiv_symm_snd {n : ℕ} {α : Type*} (j : Fin n) (f : Fin n → α)
    (i : {k : Fin n // k ≠ j}) :
    ((piSplitCoordEquiv j).symm f).2 i = f i.val := by rfl

/-- Core two-point counting engine for Theorem 1: if for every `x₁ ≠ x₂` the difference
`F r x₂ - F r x₁` modulo `2 ^ K` isolates a single key coordinate `m_sel` with coefficient
`a ∈ [1, 2 ^ L)`, then `((m₀ + F r x) % 2 ^ K) / 2 ^ (L - 1)` is strongly universal. -/
theorem isPairwiseIndependentHash_of_almostLinear_diff.{u, v} {κ : Type u} {X : Type v} [Fintype κ]
    [Nonempty κ] {K L : ℕ} (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (F : κ → X → ℕ)
    (hdiff : ∀ ⦃x₁ x₂ : X⦄, x₁ ≠ x₂ →
      ∃ (κ' : Type u) (_ : Fintype κ') (e : Fin (2 ^ K) × κ' ≃ κ) (a : ℕ) (ρ : κ' → ℕ),
        1 ≤ a ∧ a < 2 ^ L ∧
        ((∀ m r', (F (e (m, r')) x₁ + (a * m.val + ρ r')) % 2 ^ K = F (e (m, r')) x₂ % 2 ^ K) ∨
         (∀ m r', (F (e (m, r')) x₂ + (a * m.val + ρ r')) % 2 ^ K = F (e (m, r')) x₁ % 2 ^ K))) :
    IsPairwiseIndependentHash
      (fun (p : Fin (2 ^ K) × κ) (x : X) => shiftModDiv K L hL hKL (p.1.val + F p.2 x)) := by
  classical
  have h2K_fac : 2 ^ K = 2 ^ (L - 1) * 2 ^ (K + 1 - L) := by
    rw [← pow_add]; congr 1; omega
  have hcard_one : ∀ (x : X) (y : Fin (2 ^ (K + 1 - L))),
      #{p : Fin (2 ^ K) × κ | shiftModDiv K L hL hKL (p.1.val + F p.2 x) = y} *
        Fintype.card (Fin (2 ^ (K + 1 - L))) = Fintype.card (Fin (2 ^ K) × κ) := by
    intro x y
    have hsum :
        #{p : Fin (2 ^ K) × κ | shiftModDiv K L hL hKL (p.1.val + F p.2 x) = y} =
          ∑ r : κ, #{m₀ : Fin (2 ^ K) | ((1 * m₀.val + F r x) % 2 ^ K) / 2 ^ (L - 1) = y.val} := by
      rw [Finset.card_filter, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun m₀ _ => ?_
      simp [shiftModDiv, Fin.ext_iff]
    have hinner : ∀ r : κ,
        #{m₀ : Fin (2 ^ K) | ((1 * m₀.val + F r x) % 2 ^ K) / 2 ^ (L - 1) = y.val} =
          2 ^ (L - 1) := fun r =>
      card_filter_almostInvertible hL hKL le_rfl (Nat.one_lt_pow (by omega) (by norm_num)) y.isLt
    rw [hsum, Finset.sum_congr rfl fun r _ => hinner r, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    calc Fintype.card κ * 2 ^ (L - 1) * 2 ^ (K + 1 - L)
        = Fintype.card κ * (2 ^ (L - 1) * 2 ^ (K + 1 - L)) := by ring
      _ = 2 ^ K * Fintype.card κ := by rw [← h2K_fac, mul_comm]
  have hcard_two_dir : ∀ {x₁ x₂ : X} {κ' : Type u} [Fintype κ']
      (e : Fin (2 ^ K) × κ' ≃ κ) (a : ℕ) (ρ : κ' → ℕ),
      1 ≤ a → a < 2 ^ L →
      (∀ m r', (F (e (m, r')) x₁ + (a * m.val + ρ r')) % 2 ^ K = F (e (m, r')) x₂ % 2 ^ K) →
      ∀ y₁ y₂ : Fin (2 ^ (K + 1 - L)),
        #{p : Fin (2 ^ K) × κ |
            shiftModDiv K L hL hKL (p.1.val + F p.2 x₁) = y₁ ∧
            shiftModDiv K L hL hKL (p.1.val + F p.2 x₂) = y₂} *
          Fintype.card (Fin (2 ^ (K + 1 - L))) ^ 2 = Fintype.card (Fin (2 ^ K) × κ) := by
    intro x₁ x₂ κ' _ e a ρ ha0 haL hrel y₁ y₂
    let Φ : Fin (2 ^ K) × κ ≃ (Fin (2 ^ K) × κ') × Fin (2 ^ K) :=
      { toFun := fun p =>
          let q := e.symm p.2
          ((addModTwoPowEquiv K (F p.2 x₁) p.1, q.2), q.1)
        invFun := fun t =>
          let r := e (t.2, t.1.2)
          ((addModTwoPowEquiv K (F r x₁)).symm t.1.1, r)
        left_inv := fun ⟨m₀, r⟩ => by
          have hr' : e ((e.symm r).1, (e.symm r).2) = r := e.apply_symm_apply r
          exact Prod.ext (by dsimp only; rw [hr', Equiv.symm_apply_apply]) hr'
        right_inv := fun ⟨⟨z, r'⟩, m⟩ => by
          simp only [Equiv.symm_apply_apply]
          exact Prod.ext
            (Prod.ext ((addModTwoPowEquiv K (F (e (m, r')) x₁)).apply_symm_apply z) rfl) rfl }
    have hpred : ∀ p : Fin (2 ^ K) × κ,
        (shiftModDiv K L hL hKL (p.1.val + F p.2 x₁) = y₁ ∧
         shiftModDiv K L hL hKL (p.1.val + F p.2 x₂) = y₂) ↔
        ((Φ p).1.1.val / 2 ^ (L - 1) = y₁.val ∧
         ((a * (Φ p).2.val + ((Φ p).1.1.val + ρ (Φ p).1.2)) % 2 ^ K) / 2 ^ (L - 1) = y₂.val) := by
      intro ⟨m₀, r⟩
      set q := e.symm r
      have hr : e (q.1, q.2) = r := by simp [q]
      have hz : (Φ (m₀, r)).1.1.val = (m₀.val + F r x₁) % 2 ^ K := rfl
      have hmod2 : (m₀.val + F r x₂) % 2 ^ K =
          (a * q.1.val + ((Φ (m₀, r)).1.1.val + ρ q.2)) % 2 ^ K := by
        have hrel' := hrel q.1 q.2
        rw [hr] at hrel'
        calc (m₀.val + F r x₂) % 2 ^ K
            = (m₀.val + F r x₂ % 2 ^ K) % 2 ^ K := (Nat.add_mod_mod _ _ _).symm
          _ = (m₀.val + (F r x₁ + (a * q.1.val + ρ q.2)) % 2 ^ K) % 2 ^ K := by rw [← hrel']
          _ = (m₀.val + (F r x₁ + (a * q.1.val + ρ q.2))) % 2 ^ K := Nat.add_mod_mod _ _ _
          _ = ((m₀.val + F r x₁) + (a * q.1.val + ρ q.2)) % 2 ^ K := by rw [add_assoc]
          _ = ((m₀.val + F r x₁) % 2 ^ K + (a * q.1.val + ρ q.2)) % 2 ^ K :=
              (Nat.mod_add_mod _ _ _).symm
          _ = (a * q.1.val + ((Φ (m₀, r)).1.1.val + ρ q.2)) % 2 ^ K := by
              rw [hz]; congr 1; ring
      simp only [shiftModDiv, Fin.ext_iff, hmod2]
      rfl
    have hcard_eq :
        #{p : Fin (2 ^ K) × κ |
            shiftModDiv K L hL hKL (p.1.val + F p.2 x₁) = y₁ ∧
            shiftModDiv K L hL hKL (p.1.val + F p.2 x₂) = y₂} =
        #{t : (Fin (2 ^ K) × κ') × Fin (2 ^ K) |
            t.1.1.val / 2 ^ (L - 1) = y₁.val ∧
            ((a * t.2.val + (t.1.1.val + ρ t.1.2)) % 2 ^ K) / 2 ^ (L - 1) = y₂.val} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquiv Φ fun p => hpred p)
    rw [hcard_eq]
    have hsum :
        #{t : (Fin (2 ^ K) × κ') × Fin (2 ^ K) |
            t.1.1.val / 2 ^ (L - 1) = y₁.val ∧
            ((a * t.2.val + (t.1.1.val + ρ t.1.2)) % 2 ^ K) / 2 ^ (L - 1) = y₂.val} =
          ∑ zr : Fin (2 ^ K) × κ',
            if zr.1.val / 2 ^ (L - 1) = y₁.val then
              #{m : Fin (2 ^ K) |
                ((a * m.val + (zr.1.val + ρ zr.2)) % 2 ^ K) / 2 ^ (L - 1) = y₂.val}
            else 0 := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun zr _ => ?_
      by_cases hz1 : zr.1.val / 2 ^ (L - 1) = y₁.val
      · simp only [hz1, true_and, ↓reduceIte, Finset.card_filter]
      · simp [hz1]
    have hinner : ∀ zr : Fin (2 ^ K) × κ',
        #{m : Fin (2 ^ K) |
          ((a * m.val + (zr.1.val + ρ zr.2)) % 2 ^ K) / 2 ^ (L - 1) = y₂.val} = 2 ^ (L - 1) :=
      fun zr => card_filter_almostInvertible hL hKL ha0 haL y₂.isLt
    have hinner_ite : ∀ zr : Fin (2 ^ K) × κ',
        (if zr.1.val / 2 ^ (L - 1) = y₁.val then
          #{m : Fin (2 ^ K) |
            ((a * m.val + (zr.1.val + ρ zr.2)) % 2 ^ K) / 2 ^ (L - 1) = y₂.val}
        else 0) = if zr.1.val / 2 ^ (L - 1) = y₁.val then 2 ^ (L - 1) else 0 := fun zr => by
      by_cases hz1 : zr.1.val / 2 ^ (L - 1) = y₁.val
      · simp only [hz1, ↓reduceIte, hinner]
      · simp [hz1]
    have hsum_val :
        ∑ zr : Fin (2 ^ K) × κ', (if zr.1.val / 2 ^ (L - 1) = y₁.val then 2 ^ (L - 1) else 0) =
          2 ^ (L - 1) * Fintype.card κ' * 2 ^ (L - 1) := by
      rw [Fintype.sum_prod_type]
      have hconst : ∀ z : Fin (2 ^ K),
          ∑ _r' : κ', (if z.val / 2 ^ (L - 1) = y₁.val then 2 ^ (L - 1) else 0) =
            if z.val / 2 ^ (L - 1) = y₁.val then Fintype.card κ' * 2 ^ (L - 1) else 0 := by
        intro z
        by_cases hz1 : z.val / 2 ^ (L - 1) = y₁.val <;> simp [hz1]
      simp_rw [hconst]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hz_card : #{z : Fin (2 ^ K) | z.val / 2 ^ (L - 1) = y₁.val} = 2 ^ (L - 1) := by
        simpa [Nat.mod_eq_of_lt] using
          card_filter_almostInvertible (K := K) (L := L) (a := 1) (b := y₁.val) (c := 0)
            hL hKL le_rfl (Nat.one_lt_pow (by omega) (by norm_num)) y₁.isLt
      rw [hz_card, mul_assoc]
    rw [hsum, Finset.sum_congr rfl (fun zr _ => hinner_ite zr), hsum_val,
      Fintype.card_prod, Fintype.card_congr e.symm, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    calc 2 ^ (L - 1) * Fintype.card κ' * 2 ^ (L - 1) * (2 ^ (K + 1 - L)) ^ 2
        = (2 ^ (L - 1) * 2 ^ (K + 1 - L)) * (2 ^ (L - 1) * 2 ^ (K + 1 - L)) *
            Fintype.card κ' := by ring
      _ = 2 ^ K * (2 ^ K * Fintype.card κ') := by rw [← h2K_fac]; ring
  refine isPairwiseIndependentHash_of_card_eq hcard_one ?_
  intro x₁ x₂ hx y₁ y₂
  obtain ⟨κ', _, e, a, ρ, ha0, haL, hdir | hdir⟩ := hdiff hx
  · exact hcard_two_dir e a ρ ha0 haL hdir y₁ y₂
  · have hswap :
        #{p : Fin (2 ^ K) × κ |
            shiftModDiv K L hL hKL (p.1.val + F p.2 x₁) = y₁ ∧
            shiftModDiv K L hL hKL (p.1.val + F p.2 x₂) = y₂} =
        #{p : Fin (2 ^ K) × κ |
            shiftModDiv K L hL hKL (p.1.val + F p.2 x₂) = y₂ ∧
            shiftModDiv K L hL hKL (p.1.val + F p.2 x₁) = y₁} := by
      congr 1; ext p; simp [and_comm]
    rw [hswap]
    exact hcard_two_dir e a ρ ha0 haL hdir y₂ y₁

/-! ### Theorem 1: Multilinear, Variable-Length Multilinear, Dietzfelbinger, and 2-by-2 -/

/-- **Theorem 1 (Multilinear)**: the `(K - L + 1)`-bit fixed-length **Multilinear** hash family
`h(s) = ((m 0 + ∑ i : Fin n, m (i + 1) * s i) % 2 ^ K) / 2 ^ (L - 1)`. -/
def multilinearHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (n : ℕ)
    (m : Fin (n + 1) → Fin (2 ^ K)) (s : Fin n → Fin (2 ^ L)) : Fin (2 ^ (K + 1 - L)) :=
  shiftModDiv K L hL hKL ((m 0).val + ∑ i : Fin n, (m i.succ).val * (s i).val)

/-- **Theorem 1 (`\label{thm:multilinearisstrong}`, Multilinear, fixed-length)**: for integers
`K, L` satisfying `K ≥ L - 1 ≥ 0`, **Multilinear** is strongly universal over fixed-length strings
of `L`-bit characters. -/
theorem isPairwiseIndependentHash_multilinearHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K)
    (n : ℕ) :
    IsPairwiseIndependentHash (multilinearHash K L hL hKL n) := by
  let eHead : Fin (2 ^ K) × (Fin n → Fin (2 ^ K)) ≃ (Fin (n + 1) → Fin (2 ^ K)) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun m => (m 0, fun i => m i.succ)
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
      right_inv := fun m => funext fun i => Fin.cases rfl (fun _ => rfl) i }
  let F : (Fin n → Fin (2 ^ K)) → (Fin n → Fin (2 ^ L)) → ℕ :=
    fun r s => ∑ i : Fin n, (r i).val * (s i).val
  have hpi : IsPairwiseIndependentHash
      (fun (p : Fin (2 ^ K) × (Fin n → Fin (2 ^ K))) (s : Fin n → Fin (2 ^ L)) =>
        shiftModDiv K L hL hKL (p.1.val + F p.2 s)) := by
    refine isPairwiseIndependentHash_of_almostLinear_diff hL hKL F ?_
    intro s₁ s₂ hs
    have hex : ∃ j : Fin n, s₁ j ≠ s₂ j := by
      by_contra hall; push Not at hall; exact hs (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hne : (s₁ j).val ≠ (s₂ j).val := fun h => hj (Fin.ext h)
    have hdir : ∀ (t₁ t₂ : Fin n → Fin (2 ^ L)), (t₁ j).val < (t₂ j).val →
        ∃ (a : ℕ) (ρ : ({i : Fin n // i ≠ j} → Fin (2 ^ K)) → ℕ),
          1 ≤ a ∧ a < 2 ^ L ∧
          ∀ m r',
            (F (piSplitCoordEquiv j (m, r')) t₁ + (a * m.val + ρ r')) % 2 ^ K =
              F (piSplitCoordEquiv j (m, r')) t₂ % 2 ^ K := by
      intro t₁ t₂ hlt
      let r0 (r' : {i : Fin n // i ≠ j} → Fin (2 ^ K)) :=
        piSplitCoordEquiv j (⟨0, by positivity⟩, r')
      refine ⟨(t₂ j).val - (t₁ j).val,
        fun r' => (2 ^ K - (∑ i ∈ univ.erase j, (r0 r' i).val * (t₁ i).val) % 2 ^ K) +
          ∑ i ∈ univ.erase j, (r0 r' i).val * (t₂ i).val,
        by omega, by have := (t₂ j).isLt; omega, fun m r' => ?_⟩
      set r := piSplitCoordEquiv j (m, r')
      have hsplit : ∀ t : Fin n → Fin (2 ^ L),
          F r t = m.val * (t j).val + ∑ i ∈ univ.erase j, (r0 r' i).val * (t i).val := by
        intro t
        dsimp only [F]
        rw [← Finset.add_sum_erase _ _ (mem_univ j)]
        congr 1
        · simp [r, piSplitCoordEquiv]
        · refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i ≠ j := (mem_erase.1 hi).1
          simp [r, r0, piSplitCoordEquiv, hij]
      rw [hsplit t₁, hsplit t₂]
      set U₁ := ∑ i ∈ univ.erase j, (r0 r' i).val * (t₁ i).val
      set U₂ := ∑ i ∈ univ.erase j, (r0 r' i).val * (t₂ i).val
      have hadd_j : m.val * (t₁ j).val + ((t₂ j).val - (t₁ j).val) * m.val =
          m.val * (t₂ j).val := by
        rw [mul_comm ((t₂ j).val - (t₁ j).val) m.val, ← mul_add, Nat.add_sub_cancel' hlt.le]
      calc (m.val * (t₁ j).val + U₁ +
              (((t₂ j).val - (t₁ j).val) * m.val + ((2 ^ K - U₁ % 2 ^ K) + U₂))) % 2 ^ K
          = (m.val * (t₂ j).val + (U₁ + ((2 ^ K - U₁ % 2 ^ K) + U₂))) % 2 ^ K := by
            congr 1; linarith
        _ = (m.val * (t₂ j).val + (U₁ + ((2 ^ K - U₁ % 2 ^ K) + U₂)) % 2 ^ K) % 2 ^ K :=
            (Nat.add_mod_mod _ _ _).symm
        _ = (m.val * (t₂ j).val + U₂ % 2 ^ K) % 2 ^ K := by rw [add_modComplement_mod]
        _ = (m.val * (t₂ j).val + U₂) % 2 ^ K := Nat.add_mod_mod _ _ _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨a, ρ, ha0, haL, heq⟩ := hdir s₁ s₂ hlt
      exact ⟨{i : Fin n // i ≠ j} → Fin (2 ^ K), inferInstance, piSplitCoordEquiv j, a, ρ,
        ha0, haL, Or.inl heq⟩
    · obtain ⟨a, ρ, ha0, haL, heq⟩ := hdir s₂ s₁ hgt
      exact ⟨{i : Fin n // i ≠ j} → Fin (2 ^ K), inferInstance, piSplitCoordEquiv j, a, ρ,
        ha0, haL, Or.inr heq⟩
  have hrew : multilinearHash K L hL hKL n =
      fun m s => shiftModDiv K L hL hKL ((eHead.symm m).1.val + F (eHead.symm m).2 s) := by
    funext m s; rfl
  rw [hrew]
  exact hpi.comp_seedEquiv eHead.symm

/-- **Theorem 1 (Multilinear, variable-length)**: evaluates **Multilinear** on variable-length
`L`-bit words of length at most `N` (not ending with `0`), summing only up to `s.data.length`. -/
def multilinearVarHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (N : ℕ)
    (m : Fin (N + 1) → Fin (2 ^ K)) (s : NonZeroEndingWord L N) : Fin (2 ^ (K + 1 - L)) :=
  shiftModDiv K L hL hKL
    ((m 0).val + ∑ i : Fin s.data.length,
      (m ⟨i.val + 1, by have := s.length_le; omega⟩).val * (s.data[i.val]).val)

/-- On strings not ending with `0`, `multilinearVarHash` agrees with `multilinearHash` on the
zero-padded fixed-length word. -/
theorem multilinearVarHash_eq_zeroPad (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (N : ℕ)
    (m : Fin (N + 1) → Fin (2 ^ K)) (s : NonZeroEndingWord L N) :
    multilinearVarHash K L hL hKL N m s = multilinearHash K L hL hKL N m s.zeroPad := by
  simp only [multilinearVarHash, multilinearHash]
  congr 2
  have hsub : ∑ i : Fin N, (m i.succ).val * (s.zeroPad i).val =
      ∑ i ∈ univ.filter (fun i : Fin N => i.val < s.data.length),
        (m i.succ).val * (s.zeroPad i).val := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val < s.data.length
    · simp [hi]
    · simp [hi, NonZeroEndingWord.zeroPad_of_ge s (Nat.not_lt.1 hi)]
  rw [hsub]
  symm
  refine Finset.sum_bij
    (fun (i : Fin N) (hi : i ∈ univ.filter (fun i : Fin N => i.val < s.data.length)) =>
      (⟨i.val, (mem_filter.1 hi).2⟩ : Fin s.data.length)) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro i₁ _ i₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
  · intro j _; exact ⟨⟨j.val, j.isLt.trans_le s.length_le⟩, by simp [j.isLt], Fin.ext rfl⟩
  · intro i hi
    have hlt : i.val < s.data.length := (mem_filter.1 hi).2
    simp only [NonZeroEndingWord.zeroPad_of_lt s hlt]
    rfl

/-- **Theorem 1 (`\label{thm:multilinearisstrong}`, Multilinear, variable-length)**:
**Multilinear** is strongly universal over variable-length strings of length at most `N` that do
not end with the zero character. -/
theorem isPairwiseIndependentHash_multilinearVarHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K)
    (N : ℕ) :
    IsPairwiseIndependentHash (multilinearVarHash K L hL hKL N) := by
  have h : multilinearVarHash K L hL hKL N =
      fun m => multilinearHash K L hL hKL N m ∘ NonZeroEndingWord.zeroPad := by
    funext m s
    exact multilinearVarHash_eq_zeroPad K L hL hKL N m s
  rw [h]
  exact (isPairwiseIndependentHash_multilinearHash K L hL hKL N).comp
    NonZeroEndingWord.zeroPad_injective

/-- **Theorem 1 (append-1 corollary, `main.tex:392`)**: appending the character `1` makes
**Multilinear** strongly universal over arbitrary variable-length strings of length at most `N`. -/
theorem isPairwiseIndependentHash_multilinearVarHash_appendOne (K L : ℕ) (hL : 1 ≤ L)
    (hKL : L - 1 ≤ K) (N : ℕ) :
    IsPairwiseIndependentHash
      (fun (m : Fin (N + 2) → Fin (2 ^ K)) (s : {l : List (Fin (2 ^ L)) // l.length ≤ N}) =>
        multilinearVarHash K L hL hKL (N + 1) m (NonZeroEndingWord.appendOne hL s)) :=
  (isPairwiseIndependentHash_multilinearVarHash K L hL hKL (N + 1)).comp
    (NonZeroEndingWord.appendOne_injective hL)

/-- Section 3 Dietzfelbinger linear hash family:
`h (A, B) x = ((A * x + B) % 2 ^ K) / 2 ^ (L - 1)`. -/
def dietzfelbingerHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K)
    (p : Fin (2 ^ K) × Fin (2 ^ K)) (x : Fin (2 ^ L)) : Fin (2 ^ (K + 1 - L)) :=
  shiftModDiv K L hL hKL (p.1.val * x.val + p.2.val)

/-- **Section 3 (Dietzfelbinger linear family)**: for `K ≥ L - 1 ≥ 0`, Dietzfelbinger's linear
family is strongly universal (the `n = 1` specialization of Theorem 1). -/
theorem isPairwiseIndependentHash_dietzfelbingerHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) :
    IsPairwiseIndependentHash (dietzfelbingerHash K L hL hKL) := by
  let eSeed : Fin (2 ^ K) × Fin (2 ^ K) ≃ (Fin 2 → Fin (2 ^ K)) :=
    { toFun := fun p => ![p.2, p.1]
      invFun := fun m => (m 1, m 0)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun m => funext fun i => by fin_cases i <;> rfl }
  let eIn : Fin (2 ^ L) → (Fin 1 → Fin (2 ^ L)) := fun x _ => x
  have hinj : Function.Injective eIn := fun x₁ x₂ h => congrFun h 0
  have hrew : dietzfelbingerHash K L hL hKL =
      fun p x => multilinearHash K L hL hKL 1 (eSeed p) (eIn x) := by
    funext ⟨a, b⟩ x
    simp only [dietzfelbingerHash, multilinearHash, eSeed, eIn, Equiv.coe_fn_mk, Fin.sum_univ_one,
      Matrix.cons_val_zero, Nat.add_comm]
    rfl
  rw [hrew]
  exact ((isPairwiseIndependentHash_multilinearHash K L hL hKL 1).comp hinj).comp_seedEquiv eSeed

/-- Appendix A **Multilinear (2-by-2)** unrolled form for even length `2 * k`. -/
def multilinearTwoByTwoHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (k : ℕ)
    (m : Fin (2 * k + 1) → Fin (2 ^ K)) (s : Fin (2 * k) → Fin (2 ^ L)) : Fin (2 ^ (K + 1 - L)) :=
  shiftModDiv K L hL hKL
    ((m 0).val + ∑ i : Fin k,
      ((m ⟨2 * i.val + 1, by omega⟩).val * (s ⟨2 * i.val, by omega⟩).val +
       (m ⟨2 * i.val + 2, by omega⟩).val * (s ⟨2 * i.val + 1, by omega⟩).val))

/-- **Appendix A**: **Multilinear (2-by-2)** computes the exact same function as **Multilinear**
on even-length strings. -/
theorem multilinearTwoByTwoHash_eq_multilinearHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K)
    (k : ℕ) (m : Fin (2 * k + 1) → Fin (2 ^ K)) (s : Fin (2 * k) → Fin (2 ^ L)) :
    multilinearTwoByTwoHash K L hL hKL k m s = multilinearHash K L hL hKL (2 * k) m s := by
  simp only [multilinearTwoByTwoHash, multilinearHash]
  congr 2
  let e : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun j => (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩)
      left_inv := fun ⟨i, b⟩ => Prod.ext (Fin.ext (by dsimp only; omega))
        (Fin.ext (by dsimp only; omega))
      right_inv := fun j => Fin.ext (by dsimp only; omega) }
  rw [← Fintype.sum_equiv e (fun p => (m (e p).succ).val * (s (e p)).val)
    (fun j => (m j.succ).val * (s j).val) (fun _ => rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  simp [e]

/-- **Appendix A**: **Multilinear (2-by-2)** is strongly universal. -/
theorem isPairwiseIndependentHash_multilinearTwoByTwoHash (K L : ℕ) (hL : 1 ≤ L)
    (hKL : L - 1 ≤ K) (k : ℕ) :
    IsPairwiseIndependentHash (multilinearTwoByTwoHash K L hL hKL k) := by
  have h : multilinearTwoByTwoHash K L hL hKL k = multilinearHash K L hL hKL (2 * k) := by
    funext m s; exact multilinearTwoByTwoHash_eq_multilinearHash K L hL hKL k m s
  rw [h]
  exact isPairwiseIndependentHash_multilinearHash K L hL hKL (2 * k)

/-! ### Theorem 1: Multilinear-HM (fixed-length even & padded odd) -/

/-- **Theorem 1 (Multilinear-HM)**: the `(K - L + 1)`-bit fixed-length even **Multilinear-HM**
hash family summing `(m (2 * i + 1) + s (2 * i)) * (m (2 * i + 2) + s (2 * i + 1))`. -/
def multilinearHMHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (k : ℕ)
    (m : Fin (2 * k + 1) → Fin (2 ^ K)) (s : Fin (2 * k) → Fin (2 ^ L)) : Fin (2 ^ (K + 1 - L)) :=
  shiftModDiv K L hL hKL
    ((m 0).val + ∑ i : Fin k,
      ((m ⟨2 * i.val + 1, by omega⟩).val + (s ⟨2 * i.val, by omega⟩).val) *
      ((m ⟨2 * i.val + 2, by omega⟩).val + (s ⟨2 * i.val + 1, by omega⟩).val))

/-- Pair-term algebraic difference helper for **Multilinear-HM**: when `x₁ < x₂`, isolating `n`
yields `(x₂ - x₁) * n` plus terms independent of `n`. -/
theorem hm_pair_diff_left (K m n x₁ x₂ y₁ y₂ : ℕ) (hx : x₁ < x₂) :
    ((m + x₁) * (n + y₁) +
      ((x₂ - x₁) * n +
        ((2 ^ K - (m * y₁ + x₁ * y₁) % 2 ^ K) + (m * y₂ + x₂ * y₂)))) % 2 ^ K =
      ((m + x₂) * (n + y₂)) % 2 ^ K := by
  have hexp1 : (m + x₁) * (n + y₁) = (m * n + x₁ * n) + (m * y₁ + x₁ * y₁) := by ring
  have hexp2 : (m + x₂) * (n + y₂) = (m * n + x₂ * n) + (m * y₂ + x₂ * y₂) := by ring
  have hx_add : x₁ * n + (x₂ - x₁) * n = x₂ * n := by
    rw [← add_mul, Nat.add_sub_cancel' hx.le]
  rw [hexp1, hexp2]
  set A := m * y₁ + x₁ * y₁
  set B := m * y₂ + x₂ * y₂
  calc (m * n + x₁ * n + A + ((x₂ - x₁) * n + ((2 ^ K - A % 2 ^ K) + B))) % 2 ^ K
      = ((m * n + x₂ * n) + (A + ((2 ^ K - A % 2 ^ K) + B))) % 2 ^ K := by
        congr 1; linarith
    _ = ((m * n + x₂ * n) + (A + ((2 ^ K - A % 2 ^ K) + B)) % 2 ^ K) % 2 ^ K :=
        (Nat.add_mod_mod _ _ _).symm
    _ = ((m * n + x₂ * n) + B % 2 ^ K) % 2 ^ K := by rw [add_modComplement_mod]
    _ = ((m * n + x₂ * n) + B) % 2 ^ K := Nat.add_mod_mod _ _ _

/-- Symmetric pair-term algebraic difference helper for **Multilinear-HM** when `y₁ < y₂`. -/
theorem hm_pair_diff_right (K m n x₁ x₂ y₁ y₂ : ℕ) (hy : y₁ < y₂) :
    ((m + x₁) * (n + y₁) +
      ((y₂ - y₁) * m +
        ((2 ^ K - (x₁ * n + x₁ * y₁) % 2 ^ K) + (x₂ * n + x₂ * y₂)))) % 2 ^ K =
      ((m + x₂) * (n + y₂)) % 2 ^ K := by
  simpa only [mul_comm (m + x₁), mul_comm (m + x₂), mul_comm n, mul_comm y₁, mul_comm y₂] using
    hm_pair_diff_left K n m y₁ y₂ x₁ x₂ hy

/-- Modular sum congruence lifting a single pair difference to a `Fin k` sum of HM pair terms. -/
theorem hm_sum_diff_mod (K L k : ℕ) (r : Fin (2 * k) → Fin (2 ^ K))
    (t₁ t₂ : Fin (2 * k) → Fin (2 ^ L)) (p : Fin k) (a sel remP : ℕ)
    (hp : (((r ⟨2 * p.val, by omega⟩).val + (t₁ ⟨2 * p.val, by omega⟩).val) *
            ((r ⟨2 * p.val + 1, by omega⟩).val + (t₁ ⟨2 * p.val + 1, by omega⟩).val) +
          (a * sel + remP)) % 2 ^ K =
        (((r ⟨2 * p.val, by omega⟩).val + (t₂ ⟨2 * p.val, by omega⟩).val) *
            ((r ⟨2 * p.val + 1, by omega⟩).val + (t₂ ⟨2 * p.val + 1, by omega⟩).val)) % 2 ^ K) :
    let term (t : Fin (2 * k) → Fin (2 ^ L)) (i : Fin k) : ℕ :=
      ((r ⟨2 * i.val, by omega⟩).val + (t ⟨2 * i.val, by omega⟩).val) *
      ((r ⟨2 * i.val + 1, by omega⟩).val + (t ⟨2 * i.val + 1, by omega⟩).val)
    let U₁ := ∑ i ∈ univ.erase p, term t₁ i
    let U₂ := ∑ i ∈ univ.erase p, term t₂ i
    ((∑ i : Fin k, term t₁ i) + (a * sel + (remP + ((2 ^ K - U₁ % 2 ^ K) + U₂)))) % 2 ^ K =
      (∑ i : Fin k, term t₂ i) % 2 ^ K := by
  intro term U₁ U₂
  have h1 : ∑ i : Fin k, term t₁ i = term t₁ p + U₁ := (Finset.add_sum_erase _ _ (mem_univ p)).symm
  have h2 : ∑ i : Fin k, term t₂ i = term t₂ p + U₂ := (Finset.add_sum_erase _ _ (mem_univ p)).symm
  rw [h1, h2]
  calc (term t₁ p + U₁ + (a * sel + (remP + ((2 ^ K - U₁ % 2 ^ K) + U₂)))) % 2 ^ K
      = ((term t₁ p + (a * sel + remP)) + (U₁ + ((2 ^ K - U₁ % 2 ^ K) + U₂))) % 2 ^ K := by
        congr 1; ring
    _ = ((term t₁ p + (a * sel + remP)) % 2 ^ K +
          (U₁ + ((2 ^ K - U₁ % 2 ^ K) + U₂)) % 2 ^ K) % 2 ^ K := Nat.add_mod _ _ _
    _ = (term t₂ p % 2 ^ K + U₂ % 2 ^ K) % 2 ^ K := by rw [hp, add_modComplement_mod]
    _ = (term t₂ p + U₂) % 2 ^ K := (Nat.add_mod _ _ _).symm

/-- **Theorem 1 (`\label{thm:multilinearisstrong}`, Multilinear-HM, fixed-length even)**: for
`K ≥ L - 1 ≥ 0`, **Multilinear-HM** is strongly universal over fixed-length even strings of
`L`-bit characters. -/
theorem isPairwiseIndependentHash_multilinearHMHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K)
    (k : ℕ) :
    IsPairwiseIndependentHash (multilinearHMHash K L hL hKL k) := by
  let eHead : Fin (2 ^ K) × (Fin (2 * k) → Fin (2 ^ K)) ≃ (Fin (2 * k + 1) → Fin (2 ^ K)) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun m => (m 0, fun i => m i.succ)
      left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => rfl)
      right_inv := fun m => funext fun i => Fin.cases rfl (fun _ => rfl) i }
  let F : (Fin (2 * k) → Fin (2 ^ K)) → (Fin (2 * k) → Fin (2 ^ L)) → ℕ :=
    fun r s => ∑ i : Fin k,
      ((r ⟨2 * i.val, by omega⟩).val + (s ⟨2 * i.val, by omega⟩).val) *
      ((r ⟨2 * i.val + 1, by omega⟩).val + (s ⟨2 * i.val + 1, by omega⟩).val)
  have hpi : IsPairwiseIndependentHash
      (fun (p : Fin (2 ^ K) × (Fin (2 * k) → Fin (2 ^ K))) (s : Fin (2 * k) → Fin (2 ^ L)) =>
        shiftModDiv K L hL hKL (p.1.val + F p.2 s)) := by
    refine isPairwiseIndependentHash_of_almostLinear_diff hL hKL F ?_
    intro s₁ s₂ hs
    have hex : ∃ j : Fin (2 * k), s₁ j ≠ s₂ j := by
      by_contra hall; push Not at hall; exact hs (funext hall)
    obtain ⟨j, hj⟩ := hex
    have hne : (s₁ j).val ≠ (s₂ j).val := fun h => hj (Fin.ext h)
    let p : Fin k := ⟨j.val / 2, by omega⟩
    have hdir : ∀ (t₁ t₂ : Fin (2 * k) → Fin (2 ^ L)), (t₁ j).val < (t₂ j).val →
        ∃ (κ' : Type) (_ : Fintype κ') (e : Fin (2 ^ K) × κ' ≃ (Fin (2 * k) → Fin (2 ^ K)))
          (a : ℕ) (ρ : κ' → ℕ),
          1 ≤ a ∧ a < 2 ^ L ∧
          ∀ m r',
            (F (e (m, r')) t₁ + (a * m.val + ρ r')) % 2 ^ K = F (e (m, r')) t₂ % 2 ^ K := by
      intro t₁ t₂ hlt
      by_cases hpar : j.val % 2 = 0
      · let idx : Fin (2 * k) := ⟨2 * p.val + 1, by omega⟩
        have heq_j : (⟨2 * p.val, by omega⟩ : Fin (2 * k)) = j := Fin.ext (by simp only [p]; omega)
        let r0 (r' : {i : Fin (2 * k) // i ≠ idx} → Fin (2 ^ K)) : Fin (2 * k) → Fin (2 ^ K) :=
          piSplitCoordEquiv idx (⟨0, by positivity⟩, r')
        let term0 (r' : {i : Fin (2 * k) // i ≠ idx} → Fin (2 ^ K))
            (t : Fin (2 * k) → Fin (2 ^ L)) (i : Fin k) : ℕ :=
          ((r0 r' ⟨2 * i.val, by omega⟩).val + (t ⟨2 * i.val, by omega⟩).val) *
          ((r0 r' ⟨2 * i.val + 1, by omega⟩).val + (t ⟨2 * i.val + 1, by omega⟩).val)
        refine ⟨{i : Fin (2 * k) // i ≠ idx} → Fin (2 ^ K), inferInstance,
          piSplitCoordEquiv idx, (t₂ j).val - (t₁ j).val,
          fun r' =>
            ((2 ^ K - ((r0 r' ⟨2 * p.val, by omega⟩).val * (t₁ ⟨2 * p.val + 1, by omega⟩).val +
                (t₁ j).val * (t₁ ⟨2 * p.val + 1, by omega⟩).val) % 2 ^ K) +
              ((r0 r' ⟨2 * p.val, by omega⟩).val * (t₂ ⟨2 * p.val + 1, by omega⟩).val +
                (t₂ j).val * (t₂ ⟨2 * p.val + 1, by omega⟩).val)) +
            ((2 ^ K - (∑ i ∈ univ.erase p, term0 r' t₁ i) % 2 ^ K) +
              ∑ i ∈ univ.erase p, term0 r' t₂ i),
          by omega, by have := (t₂ j).isLt; omega, fun m r' => ?_⟩
        set r := piSplitCoordEquiv idx (m, r')
        have hr_even : r ⟨2 * p.val, by omega⟩ = r0 r' ⟨2 * p.val, by omega⟩ := by
          have hne' : (⟨2 * p.val, by omega⟩ : Fin (2 * k)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv; omega
          simp [r, r0, piSplitCoordEquiv, hne']
        have hr_odd : r ⟨2 * p.val + 1, by omega⟩ = m := by
          simp [r, idx, piSplitCoordEquiv]
        have hr_other : ∀ t : Fin (2 * k) → Fin (2 ^ L),
            ∑ i ∈ univ.erase p,
              ((r ⟨2 * i.val, by omega⟩).val + (t ⟨2 * i.val, by omega⟩).val) *
              ((r ⟨2 * i.val + 1, by omega⟩).val + (t ⟨2 * i.val + 1, by omega⟩).val) =
            ∑ i ∈ univ.erase p, term0 r' t i := by
          intro t
          refine Finset.sum_congr rfl fun i hi => ?_
          have hip : i ≠ p := (mem_erase.1 hi).1
          have hne1 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv; omega
          have hne2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv
            exact hip (Fin.ext (by omega))
          simp [r, r0, term0, piSplitCoordEquiv, hne1, hne2]
        have hp_diff := hm_pair_diff_left K (r0 r' ⟨2 * p.val, by omega⟩).val m.val
          (t₁ j).val (t₂ j).val (t₁ ⟨2 * p.val + 1, by omega⟩).val
          (t₂ ⟨2 * p.val + 1, by omega⟩).val hlt
        have hp_diff' :
            (((r ⟨2 * p.val, by omega⟩).val + (t₁ ⟨2 * p.val, by omega⟩).val) *
              ((r ⟨2 * p.val + 1, by omega⟩).val + (t₁ ⟨2 * p.val + 1, by omega⟩).val) +
              (((t₂ j).val - (t₁ j).val) * m.val +
                ((2 ^ K - ((r0 r' ⟨2 * p.val, by omega⟩).val * (t₁ ⟨2 * p.val + 1, by omega⟩).val +
                  (t₁ j).val * (t₁ ⟨2 * p.val + 1, by omega⟩).val) % 2 ^ K) +
                ((r0 r' ⟨2 * p.val, by omega⟩).val * (t₂ ⟨2 * p.val + 1, by omega⟩).val +
                  (t₂ j).val * (t₂ ⟨2 * p.val + 1, by omega⟩).val)))) % 2 ^ K =
            (((r ⟨2 * p.val, by omega⟩).val + (t₂ ⟨2 * p.val, by omega⟩).val) *
              ((r ⟨2 * p.val + 1, by omega⟩).val +
                (t₂ ⟨2 * p.val + 1, by omega⟩).val)) % 2 ^ K := by
          rw [hr_even, hr_odd]
          simpa only [heq_j] using hp_diff
        have htot := hm_sum_diff_mod K L k r t₁ t₂ p ((t₂ j).val - (t₁ j).val) m.val _ hp_diff'
        simpa only [F, hr_other t₁, hr_other t₂] using htot
      · let idx : Fin (2 * k) := ⟨2 * p.val, by omega⟩
        have heq_j : (⟨2 * p.val + 1, by omega⟩ : Fin (2 * k)) = j :=
          Fin.ext (by simp only [p]; omega)
        let r0 (r' : {i : Fin (2 * k) // i ≠ idx} → Fin (2 ^ K)) : Fin (2 * k) → Fin (2 ^ K) :=
          piSplitCoordEquiv idx (⟨0, by positivity⟩, r')
        let term0 (r' : {i : Fin (2 * k) // i ≠ idx} → Fin (2 ^ K))
            (t : Fin (2 * k) → Fin (2 ^ L)) (i : Fin k) : ℕ :=
          ((r0 r' ⟨2 * i.val, by omega⟩).val + (t ⟨2 * i.val, by omega⟩).val) *
          ((r0 r' ⟨2 * i.val + 1, by omega⟩).val + (t ⟨2 * i.val + 1, by omega⟩).val)
        refine ⟨{i : Fin (2 * k) // i ≠ idx} → Fin (2 ^ K), inferInstance,
          piSplitCoordEquiv idx, (t₂ j).val - (t₁ j).val,
          fun r' =>
            ((2 ^ K - ((t₁ ⟨2 * p.val, by omega⟩).val * (r0 r' ⟨2 * p.val + 1, by omega⟩).val +
                (t₁ ⟨2 * p.val, by omega⟩).val * (t₁ j).val) % 2 ^ K) +
              ((t₂ ⟨2 * p.val, by omega⟩).val * (r0 r' ⟨2 * p.val + 1, by omega⟩).val +
                (t₂ ⟨2 * p.val, by omega⟩).val * (t₂ j).val)) +
            ((2 ^ K - (∑ i ∈ univ.erase p, term0 r' t₁ i) % 2 ^ K) +
              ∑ i ∈ univ.erase p, term0 r' t₂ i),
          by omega, by have := (t₂ j).isLt; omega, fun m r' => ?_⟩
        set r := piSplitCoordEquiv idx (m, r')
        have hr_even : r ⟨2 * p.val, by omega⟩ = m := by
          simp [r, idx, piSplitCoordEquiv]
        have hr_odd : r ⟨2 * p.val + 1, by omega⟩ = r0 r' ⟨2 * p.val + 1, by omega⟩ := by
          have hne' : (⟨2 * p.val + 1, by omega⟩ : Fin (2 * k)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv; omega
          simp [r, r0, piSplitCoordEquiv, hne']
        have hr_other : ∀ t : Fin (2 * k) → Fin (2 ^ L),
            ∑ i ∈ univ.erase p,
              ((r ⟨2 * i.val, by omega⟩).val + (t ⟨2 * i.val, by omega⟩).val) *
              ((r ⟨2 * i.val + 1, by omega⟩).val + (t ⟨2 * i.val + 1, by omega⟩).val) =
            ∑ i ∈ univ.erase p, term0 r' t i := by
          intro t
          refine Finset.sum_congr rfl fun i hi => ?_
          have hip : i ≠ p := (mem_erase.1 hi).1
          have hne1 : (⟨2 * i.val, by omega⟩ : Fin (2 * k)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv
            exact hip (Fin.ext (by omega))
          have hne2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * k)) ≠ idx := by
            intro h; have hv := congrArg Fin.val h; simp only [idx] at hv; omega
          simp [r, r0, term0, piSplitCoordEquiv, hne1, hne2]
        have hp_diff := hm_pair_diff_right K m.val (r0 r' ⟨2 * p.val + 1, by omega⟩).val
          (t₁ ⟨2 * p.val, by omega⟩).val (t₂ ⟨2 * p.val, by omega⟩).val
          (t₁ j).val (t₂ j).val hlt
        have hp_diff' :
            (((r ⟨2 * p.val, by omega⟩).val + (t₁ ⟨2 * p.val, by omega⟩).val) *
              ((r ⟨2 * p.val + 1, by omega⟩).val + (t₁ ⟨2 * p.val + 1, by omega⟩).val) +
              (((t₂ j).val - (t₁ j).val) * m.val +
                ((2 ^ K - ((t₁ ⟨2 * p.val, by omega⟩).val * (r0 r' ⟨2 * p.val + 1, by omega⟩).val +
                  (t₁ ⟨2 * p.val, by omega⟩).val * (t₁ j).val) % 2 ^ K) +
                ((t₂ ⟨2 * p.val, by omega⟩).val * (r0 r' ⟨2 * p.val + 1, by omega⟩).val +
                  (t₂ ⟨2 * p.val, by omega⟩).val * (t₂ j).val)))) % 2 ^ K =
            (((r ⟨2 * p.val, by omega⟩).val + (t₂ ⟨2 * p.val, by omega⟩).val) *
              ((r ⟨2 * p.val + 1, by omega⟩).val +
                (t₂ ⟨2 * p.val + 1, by omega⟩).val)) % 2 ^ K := by
          rw [hr_even, hr_odd]
          simpa only [heq_j] using hp_diff
        have htot := hm_sum_diff_mod K L k r t₁ t₂ p ((t₂ j).val - (t₁ j).val) m.val _ hp_diff'
        simpa only [F, hr_other t₁, hr_other t₂] using htot
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨κ', inst, e, a, ρ, ha0, haL, heq⟩ := hdir s₁ s₂ hlt
      exact ⟨κ', inst, e, a, ρ, ha0, haL, Or.inl heq⟩
    · obtain ⟨κ', inst, e, a, ρ, ha0, haL, heq⟩ := hdir s₂ s₁ hgt
      exact ⟨κ', inst, e, a, ρ, ha0, haL, Or.inr heq⟩
  have hrew : multilinearHMHash K L hL hKL k =
      fun m s => shiftModDiv K L hL hKL ((eHead.symm m).1.val + F (eHead.symm m).2 s) := by
    funext m s; rfl
  rw [hrew]
  exact hpi.comp_seedEquiv eHead.symm

/-- Pad an odd-length `L`-bit word `Fin (2 * k + 1) → Fin (2 ^ L)` with one trailing zero. -/
def padOddWord (L k : ℕ) (s : Fin (2 * k + 1) → Fin (2 ^ L)) :
    Fin (2 * (k + 1)) → Fin (2 ^ L) :=
  fun i => if h : i.val < 2 * k + 1 then s ⟨i.val, h⟩ else ⟨0, by positivity⟩

/-- Padding an odd-length `L`-bit word with one trailing zero is injective. -/
theorem padOddWord_injective (L k : ℕ) : Function.Injective (padOddWord L k) := by
  intro s₁ s₂ h
  funext i
  have hi := congrFun h ⟨i.val, by omega⟩
  simpa only [padOddWord, i.isLt, ↓reduceDIte] using hi

/-- **Theorem 1 (Multilinear-HM, fixed-length odd)**: **Multilinear-HM** applied to fixed-length
odd strings padded with one trailing zero character. -/
def multilinearHMOddHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K) (k : ℕ)
    (m : Fin (2 * (k + 1) + 1) → Fin (2 ^ K)) (s : Fin (2 * k + 1) → Fin (2 ^ L)) :
    Fin (2 ^ (K + 1 - L)) :=
  multilinearHMHash K L hL hKL (k + 1) m (padOddWord L k s)

/-- **Theorem 1 (`\label{thm:multilinearisstrong}`, Multilinear-HM, fixed-length odd)**:
**Multilinear-HM** on odd-length strings padded with a single trailing zero is strongly universal.
-/
theorem isPairwiseIndependentHash_multilinearHMOddHash (K L : ℕ) (hL : 1 ≤ L) (hKL : L - 1 ≤ K)
    (k : ℕ) :
    IsPairwiseIndependentHash (multilinearHMOddHash K L hL hKL k) :=
  (isPairwiseIndependentHash_multilinearHMHash K L hL hKL (k + 1)).comp (padOddWord_injective L k)

end Papers.arxiv_1202_4961

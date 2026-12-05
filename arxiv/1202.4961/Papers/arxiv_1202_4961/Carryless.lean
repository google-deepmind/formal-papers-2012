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

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
public import CslibFrontier.Foundations.FieldTheory.Finite.Trinomial
public import CslibFrontier.Probability.PairwiseIndependentHash
public import Mathlib.Algebra.Polynomial.Div
public import Papers.arxiv_1202_4961.Basic
public import Papers.arxiv_1202_4961.Multilinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fast Multilinear Hashing with Carry-less Multiplication and Barrett Reduction (Section 4)

This module formalizes Section 4 (`\label{sec:carryless}`, `main.tex:656-714`) and the Barrett
reduction identity from Appendix B (`\label{appendix:implementationscarryless}`,
`main.tex:1218-1280`) of Daniel Lemire and Owen Kaser, "Strongly universal string hashing is fast"
(`arXiv:1202.4961`).

We reuse `Cslib.clmul`, `Cslib.polyOfCode`, and the polynomial isomorphism lemmas from
`CslibFrontier.Foundations.FieldTheory.Finite.{BinaryField,Trinomial}`.

## Main definitions

* `Papers.arxiv_1202_4961.barrettReduce`: binary-field Barrett reduction
  `((((q / 2 ^ L) ⋆ p) / 2 ^ L) ⋆ p) ⊕ q) mod 2 ^ L`.
* `Papers.arxiv_1202_4961.appendixBPolyCode`: Appendix B polynomial `X ^ 32 + X ^ 7 + X ^ 6 +
  X ^ 2 + 1`.
* `Papers.arxiv_1202_4961.gfMultilinearRaw`, `Papers.arxiv_1202_4961.gfMultilinearHash`:
  **GF Multilinear** (Equation 4) over fixed-length `L`-bit strings.
* `Papers.arxiv_1202_4961.gfMultilinearVarRaw`, `Papers.arxiv_1202_4961.gfMultilinearVarHash`:
  variable-length **GF Multilinear** on strings not ending with zero.
* `Papers.arxiv_1202_4961.gfMultilinearHMRaw`, `Papers.arxiv_1202_4961.gfMultilinearHMHash`,
  `Papers.arxiv_1202_4961.gfMultilinearHMOddHash`: **GF Multilinear-HM** (`main.tex:705`,
  Appendix B) on even- and odd-length strings.

## Main results

* `Papers.arxiv_1202_4961.polyOfCode_barrettReduce`: correctness of binary-field Barrett
  reduction when `deg(p(X) - X ^ L) ≤ L / 2` and `q < 2 ^ (2 * L)`.
* `Papers.arxiv_1202_4961.natDegree_appendixBPolyCode`,
  `Papers.arxiv_1202_4961.barrettCond_appendixBPolyCode`: degree and Barrett condition for the
  Appendix B 32-bit polynomial.
* `Papers.arxiv_1202_4961.isPairwiseIndependentHash_gfMultilinearHash`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_gfMultilinearVarHash`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_gfMultilinearHMHash`,
  `Papers.arxiv_1202_4961.isPairwiseIndependentHash_gfMultilinearHMOddHash`: strong universality
  of the carry-less / Barrett-reduced hash families for every irreducible Barrett polynomial.
* `Papers.arxiv_1202_4961.carryless_randBits_lt_multilinear`: carry-less hashing uses strictly
  fewer random bits `(n + 1) * L < 2 * L + n * (2 * L - 1)` than integer **Multilinear** for all
  `1 ≤ L`.
-/

public section

namespace Papers.arxiv_1202_4961

open Cslib Cslib.Probability Finset Polynomial
open scoped BigOperators

/-! ### Characteristic-2 polynomial helpers and Barrett reduction -/

private theorem zmod2_poly_add_self (f : (ZMod 2)[X]) : f + f = 0 := by
  ext n
  simp only [coeff_add, coeff_zero]
  have h : (f.coeff n : ZMod 2) + f.coeff n = 2 * f.coeff n := (two_mul _).symm
  rw [h]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_mul]

private theorem zmod2_poly_sub_eq_add (f g : (ZMod 2)[X]) : f - g = f + g := by
  rw [sub_eq_add_neg]
  congr 1
  exact neg_eq_iff_add_eq_zero.2 (zmod2_poly_add_self g)

private theorem polyOfCode_eq_mod_add_div (a L : ℕ) :
    polyOfCode a = polyOfCode (a % 2 ^ L) + X ^ L * polyOfCode (a / 2 ^ L) := by
  simpa only [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow] using
    polyOfCode_eq_and_add_shiftRight a L

private theorem degree_mul_lt_of_lt_of_le {f g : (ZMod 2)[X]} {m n : ℕ}
    (hf : f.degree < (m : WithBot ℕ)) (hg : g.degree ≤ (n : WithBot ℕ)) :
    (f * g).degree < ((m + n : ℕ) : WithBot ℕ) := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · by_cases hg0 : g = 0
    · simp [hg0]
    · rw [degree_mul, degree_eq_natDegree hf0, degree_eq_natDegree hg0, ← Nat.cast_add]
      rw [degree_eq_natDegree hf0] at hf
      rw [degree_eq_natDegree hg0] at hg
      exact Nat.cast_lt.2 (Nat.add_lt_add_of_lt_of_le (Nat.cast_lt.1 hf) (Nat.cast_le.1 hg))

private theorem eq_zero_of_X_pow_mul_degree_lt {k : ℕ} {f : (ZMod 2)[X]}
    (h : (X ^ k * f).degree < (k : WithBot ℕ)) : f = 0 := by
  by_contra hf
  have hdeg : (X ^ k * f).degree = ((k + f.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_mul, degree_X_pow, degree_eq_natDegree hf, ← Nat.cast_add]
  rw [hdeg] at h
  have hlt := Nat.cast_lt.1 h
  omega

/-- Binary-field Barrett reduction (`main.tex:694`, Appendix B `main.tex:1239-1245`):
`((((q / 2 ^ L) ⋆ p) / 2 ^ L) ⋆ p) ⊕ q) % 2 ^ L`. -/
def barrettReduce (L p q : ℕ) : ℕ :=
  (clmul (clmul (q / 2 ^ L) p / 2 ^ L) p ^^^ q) % 2 ^ L

/-- `barrettReduce L p q` is always an `L`-bit natural number (`< 2 ^ L`). -/
theorem barrettReduce_lt (L p q : ℕ) : barrettReduce L p q < 2 ^ L :=
  Nat.mod_lt _ (by positivity)

/-- Equivalence between `barrettReduce` and the bit-shift / bitmask C implementation in
Appendix B (`main.tex:1239-1245`). -/
theorem barrettReduce_eq_shift_and (L p q : ℕ) :
    barrettReduce L p q =
      (clmul ((clmul (q >>> L) p) >>> L) p ^^^ q) &&& (2 ^ L - 1) := by
  simp only [barrettReduce, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

/-- **Section 4 (`main.tex:687-696`)**: Correctness of binary-field Barrett reduction.
If `p(X) = polyOfCode p` has degree `L ≥ 1` and `deg(p(X) - X ^ L) ≤ L / 2`, then for every
`2L`-bit integer `q < 2 ^ (2 * L)` (in particular every `(2L - 1)`-bit integer),
`polyOfCode (barrettReduce L p q) = polyOfCode q %ₘ polyOfCode p`. -/
theorem polyOfCode_barrettReduce {L p q : ℕ} (hL : 1 ≤ L)
    (hp_deg : (polyOfCode p).natDegree = L)
    (hp_low : (polyOfCode p - X ^ L).degree ≤ ((L / 2 : ℕ) : WithBot ℕ))
    (hq : q < 2 ^ (2 * L)) :
    polyOfCode (barrettReduce L p q) = polyOfCode q %ₘ polyOfCode p := by
  set P : (ZMod 2)[X] := polyOfCode p
  set Q : (ZMod 2)[X] := polyOfCode q
  set R : (ZMod 2)[X] := P - X ^ L
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hp_deg
    omega
  have hP_monic : P.Monic := monic_of_ne_zero hP_ne
  have hP_deg : P.degree = (L : ℕ) := by
    rw [degree_eq_natDegree hP_ne, hp_deg]
  have hP_eq : P = X ^ L + R := by
    change P = X ^ L + (P - X ^ L)
    ring
  have hP_sq : P ^ 2 = X ^ (2 * L) + R ^ 2 := by
    have h1 : P ^ 2 = X ^ L * X ^ L + (X ^ L * R + X ^ L * R) + R ^ 2 := by
      rw [hP_eq]; ring
    rw [h1, zmod2_poly_add_self, add_zero, ← pow_add, ← two_mul]
  have hQ_deg : Q.degree < ((2 * L : ℕ) : WithBot ℕ) := degree_polyOfCode_lt hq
  set S : (ZMod 2)[X] := Q /ₘ P
  set Rem : (ZMod 2)[X] := Q %ₘ P
  have hdiv : Rem + P * S = Q := modByMonic_add_div Q P
  have hRem_deg : Rem.degree < (L : WithBot ℕ) := by
    rw [← hP_deg]
    exact degree_modByMonic_lt Q hP_monic
  have hS_deg : S.degree < (L : WithBot ℕ) := by
    by_cases hS0 : S = 0
    · simp [hS0]
    · have hPS : P * S = Q + Rem := by
        calc P * S = (Rem + P * S) + Rem := by
              rw [add_comm Rem (P * S), add_assoc, zmod2_poly_add_self, add_zero]
          _ = Q + Rem := by rw [hdiv]
      have hPS_lt : (P * S).degree < ((2 * L : ℕ) : WithBot ℕ) := by
        rw [hPS]
        refine lt_of_le_of_lt (degree_add_le Q Rem) (max_lt hQ_deg ?_)
        exact lt_of_lt_of_le hRem_deg (Nat.cast_le.2 (by omega))
      rw [degree_mul, hP_deg, degree_eq_natDegree hS0, ← Nat.cast_add] at hPS_lt
      have hlt := Nat.cast_lt.1 hPS_lt
      rw [degree_eq_natDegree hS0]
      exact Nat.cast_lt.2 (by omega)
  have hR2_deg : (R ^ 2).degree ≤ (L : WithBot ℕ) := by
    calc (R ^ 2).degree = (R * R).degree := by rw [sq]
      _ ≤ R.degree + R.degree := degree_mul_le R R
      _ ≤ ((L / 2 : ℕ) : WithBot ℕ) + ((L / 2 : ℕ) : WithBot ℕ) := add_le_add hp_low hp_low
      _ = (((L / 2 + L / 2 : ℕ)) : WithBot ℕ) := (Nat.cast_add _ _).symm
      _ ≤ (L : WithBot ℕ) := Nat.cast_le.2 (by omega)
  set Q₀ : (ZMod 2)[X] := polyOfCode (q % 2 ^ L)
  set Q₁ : (ZMod 2)[X] := polyOfCode (q / 2 ^ L)
  have hQ_decomp : Q = Q₀ + X ^ L * Q₁ := polyOfCode_eq_mod_add_div q L
  have hQ₀_deg : Q₀.degree < (L : ℕ) := degree_polyOfCode_lt (Nat.mod_lt q (by positivity))
  set m1 : ℕ := clmul (q / 2 ^ L) p
  set T₀ : (ZMod 2)[X] := polyOfCode (m1 % 2 ^ L)
  set Q₃ : (ZMod 2)[X] := polyOfCode (m1 / 2 ^ L)
  have hm1_poly : polyOfCode m1 = Q₁ * P := polyOfCode_clmul (q / 2 ^ L) p
  have hm1_decomp : Q₁ * P = T₀ + X ^ L * Q₃ := by
    rw [← hm1_poly]
    exact polyOfCode_eq_mod_add_div m1 L
  have hT₀_deg : T₀.degree < (L : ℕ) := degree_polyOfCode_lt (Nat.mod_lt m1 (by positivity))
  have hkey : X ^ (2 * L) * (S + Q₃) = (S * R ^ 2 + (Rem + Q₀) * P) + X ^ L * T₀ := by
    have hXLQ1 : X ^ L * Q₁ = P * S + (Rem + Q₀) := by
      have h1 : Q + Q₀ = X ^ L * Q₁ := by
        rw [hQ_decomp, add_comm Q₀ (X ^ L * Q₁), add_assoc, zmod2_poly_add_self, add_zero]
      rw [← h1, ← hdiv]
      ring
    have hlhs : X ^ L * (Q₁ * P) = X ^ (2 * L) * S + (S * R ^ 2 + (Rem + Q₀) * P) := by
      calc X ^ L * (Q₁ * P) = (X ^ L * Q₁) * P := by ring
        _ = (P * S + (Rem + Q₀)) * P := by rw [hXLQ1]
        _ = S * P ^ 2 + (Rem + Q₀) * P := by ring
        _ = S * (X ^ (2 * L) + R ^ 2) + (Rem + Q₀) * P := by rw [hP_sq]
        _ = X ^ (2 * L) * S + (S * R ^ 2 + (Rem + Q₀) * P) := by ring
    have hrhs : X ^ L * (Q₁ * P) = X ^ (2 * L) * Q₃ + X ^ L * T₀ := by
      calc X ^ L * (Q₁ * P) = X ^ L * (T₀ + X ^ L * Q₃) := by rw [hm1_decomp]
        _ = (X ^ L * X ^ L) * Q₃ + X ^ L * T₀ := by ring
        _ = X ^ (2 * L) * Q₃ + X ^ L * T₀ := by rw [← pow_add, ← two_mul]
    have heq : X ^ (2 * L) * S + (S * R ^ 2 + (Rem + Q₀) * P) =
        X ^ (2 * L) * Q₃ + X ^ L * T₀ := hlhs.symm.trans hrhs
    calc X ^ (2 * L) * (S + Q₃)
        = (X ^ (2 * L) * S + X ^ (2 * L) * Q₃) := by ring
      _ = (X ^ (2 * L) * S + (S * R ^ 2 + (Rem + Q₀) * P)) +
            (X ^ (2 * L) * Q₃ + (S * R ^ 2 + (Rem + Q₀) * P)) := by
          have hadd : (S * R ^ 2 + (Rem + Q₀) * P) + (S * R ^ 2 + (Rem + Q₀) * P) = 0 :=
            zmod2_poly_add_self _
          calc X ^ (2 * L) * S + X ^ (2 * L) * Q₃
              = X ^ (2 * L) * S + X ^ (2 * L) * Q₃ + 0 := (add_zero _).symm
            _ = X ^ (2 * L) * S + X ^ (2 * L) * Q₃ +
                  ((S * R ^ 2 + (Rem + Q₀) * P) + (S * R ^ 2 + (Rem + Q₀) * P)) := by rw [hadd]
            _ = _ := by ring
      _ = (X ^ (2 * L) * Q₃ + X ^ L * T₀) +
            (X ^ (2 * L) * Q₃ + (S * R ^ 2 + (Rem + Q₀) * P)) := by rw [heq]
      _ = (X ^ (2 * L) * Q₃ + X ^ (2 * L) * Q₃) +
            ((S * R ^ 2 + (Rem + Q₀) * P) + X ^ L * T₀) := by ring
      _ = (S * R ^ 2 + (Rem + Q₀) * P) + X ^ L * T₀ := by rw [zmod2_poly_add_self, zero_add]
  have hRHS_lt : ((S * R ^ 2 + (Rem + Q₀) * P) + X ^ L * T₀).degree <
      ((2 * L : ℕ) : WithBot ℕ) := by
    have h1 : (S * R ^ 2).degree < ((2 * L : ℕ) : WithBot ℕ) := by
      have h := degree_mul_lt_of_lt_of_le hS_deg hR2_deg
      simpa only [two_mul] using h
    have h2 : ((Rem + Q₀) * P).degree < ((2 * L : ℕ) : WithBot ℕ) := by
      have hsum : (Rem + Q₀).degree < (L : ℕ) :=
        lt_of_le_of_lt (degree_add_le Rem Q₀) (max_lt hRem_deg hQ₀_deg)
      have h := degree_mul_lt_of_lt_of_le hsum (le_of_eq hP_deg)
      simpa only [two_mul] using h
    have h3 : (X ^ L * T₀).degree < ((2 * L : ℕ) : WithBot ℕ) := by
      rw [mul_comm]
      have h := degree_mul_lt_of_lt_of_le hT₀_deg (le_of_eq (degree_X_pow L))
      simpa only [two_mul] using h
    exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (degree_add_le _ _) (max_lt h1 h2)) h3)
  have hSQ3 : S + Q₃ = 0 := eq_zero_of_X_pow_mul_degree_lt (hkey.symm ▸ hRHS_lt)
  have hQ3_eq : Q₃ = S := by
    calc Q₃ = S + (S + Q₃) := by rw [← add_assoc, zmod2_poly_add_self, zero_add]
      _ = S + 0 := by rw [hSQ3]
      _ = S := add_zero S
  set u : ℕ := clmul (m1 / 2 ^ L) p ^^^ q
  have hu_poly : polyOfCode u = Rem := by
    calc polyOfCode u = polyOfCode (clmul (m1 / 2 ^ L) p) + Q := polyOfCode_xor _ _
      _ = Q₃ * P + Q := by rw [polyOfCode_clmul]
      _ = P * S + (Rem + P * S) := by rw [hQ3_eq, hdiv, mul_comm S P]
      _ = Rem + (P * S + P * S) := by ring
      _ = Rem := by rw [zmod2_poly_add_self, add_zero]
  have hu_decomp : Rem = polyOfCode (u % 2 ^ L) + X ^ L * polyOfCode (u / 2 ^ L) := by
    rw [← hu_poly]
    exact polyOfCode_eq_mod_add_div u L
  have hhi_eq : X ^ L * polyOfCode (u / 2 ^ L) = Rem + polyOfCode (u % 2 ^ L) := by
    calc X ^ L * polyOfCode (u / 2 ^ L)
        = (polyOfCode (u % 2 ^ L) + X ^ L * polyOfCode (u / 2 ^ L)) + polyOfCode (u % 2 ^ L) := by
          rw [add_comm (polyOfCode (u % 2 ^ L)), add_assoc, zmod2_poly_add_self, add_zero]
      _ = Rem + polyOfCode (u % 2 ^ L) := by rw [← hu_decomp]
  have hhi_lt : (X ^ L * polyOfCode (u / 2 ^ L)).degree < (L : WithBot ℕ) := by
    rw [hhi_eq]
    exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt hRem_deg (degree_polyOfCode_lt (Nat.mod_lt u (by positivity))))
  have hhi_zero : polyOfCode (u / 2 ^ L) = 0 := eq_zero_of_X_pow_mul_degree_lt hhi_lt
  change polyOfCode (u % 2 ^ L) = Rem
  rw [hu_decomp, hhi_zero, mul_zero, add_zero]

/-! ### Appendix B 32-bit polynomial (`main.tex:1233`) -/

/-- The 32-bit Barrett polynomial code from Appendix B (`main.tex:1233`):
`1 + 2 ^ 2 + 2 ^ 6 + 2 ^ 7 + 2 ^ 32`, encoding `X ^ 32 + X ^ 7 + X ^ 6 + X ^ 2 + 1`. -/
def appendixBPolyCode : ℕ :=
  1 + 2 ^ 2 + 2 ^ 6 + 2 ^ 7 + 2 ^ 32

private theorem polyOfCode_two_pow (k : ℕ) : polyOfCode (2 ^ k) = X ^ k := by
  have h : 2 ^ k = 1 <<< k := by simp [Nat.shiftLeft_eq]
  rw [h, polyOfCode_shiftLeft, polyOfCode_one, mul_one]

/-- Polynomial representation of `appendixBPolyCode`. -/
theorem polyOfCode_appendixBPolyCode :
    polyOfCode appendixBPolyCode = 1 + X ^ 2 + X ^ 6 + X ^ 7 + X ^ 32 := by
  have hxor : appendixBPolyCode = ((((1 ^^^ 2 ^ 2) ^^^ 2 ^ 6) ^^^ 2 ^ 7) ^^^ 2 ^ 32) := by
    decide
  rw [hxor, polyOfCode_xor, polyOfCode_xor, polyOfCode_xor, polyOfCode_xor,
    polyOfCode_one, polyOfCode_two_pow, polyOfCode_two_pow, polyOfCode_two_pow,
    polyOfCode_two_pow]

/-- `appendixBPolyCode` represents a polynomial of exact degree `32`. -/
theorem natDegree_appendixBPolyCode : (polyOfCode appendixBPolyCode).natDegree = 32 := by
  rw [natDegree_polyOfCode (by unfold appendixBPolyCode; omega)]
  have hlog : Nat.log 2 appendixBPolyCode = 32 := by
    rw [Nat.log_eq_iff (by norm_num)]
    unfold appendixBPolyCode
    omega
  exact hlog

/-- `appendixBPolyCode` satisfies the Barrett reduction condition `deg(p(X) - X ^ 32) ≤ 16`. -/
theorem barrettCond_appendixBPolyCode :
    (polyOfCode appendixBPolyCode - X ^ 32).degree ≤ ((32 / 2 : ℕ) : WithBot ℕ) := by
  have hlow : polyOfCode appendixBPolyCode - X ^ 32 = polyOfCode (1 + 2 ^ 2 + 2 ^ 6 + 2 ^ 7) := by
    have hxor : (1 + 2 ^ 2 + 2 ^ 6 + 2 ^ 7 : ℕ) = (((1 ^^^ 2 ^ 2) ^^^ 2 ^ 6) ^^^ 2 ^ 7) := by
      decide
    rw [polyOfCode_appendixBPolyCode, hxor, polyOfCode_xor, polyOfCode_xor, polyOfCode_xor,
      polyOfCode_one, polyOfCode_two_pow, polyOfCode_two_pow, polyOfCode_two_pow]
    ring
  rw [hlow]
  have hlt : (1 + 2 ^ 2 + 2 ^ 6 + 2 ^ 7 : ℕ) < 2 ^ 16 := by norm_num
  exact le_of_lt (degree_polyOfCode_lt hlt)

/-! ### XOR-fold helper and binary-field equivalence -/

/-- Exclusive-or fold of `f : Fin n → ℕ`. -/
def xorFold {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i => acc ^^^ f i) 0

private theorem polyOfCode_foldl_xor {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    polyOfCode (l.foldl (fun acc a => acc ^^^ f a) init) =
      polyOfCode init + (l.map (fun a => polyOfCode (f a))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, polyOfCode_xor, add_assoc]

/-- Under `polyOfCode`, `xorFold f` corresponds to the finite sum `∑ i, polyOfCode (f i)`. -/
theorem polyOfCode_xorFold {n : ℕ} (f : Fin n → ℕ) :
    polyOfCode (xorFold f) = ∑ i : Fin n, polyOfCode (f i) := by
  unfold xorFold
  rw [polyOfCode_foldl_xor, polyOfCode_zero, zero_add]
  change (List.map (fun i : Fin n => polyOfCode (f i)) (List.finRange n)).sum = _
  rw [← Fin.sum_univ_def]

private theorem xor_lt_two_pow {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    a ^^^ b < 2 ^ k := by
  have hdeg : (polyOfCode (a ^^^ b)).degree < (k : WithBot ℕ) := by
    rw [polyOfCode_xor]
    exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (degree_polyOfCode_lt ha) (degree_polyOfCode_lt hb))
  by_cases h0 : a ^^^ b = 0
  · rw [h0]; positivity
  · have hnd : (polyOfCode (a ^^^ b)).natDegree = Nat.log 2 (a ^^^ b) := natDegree_polyOfCode h0
    have hp0 : polyOfCode (a ^^^ b) ≠ 0 := (polyOfCode_ne_zero_and_natDegree h0).1
    rw [degree_eq_natDegree hp0, hnd] at hdeg
    exact Nat.lt_pow_of_log_lt (by norm_num) (Nat.cast_lt.1 hdeg)

private theorem foldl_xor_lt_two_pow {α : Type*} {k : ℕ} (l : List α) (f : α → ℕ) (init : ℕ)
    (hinit : init < 2 ^ k) (hf : ∀ a ∈ l, f a < 2 ^ k) :
    l.foldl (fun acc a => acc ^^^ f a) init < 2 ^ k := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    simp only [List.foldl_cons]
    exact ih _ (xor_lt_two_pow hinit (hf a (List.mem_cons_self ..)))
      (fun x hx => hf x (List.mem_cons_of_mem a hx))

/-- If every term `f i` is `< 2 ^ k`, then `xorFold f < 2 ^ k`. -/
theorem xorFold_lt_two_pow {n k : ℕ} {f : Fin n → ℕ} (hf : ∀ i, f i < 2 ^ k) :
    xorFold f < 2 ^ k :=
  foldl_xor_lt_two_pow (List.finRange n) f 0 (by positivity) (fun i _ => hf i)

/-- Bijection between `Fin (2 ^ L)` and `AdjoinRoot (polyOfCode p)` for any irreducible binary
polynomial `polyOfCode p` of degree `L`, sending `m ↦ AdjoinRoot.mk (polyOfCode p) (polyOfCode m)`.
-/
noncomputable def finEquivAdjoinRoot {L p : ℕ} (hp_irred : Irreducible (polyOfCode p))
    (hp_deg : (polyOfCode p).natDegree = L) :
    Fin (2 ^ L) ≃ AdjoinRoot (polyOfCode p) := by
  have hP_ne : polyOfCode p ≠ 0 := hp_irred.ne_zero
  have hP_monic : (polyOfCode p).Monic := monic_of_ne_zero hP_ne
  have hP_deg : (polyOfCode p).degree = (L : ℕ) := by
    rw [degree_eq_natDegree hP_ne, hp_deg]
  refine Equiv.ofBijective (fun m : Fin (2 ^ L) => AdjoinRoot.mk (polyOfCode p) (polyOfCode m.val))
    ⟨?_, ?_⟩
  · intro m₁ m₂ h
    dsimp only at h
    have hzero : AdjoinRoot.mk (polyOfCode p) (polyOfCode m₁.val - polyOfCode m₂.val) = 0 := by
      rw [map_sub, h, sub_self]
    have hdvd : polyOfCode p ∣ (polyOfCode m₁.val - polyOfCode m₂.val) :=
      AdjoinRoot.mk_eq_zero.1 hzero
    have hlt : (polyOfCode m₁.val - polyOfCode m₂.val).degree < (polyOfCode p).degree := by
      rw [hP_deg]
      exact lt_of_le_of_lt (degree_sub_le _ _)
        (max_lt (degree_polyOfCode_lt m₁.isLt) (degree_polyOfCode_lt m₂.isLt))
    have hdiff : polyOfCode m₁.val - polyOfCode m₂.val = 0 :=
      eq_zero_of_dvd_of_degree_lt hdvd hlt
    exact Fin.ext (polyOfCode_injective (sub_eq_zero.1 hdiff))
  · intro x
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
    set r := g %ₘ polyOfCode p
    obtain ⟨c, hc⟩ := polyOfCode_surjective r
    have hdeg_c : (polyOfCode c).degree < (L : WithBot ℕ) := by
      rw [hc, ← hP_deg]
      exact degree_modByMonic_lt g hP_monic
    have hc_lt : c < 2 ^ L := by
      by_cases hc0 : c = 0
      · rw [hc0]; positivity
      · have hp0 : polyOfCode c ≠ 0 := (polyOfCode_ne_zero_and_natDegree hc0).1
        rw [degree_eq_natDegree hp0, natDegree_polyOfCode hc0] at hdeg_c
        exact Nat.lt_pow_of_log_lt (by norm_num) (Nat.cast_lt.1 hdeg_c)
    refine ⟨⟨c, hc_lt⟩, ?_⟩
    dsimp only
    rw [hc]
    have hmod : g = r + polyOfCode p * (g /ₘ polyOfCode p) :=
      (modByMonic_add_div g (polyOfCode p)).symm
    conv_rhs => rw [hmod]
    simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

/-- Forward evaluation of `finEquivAdjoinRoot`. -/
theorem finEquivAdjoinRoot_apply {L p : ℕ} (hp_irred : Irreducible (polyOfCode p))
    (hp_deg : (polyOfCode p).natDegree = L) (m : Fin (2 ^ L)) :
    finEquivAdjoinRoot hp_irred hp_deg m = AdjoinRoot.mk (polyOfCode p) (polyOfCode m.val) := by
  rfl

/-- Inverse evaluation of `finEquivAdjoinRoot` on any Barrett-reducible code `q < 2 ^ (2 * L)`. -/
theorem finEquivAdjoinRoot_symm_mk_eq_barrett {L p q : ℕ} (hL : 1 ≤ L)
    (hp_irred : Irreducible (polyOfCode p)) (hp_deg : (polyOfCode p).natDegree = L)
    (hp_low : (polyOfCode p - X ^ L).degree ≤ ((L / 2 : ℕ) : WithBot ℕ))
    (hq : q < 2 ^ (2 * L)) :
    (finEquivAdjoinRoot hp_irred hp_deg).symm (AdjoinRoot.mk (polyOfCode p) (polyOfCode q)) =
      ⟨barrettReduce L p q, barrettReduce_lt L p q⟩ := by
  apply (finEquivAdjoinRoot hp_irred hp_deg).injective
  rw [Equiv.apply_symm_apply, finEquivAdjoinRoot_apply,
    polyOfCode_barrettReduce hL hp_deg hp_low hq]
  have hmod : polyOfCode q =
      polyOfCode q %ₘ polyOfCode p + polyOfCode p * (polyOfCode q /ₘ polyOfCode p) :=
    (modByMonic_add_div (polyOfCode q) (polyOfCode p)).symm
  conv_lhs => rw [hmod]
  simp only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]

/-! ### Section 4: GF Multilinear (Equation 4) and GF Multilinear-HM -/

/-- Unreduced carry-less accumulation for **GF Multilinear** (Equation 4, `main.tex:680`):
`m 0 ⊕ (⨁_{i=0}^{n-1} m (i+1) ⋆ s i)`. -/
def gfMultilinearRaw (L n : ℕ) (m : Fin (n + 1) → Fin (2 ^ L)) (s : Fin n → Fin (2 ^ L)) : ℕ :=
  (m 0).val ^^^ xorFold fun i : Fin n => clmul (m i.succ).val (s i).val

/-- For `1 ≤ L`, the unreduced **GF Multilinear** value is a `(2L - 1)`-bit integer
(`< 2 ^ (2 * L - 1)`), matching `main.tex:679-680`. -/
theorem gfMultilinearRaw_lt_two_pow_sub_one {L n : ℕ} (hL : 1 ≤ L)
    (m : Fin (n + 1) → Fin (2 ^ L)) (s : Fin n → Fin (2 ^ L)) :
    gfMultilinearRaw L n m s < 2 ^ (2 * L - 1) := by
  have hm0 : (m 0).val < 2 ^ (2 * L - 1) :=
    lt_of_lt_of_le (m 0).isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine xor_lt_two_pow hm0 (xorFold_lt_two_pow fun i => ?_)
  have hdeg : (polyOfCode (clmul (m i.succ).val (s i).val)).degree <
      ((2 * L - 1 : ℕ) : WithBot ℕ) := by
    rw [polyOfCode_clmul]
    have ha : (polyOfCode (m i.succ).val).degree < (L : WithBot ℕ) :=
      degree_polyOfCode_lt (m i.succ).isLt
    have hb : (polyOfCode (s i).val).degree ≤ ((L - 1 : ℕ) : WithBot ℕ) := by
      have hblt := degree_polyOfCode_lt (s i).isLt
      by_cases h0 : polyOfCode (s i).val = 0
      · simp [h0]
      · rw [degree_eq_natDegree h0] at hblt ⊢
        exact Nat.cast_le.2 (Nat.le_sub_one_of_lt (Nat.cast_lt.1 hblt))
    have hmul := degree_mul_lt_of_lt_of_le ha hb
    have hlen : L + (L - 1) = 2 * L - 1 := by omega
    simpa only [hlen] using hmul
  by_cases h0 : clmul (m i.succ).val (s i).val = 0
  · rw [h0]; positivity
  · have hp0 : polyOfCode (clmul (m i.succ).val (s i).val) ≠ 0 :=
      (polyOfCode_ne_zero_and_natDegree h0).1
    rw [degree_eq_natDegree hp0, natDegree_polyOfCode h0] at hdeg
    exact Nat.lt_pow_of_log_lt (by norm_num) (Nat.cast_lt.1 hdeg)

/-- **GF Multilinear** (`main.tex:680-696`): carry-less accumulation followed by Barrett reduction
modulo `p`. -/
def gfMultilinearHash (L p n : ℕ) (m : Fin (n + 1) → Fin (2 ^ L)) (s : Fin n → Fin (2 ^ L)) :
    Fin (2 ^ L) :=
  ⟨barrettReduce L p (gfMultilinearRaw L n m s), barrettReduce_lt L p _⟩

/-- **Section 4 (`main.tex:670-696`)**: For every irreducible binary polynomial `polyOfCode p` of
degree `L` satisfying the Barrett condition `deg(p(X) - X ^ L) ≤ L / 2`, the carry-less
Barrett-reduced **GF Multilinear** hash family is strongly universal over fixed-length `L`-bit
strings. -/
theorem isPairwiseIndependentHash_gfMultilinearHash {L p : ℕ}
    (hp_irred : Irreducible (polyOfCode p)) (hp_deg : (polyOfCode p).natDegree = L)
    (hp_low : (polyOfCode p - X ^ L).degree ≤ ((L / 2 : ℕ) : WithBot ℕ)) (n : ℕ) :
    IsPairwiseIndependentHash (gfMultilinearHash L p n) := by
  have hL : 1 ≤ L := by
    have hpos : 0 < (polyOfCode p).natDegree := hp_irred.natDegree_pos
    omega
  have _ : Fact (Irreducible (polyOfCode p)) := ⟨hp_irred⟩
  let e : Fin (2 ^ L) ≃ AdjoinRoot (polyOfCode p) := finEquivAdjoinRoot hp_irred hp_deg
  let _ : Fintype (AdjoinRoot (polyOfCode p)) := Fintype.ofEquiv (Fin (2 ^ L)) e
  let _ : DecidableEq (AdjoinRoot (polyOfCode p)) := Classical.decEq _
  have hbase : IsPairwiseIndependentHash (fieldMultilinear (F := AdjoinRoot (polyOfCode p)) n) :=
    isPairwiseIndependentHash_fieldMultilinear n
  let eSeed : (Fin (n + 1) → Fin (2 ^ L)) ≃ (Fin (n + 1) → AdjoinRoot (polyOfCode p)) :=
    Equiv.piCongrRight fun _ => e
  let eIn : (Fin n → Fin (2 ^ L)) ≃ (Fin n → AdjoinRoot (polyOfCode p)) :=
    Equiv.piCongrRight fun _ => e
  have hstep1 : IsPairwiseIndependentHash
      (fun (m : Fin (n + 1) → Fin (2 ^ L)) (s : Fin n → Fin (2 ^ L)) =>
        e.symm (fieldMultilinear (F := AdjoinRoot (polyOfCode p)) n (eSeed m) (eIn s))) := by
    have h1 := (hbase.comp_seedEquiv eSeed).comp eIn.injective
    refine isPairwiseIndependentHash_comp_balanced h1 e.symm fun y => ?_
    have heq : (univ.filter fun z : AdjoinRoot (polyOfCode p) => e.symm z = y) = {e y} := by
      ext z
      simp [e.symm_apply_eq]
    have hcard : #{z : AdjoinRoot (polyOfCode p) | e.symm z = y} = 1 := by
      rw [heq, card_singleton]
    rw [hcard, one_mul, Fintype.card_congr e]
  have hfun : gfMultilinearHash L p n =
      fun m s =>
        e.symm (fieldMultilinear (F := AdjoinRoot (polyOfCode p)) n (eSeed m) (eIn s)) := by
    funext m s
    have hraw_lt : gfMultilinearRaw L n m s < 2 ^ (2 * L) :=
      lt_of_lt_of_le (gfMultilinearRaw_lt_two_pow_sub_one hL m s)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpoly : AdjoinRoot.mk (polyOfCode p) (polyOfCode (gfMultilinearRaw L n m s)) =
        fieldMultilinear (F := AdjoinRoot (polyOfCode p)) n (eSeed m) (eIn s) := by
      rw [fieldMultilinear_eq]
      simp only [gfMultilinearRaw, polyOfCode_xor, polyOfCode_xorFold, map_add, map_sum,
        polyOfCode_clmul, map_mul, eSeed, eIn, Equiv.piCongrRight_apply, Pi.map_apply, e,
        finEquivAdjoinRoot_apply]
    rw [← hpoly, finEquivAdjoinRoot_symm_mk_eq_barrett hL hp_irred hp_deg hp_low hraw_lt]
    rfl
  rw [hfun]
  exact hstep1

/-- Unreduced variable-length carry-less **GF Multilinear** sum over `NonZeroEndingWord L N`. -/
def gfMultilinearVarRaw (L N : ℕ) (m : Fin (N + 1) → Fin (2 ^ L))
    (s : NonZeroEndingWord L N) : ℕ :=
  (m 0).val ^^^ xorFold fun i : Fin s.data.length =>
    clmul (m ⟨i.val + 1, by have := s.length_le; omega⟩).val s.data[i.val].val

/-- Zero-padding a `NonZeroEndingWord L N` does not change its unreduced **GF Multilinear** value
(because `clmul x 0 = 0` and `a ^^^ 0 = a`). -/
theorem gfMultilinearVarRaw_eq_zeroPad (L N : ℕ) (m : Fin (N + 1) → Fin (2 ^ L))
    (s : NonZeroEndingWord L N) :
    gfMultilinearVarRaw L N m s = gfMultilinearRaw L N m s.zeroPad := by
  apply polyOfCode_injective
  simp only [gfMultilinearVarRaw, gfMultilinearRaw, polyOfCode_xor, polyOfCode_xorFold]
  congr 1
  have hsum :
      (∑ i : Fin N, polyOfCode (clmul (m i.succ).val (s.zeroPad i).val)) =
      ∑ i ∈ univ.filter (fun i : Fin N => i.val < s.data.length),
        polyOfCode (clmul (m i.succ).val (s.zeroPad i).val) := by
    symm
    refine Finset.sum_subset (filter_subset _ _) fun i _ hi => ?_
    have hge : s.data.length ≤ i.val := by
      simp only [mem_filter, mem_univ, true_and, not_lt] at hi
      exact hi
    rw [NonZeroEndingWord.zeroPad_of_ge s hge, Fin.val_mk, clmul_zero_right, polyOfCode_zero]
  rw [hsum]
  refine Finset.sum_nbij (fun i : Fin s.data.length => ⟨i.val, i.isLt.trans_le s.length_le⟩)
    (fun i _ => by simp [i.isLt])
    (fun i₁ _ i₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj => ?_) (fun i _ => ?_)
  · have hlt : j.val < s.data.length := (mem_filter.1 hj).2
    exact ⟨⟨j.val, hlt⟩, mem_univ _, Fin.ext rfl⟩
  · have hlt : (⟨i.val, i.isLt.trans_le s.length_le⟩ : Fin N).val < s.data.length := i.isLt
    rw [NonZeroEndingWord.zeroPad_of_lt s hlt]
    rfl

/-- Variable-length **GF Multilinear** hash family over `NonZeroEndingWord L N`. -/
def gfMultilinearVarHash (L p N : ℕ) (m : Fin (N + 1) → Fin (2 ^ L))
    (s : NonZeroEndingWord L N) : Fin (2 ^ L) :=
  ⟨barrettReduce L p (gfMultilinearVarRaw L N m s), barrettReduce_lt L p _⟩

/-- **Section 4**: Variable-length **GF Multilinear** is strongly universal over `L`-bit strings
not ending with zero. -/
theorem isPairwiseIndependentHash_gfMultilinearVarHash {L p : ℕ}
    (hp_irred : Irreducible (polyOfCode p)) (hp_deg : (polyOfCode p).natDegree = L)
    (hp_low : (polyOfCode p - X ^ L).degree ≤ ((L / 2 : ℕ) : WithBot ℕ)) (N : ℕ) :
    IsPairwiseIndependentHash (gfMultilinearVarHash L p N) := by
  have heq : gfMultilinearVarHash L p N =
      fun m s => gfMultilinearHash L p N m s.zeroPad := by
    funext m s
    simp only [gfMultilinearVarHash, gfMultilinearHash, gfMultilinearVarRaw_eq_zeroPad]
  rw [heq]
  exact (isPairwiseIndependentHash_gfMultilinearHash hp_irred hp_deg hp_low N).comp
    NonZeroEndingWord.zeroPad_injective

/-- Unreduced carry-less accumulation for **GF Multilinear-HM** (`main.tex:705`, Appendix B
`main.tex:1265-1278`):
`m 0 ⊕ (⨁_{i=0}^{k-1} (m (2i+1) ⊕ s (2i)) ⋆ (m (2i+2) ⊕ s (2i+1)))`. -/
def gfMultilinearHMRaw (L k : ℕ) (m : Fin (2 * k + 1) → Fin (2 ^ L))
    (s : Fin (2 * k) → Fin (2 ^ L)) : ℕ :=
  (m 0).val ^^^ xorFold fun i : Fin k =>
    clmul ((m ⟨2 * i.val + 1, by omega⟩).val ^^^ (s ⟨2 * i.val, by omega⟩).val)
          ((m ⟨2 * i.val + 2, by omega⟩).val ^^^ (s ⟨2 * i.val + 1, by omega⟩).val)

/-- For `1 ≤ L`, the unreduced **GF Multilinear-HM** value is a `(2L - 1)`-bit integer
(`< 2 ^ (2 * L - 1)`). -/
theorem gfMultilinearHMRaw_lt_two_pow_sub_one {L k : ℕ} (hL : 1 ≤ L)
    (m : Fin (2 * k + 1) → Fin (2 ^ L)) (s : Fin (2 * k) → Fin (2 ^ L)) :
    gfMultilinearHMRaw L k m s < 2 ^ (2 * L - 1) := by
  have hm0 : (m 0).val < 2 ^ (2 * L - 1) :=
    lt_of_lt_of_le (m 0).isLt (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine xor_lt_two_pow hm0 (xorFold_lt_two_pow fun i => ?_)
  set a := (m ⟨2 * i.val + 1, by omega⟩).val ^^^ (s ⟨2 * i.val, by omega⟩).val
  set b := (m ⟨2 * i.val + 2, by omega⟩).val ^^^ (s ⟨2 * i.val + 1, by omega⟩).val
  have ha_lt : a < 2 ^ L := xor_lt_two_pow (m _).isLt (s _).isLt
  have hb_lt : b < 2 ^ L := xor_lt_two_pow (m _).isLt (s _).isLt
  have hdeg : (polyOfCode (clmul a b)).degree < ((2 * L - 1 : ℕ) : WithBot ℕ) := by
    rw [polyOfCode_clmul]
    have ha : (polyOfCode a).degree < (L : WithBot ℕ) := degree_polyOfCode_lt ha_lt
    have hb : (polyOfCode b).degree ≤ ((L - 1 : ℕ) : WithBot ℕ) := by
      have hblt := degree_polyOfCode_lt hb_lt
      by_cases h0 : polyOfCode b = 0
      · simp [h0]
      · rw [degree_eq_natDegree h0] at hblt ⊢
        exact Nat.cast_le.2 (Nat.le_sub_one_of_lt (Nat.cast_lt.1 hblt))
    have hmul := degree_mul_lt_of_lt_of_le ha hb
    have hlen : L + (L - 1) = 2 * L - 1 := by omega
    simpa only [hlen] using hmul
  by_cases h0 : clmul a b = 0
  · rw [h0]; positivity
  · have hp0 : polyOfCode (clmul a b) ≠ 0 := (polyOfCode_ne_zero_and_natDegree h0).1
    rw [degree_eq_natDegree hp0, natDegree_polyOfCode h0] at hdeg
    exact Nat.lt_pow_of_log_lt (by norm_num) (Nat.cast_lt.1 hdeg)

/-- **GF Multilinear-HM** (`main.tex:705`, Appendix B): half-multiplication carry-less accumulation
followed by Barrett reduction modulo `p`. -/
def gfMultilinearHMHash (L p k : ℕ) (m : Fin (2 * k + 1) → Fin (2 ^ L))
    (s : Fin (2 * k) → Fin (2 ^ L)) : Fin (2 ^ L) :=
  ⟨barrettReduce L p (gfMultilinearHMRaw L k m s), barrettReduce_lt L p _⟩

/-- **Section 4 (`main.tex:704-708`)**: For every irreducible binary polynomial `polyOfCode p` of
degree `L` satisfying the Barrett condition `deg(p(X) - X ^ L) ≤ L / 2`, **GF Multilinear-HM** is
strongly universal over even-length `L`-bit strings. -/
theorem isPairwiseIndependentHash_gfMultilinearHMHash {L p : ℕ}
    (hp_irred : Irreducible (polyOfCode p)) (hp_deg : (polyOfCode p).natDegree = L)
    (hp_low : (polyOfCode p - X ^ L).degree ≤ ((L / 2 : ℕ) : WithBot ℕ)) (k : ℕ) :
    IsPairwiseIndependentHash (gfMultilinearHMHash L p k) := by
  have hL : 1 ≤ L := by
    have hpos : 0 < (polyOfCode p).natDegree := hp_irred.natDegree_pos
    omega
  have _ : Fact (Irreducible (polyOfCode p)) := ⟨hp_irred⟩
  let e : Fin (2 ^ L) ≃ AdjoinRoot (polyOfCode p) := finEquivAdjoinRoot hp_irred hp_deg
  let _ : Fintype (AdjoinRoot (polyOfCode p)) := Fintype.ofEquiv (Fin (2 ^ L)) e
  let _ : DecidableEq (AdjoinRoot (polyOfCode p)) := Classical.decEq _
  have hbase : IsPairwiseIndependentHash (fieldMultilinearHM (F := AdjoinRoot (polyOfCode p)) k) :=
    isPairwiseIndependentHash_fieldMultilinearHM k
  let eSeed : (Fin (2 * k + 1) → Fin (2 ^ L)) ≃ (Fin (2 * k + 1) → AdjoinRoot (polyOfCode p)) :=
    Equiv.piCongrRight fun _ => e
  let eIn : (Fin (2 * k) → Fin (2 ^ L)) ≃ (Fin (2 * k) → AdjoinRoot (polyOfCode p)) :=
    Equiv.piCongrRight fun _ => e
  have hstep1 : IsPairwiseIndependentHash
      (fun (m : Fin (2 * k + 1) → Fin (2 ^ L)) (s : Fin (2 * k) → Fin (2 ^ L)) =>
        e.symm (fieldMultilinearHM (F := AdjoinRoot (polyOfCode p)) k (eSeed m) (eIn s))) := by
    have h1 := (hbase.comp_seedEquiv eSeed).comp eIn.injective
    refine isPairwiseIndependentHash_comp_balanced h1 e.symm fun y => ?_
    have heq : (univ.filter fun z : AdjoinRoot (polyOfCode p) => e.symm z = y) = {e y} := by
      ext z
      simp [e.symm_apply_eq]
    have hcard : #{z : AdjoinRoot (polyOfCode p) | e.symm z = y} = 1 := by
      rw [heq, card_singleton]
    rw [hcard, one_mul, Fintype.card_congr e]
  have hfun : gfMultilinearHMHash L p k =
      fun m s =>
        e.symm (fieldMultilinearHM (F := AdjoinRoot (polyOfCode p)) k (eSeed m) (eIn s)) := by
    funext m s
    have hraw_lt : gfMultilinearHMRaw L k m s < 2 ^ (2 * L) :=
      lt_of_lt_of_le (gfMultilinearHMRaw_lt_two_pow_sub_one hL m s)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpoly : AdjoinRoot.mk (polyOfCode p) (polyOfCode (gfMultilinearHMRaw L k m s)) =
        fieldMultilinearHM (F := AdjoinRoot (polyOfCode p)) k (eSeed m) (eIn s) := by
      rw [fieldMultilinearHM_eq]
      simp only [gfMultilinearHMRaw, polyOfCode_xor, polyOfCode_xorFold, map_add, map_sum,
        polyOfCode_clmul, map_mul, eSeed, eIn, Equiv.piCongrRight_apply, Pi.map_apply, e,
        finEquivAdjoinRoot_apply]
    rw [← hpoly, finEquivAdjoinRoot_symm_mk_eq_barrett hL hp_irred hp_deg hp_low hraw_lt]
    rfl
  rw [hfun]
  exact hstep1

/-- **GF Multilinear-HM** on odd-length `L`-bit strings padded with one trailing zero. -/
def gfMultilinearHMOddHash (L p k : ℕ) (m : Fin (2 * (k + 1) + 1) → Fin (2 ^ L))
    (s : Fin (2 * k + 1) → Fin (2 ^ L)) : Fin (2 ^ L) :=
  gfMultilinearHMHash L p (k + 1) m (padOddWord L k s)

/-- **GF Multilinear-HM** on odd-length `L`-bit strings is strongly universal. -/
theorem isPairwiseIndependentHash_gfMultilinearHMOddHash {L p : ℕ}
    (hp_irred : Irreducible (polyOfCode p)) (hp_deg : (polyOfCode p).natDegree = L)
    (hp_low : (polyOfCode p - X ^ L).degree ≤ ((L / 2 : ℕ) : WithBot ℕ)) (k : ℕ) :
    IsPairwiseIndependentHash (gfMultilinearHMOddHash L p k) :=
  (isPairwiseIndependentHash_gfMultilinearHMHash hp_irred hp_deg hp_low (k + 1)).comp
    (padOddWord_injective L k)

/-! ### Random-bit comparison (`main.tex:713`) and concrete Barrett witness -/

/-- **Section 4 (`main.tex:713`)**: Carry-less **GF Multilinear** uses `(n + 1) * L` random bits,
strictly fewer than integer **Multilinear**'s `2 * L + n * (2 * L - 1)` random bits for all
`1 ≤ L` and `n : ℕ`. -/
theorem carryless_randBits_lt_multilinear {L : ℕ} (hL : 1 ≤ L) (n : ℕ) :
    (n + 1) * L < 2 * L + n * (2 * L - 1) := by
  have h1 : n * L ≤ n * (2 * L - 1) := Nat.mul_le_mul_left n (by omega)
  have h2 : (n + 1) * L = L + n * L := by ring
  omega

/-- Concrete non-vacuity witness for Section 4: `p = 11` encodes `X ^ 3 + X + 1 ∈ (ZMod 2)[X]`,
which is irreducible of degree `3` and satisfies the Barrett condition `deg(p(X) - X ^ 3) ≤ 1`,
making `gfMultilinearHash 3 11 n` and `gfMultilinearHMHash 3 11 k` unconditionally strongly
universal. -/
theorem irreducible_barrett_witness_L3 :
    Irreducible (polyOfCode 11) ∧ (polyOfCode 11).natDegree = 3 ∧
      (polyOfCode 11 - X ^ 3).degree ≤ ((3 / 2 : ℕ) : WithBot ℕ) := by
  have hp : polyOfCode 11 = 1 + X + X ^ 3 := by
    have hxor : (11 : ℕ) = ((1 ^^^ 2) ^^^ 2 ^ 3) := by decide
    rw [hxor, polyOfCode_xor, polyOfCode_xor, polyOfCode_one, polyOfCode_two, polyOfCode_two_pow]
  have hdeg : (polyOfCode 11).natDegree = 3 := by
    rw [natDegree_polyOfCode (by norm_num)]
    have hlog : Nat.log 2 11 = 3 := by
      rw [Nat.log_eq_iff (by norm_num)]
      omega
    exact hlog
  have hlow : (polyOfCode 11 - X ^ 3).degree ≤ ((3 / 2 : ℕ) : WithBot ℕ) := by
    have hsub : polyOfCode 11 - X ^ 3 = polyOfCode 3 := by
      rw [hp, polyOfCode_three]
      ring
    rw [hsub]
    have hnd : (polyOfCode 3).natDegree = 1 := by
      rw [natDegree_polyOfCode (by norm_num)]
      decide
    rw [degree_eq_natDegree (polyOfCode_ne_zero_and_natDegree (by norm_num)).1, hnd]
  refine ⟨?_, hdeg, hlow⟩
  have hne : polyOfCode 11 ≠ 0 := (polyOfCode_ne_zero_and_natDegree (by norm_num)).1
  have hnotunit : ¬ IsUnit (polyOfCode 11) := by
    intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hz2_add : ∀ x : ZMod 2, x + x = 0 := by decide
  have hnoroot : ∀ x : ZMod 2, (polyOfCode 11).eval x ≠ 0 := by
    intro x
    rw [hp]
    rcases hz2 x with rfl | rfl <;> rw [eval_add, eval_add, eval_one, eval_pow, eval_X] <;> decide
  refine ⟨hnotunit, fun a b hab => ?_⟩
  have ha0 : a ≠ 0 := fun h => hne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h => hne (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 3 := by
    rw [← natDegree_mul ha0 hb0, ← hab, hdeg]
  have hunit_of_deg0 : ∀ f : (ZMod 2)[X], f ≠ 0 → f.natDegree = 0 → IsUnit f := by
    intro f hf0 hfd
    have hfeq := eq_C_of_natDegree_eq_zero hfd
    have hc0 : f.coeff 0 ≠ 0 := fun h => hf0 (by rw [hfeq, h, map_zero])
    have hc1 : f.coeff 0 = 1 := (hz2 (f.coeff 0)).resolve_left hc0
    rw [hfeq, hc1, map_one]
    exact isUnit_one
  have hno_deg1 : ∀ f : (ZMod 2)[X], f ∣ polyOfCode 11 → f.natDegree ≠ 1 := by
    intro f hfdvd hf1
    have hlin : f = C (f.coeff 0) + X := by
      have hfne : f ≠ 0 := fun h => by rw [h, natDegree_zero] at hf1; omega
      have hfm : f.Monic := monic_of_ne_zero hfne
      ext n
      rcases n with _ | _ | n
      · simp
      · change f.coeff 1 = (C (f.coeff 0) + X).coeff 1
        rw [← hf1, hfm.coeff_natDegree, coeff_add, coeff_C_of_ne_zero (by omega), zero_add,
          hf1, coeff_X_one]
      · have hgt : f.natDegree < n + 2 := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt, coeff_add, coeff_C_of_ne_zero (by omega), zero_add,
          coeff_X, ite_eq_right (by omega)]
    obtain ⟨g, hg⟩ := hfdvd
    have hroot : (polyOfCode 11).eval (f.coeff 0) = 0 := by
      rw [hg, eval_mul]
      nth_rw 2 [hlin]
      rw [eval_add, eval_C, eval_X, hz2_add, zero_mul]
    exact hnoroot (f.coeff 0) hroot
  by_cases ha : a.natDegree = 0
  · exact Or.inl (hunit_of_deg0 a ha0 ha)
  · by_cases hb : b.natDegree = 0
    · exact Or.inr (hunit_of_deg0 b hb0 hb)
    · have h1 : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
      rcases h1 with ha1 | hb1
      · exact False.elim (hno_deg1 a ⟨b, hab⟩ ha1)
      · exact False.elim (hno_deg1 b ⟨a, by rw [hab, mul_comm]⟩ hb1)

end Papers.arxiv_1202_4961

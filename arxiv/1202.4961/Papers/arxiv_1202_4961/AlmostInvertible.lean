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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost-invertibility of linear equations modulo `2 ^ K`

This module formalizes Section 3 of Daniel Lemire and Owen Kaser,
"Strongly universal string hashing is fast" (`arXiv:1202.4961`): the trailing-zero function,
Proposition 1, and Example 1.

## Main definitions

* `Papers.arxiv_1202_4961.trailingZeros`: number of trailing binary zeros of a natural number.

## Main results

* `Papers.arxiv_1202_4961.trailingZeros_two_pow`: `trailingZeros (2 ^ j) = j`.
* `Papers.arxiv_1202_4961.almostInvertible_reduction`: reduction of
  `((a * x + c) % 2 ^ K) / 2 ^ (L - 1)` by factoring out `2 ^ trailingZeros a`.
* `card_filter_almostInvertible`: **Proposition 1**: for `1 ≤ L`, `L - 1 ≤ K`, `1 ≤ a < 2 ^ L`,
  `b < 2 ^ (K + 1 - L)`, and any `c : ℕ`, there are exactly `2 ^ (L - 1)` integers `x ∈ [0, 2 ^ K)`
  satisfying `((a * x + c) % 2 ^ K) / 2 ^ (L - 1) = b`.
* `Papers.arxiv_1202_4961.example_almostInvertible_sols`,
  `Papers.arxiv_1202_4961.example_almostInvertible_card`: **Example 1**: the equation
  `((6 * x + 10) % 64) / 4 = 5` has exactly the `4` solutions `{2, 23, 34, 55}` in `[0, 64)`.
-/

public section

namespace Papers.arxiv_1202_4961

open Finset

/-- The number of trailing binary zeros of a natural number `a`, i.e., its `2`-adic valuation
(`a.factorization 2`, equal to `0` when `a = 0`). -/
def trailingZeros (a : ℕ) : ℕ :=
  a.factorization 2

/-- For every `j : ℕ`, `2 ^ j` has exactly `j` trailing binary zeros. -/
@[simp]
theorem trailingZeros_two_pow (j : ℕ) : trailingZeros (2 ^ j) = j := by
  simp [trailingZeros, Nat.Prime.factorization_pow Nat.prime_two]

/-- For nonzero `a : ℕ`, `2 ^ k ∣ a` if and only if `k ≤ trailingZeros a`. -/
theorem two_pow_dvd_iff_le_trailingZeros {a k : ℕ} (ha : a ≠ 0) :
    2 ^ k ∣ a ↔ k ≤ trailingZeros a :=
  Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha

/-- Every nonzero `a : ℕ` decomposes as `2 ^ trailingZeros a * (a / 2 ^ trailingZeros a)` with
odd quotient `a / 2 ^ trailingZeros a`. -/
theorem trailingZeros_mul_div_and_odd {a : ℕ} (ha : a ≠ 0) :
    2 ^ trailingZeros a * (a / 2 ^ trailingZeros a) = a ∧ Odd (a / 2 ^ trailingZeros a) := by
  have hdvd : 2 ^ trailingZeros a ∣ a := Nat.ordProj_dvd a 2
  have hmul : 2 ^ trailingZeros a * (a / 2 ^ trailingZeros a) = a := Nat.mul_div_cancel' hdvd
  refine ⟨hmul, ?_⟩
  rw [Nat.odd_iff]
  by_contra hne
  have hmod : a / 2 ^ trailingZeros a % 2 = 0 := by omega
  have h2dvd : 2 ∣ a / 2 ^ trailingZeros a := Nat.dvd_of_mod_eq_zero hmod
  have hsucc : 2 ^ (trailingZeros a + 1) ∣ a := by
    rw [pow_succ]
    conv_rhs => rw [← hmul]
    exact mul_dvd_mul_left _ h2dvd
  have hle : trailingZeros a + 1 ≤ trailingZeros a :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha).1 hsucc
  omega

/-- If `1 ≤ a < 2 ^ L`, then `trailingZeros a ≤ L - 1`. -/
theorem trailingZeros_le_sub_one {L a : ℕ} (ha0 : 1 ≤ a) (haL : a < 2 ^ L) :
    trailingZeros a ≤ L - 1 := by
  have hpow : 2 ^ trailingZeros a ≤ a :=
    Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a 2)
  have hlt : trailingZeros a < L :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (hpow.trans_lt haL)
  omega

/-- Algebraic reduction in the proof of Proposition 1, valid
whenever `a ≠ 0` and `trailingZeros a ≤ L - 1 ≤ K`. -/
theorem almostInvertible_reduction_of_trailingZeros_le {K L a c x : ℕ} (hKL : L - 1 ≤ K)
    (ha0 : 1 ≤ a) (hτL : trailingZeros a ≤ L - 1) :
    let τ := trailingZeros a
    let a' := a / 2 ^ τ
    ((a * x + c) % 2 ^ K) / 2 ^ (L - 1) =
      ((a' * (x % 2 ^ (K - τ)) + c / 2 ^ τ) % 2 ^ (K - τ)) / 2 ^ (L - 1 - τ) := by
  intro τ a'
  have hτK : τ ≤ K := hτL.trans hKL
  have h2τ_pos : 0 < 2 ^ τ := by positivity
  have h2Kτ_pos : 0 < 2 ^ (K - τ) := by positivity
  have h2K : 2 ^ K = 2 ^ τ * 2 ^ (K - τ) := by rw [← pow_add, Nat.add_sub_cancel' hτK]
  have h2L : 2 ^ (L - 1) = 2 ^ τ * 2 ^ (L - 1 - τ) := by rw [← pow_add, Nat.add_sub_cancel' hτL]
  have ha_eq : a = 2 ^ τ * a' := (trailingZeros_mul_div_and_odd (by omega)).1.symm
  set q := a' * x + c / 2 ^ τ
  set r := c % 2 ^ τ
  have hr : r < 2 ^ τ := Nat.mod_lt c h2τ_pos
  have haxc : a * x + c = 2 ^ τ * q + r := by
    have hc : c = 2 ^ τ * (c / 2 ^ τ) + r := (Nat.div_add_mod c (2 ^ τ)).symm
    calc a * x + c = 2 ^ τ * a' * x + (2 ^ τ * (c / 2 ^ τ) + r) := by rw [ha_eq, ← hc]
      _ = 2 ^ τ * q + r := by simp only [q]; ring
  have hmod : (2 ^ τ * q + r) % (2 ^ τ * 2 ^ (K - τ)) = 2 ^ τ * (q % 2 ^ (K - τ)) + r := by
    have hq : q = 2 ^ (K - τ) * (q / 2 ^ (K - τ)) + q % 2 ^ (K - τ) :=
      (Nat.div_add_mod q (2 ^ (K - τ))).symm
    have hlt : 2 ^ τ * (q % 2 ^ (K - τ)) + r < 2 ^ τ * 2 ^ (K - τ) := by
      have hqm : q % 2 ^ (K - τ) + 1 ≤ 2 ^ (K - τ) := Nat.mod_lt q h2Kτ_pos
      calc 2 ^ τ * (q % 2 ^ (K - τ)) + r < 2 ^ τ * (q % 2 ^ (K - τ)) + 2 ^ τ := by omega
        _ = 2 ^ τ * (q % 2 ^ (K - τ) + 1) := by ring
        _ ≤ 2 ^ τ * 2 ^ (K - τ) := Nat.mul_le_mul_left _ hqm
    have hrew : 2 ^ τ * q + r =
        2 ^ τ * 2 ^ (K - τ) * (q / 2 ^ (K - τ)) + (2 ^ τ * (q % 2 ^ (K - τ)) + r) := by
      conv_lhs => rw [hq]
      ring
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hdiv : (2 ^ τ * (q % 2 ^ (K - τ)) + r) / (2 ^ τ * 2 ^ (L - 1 - τ)) =
      (q % 2 ^ (K - τ)) / 2 ^ (L - 1 - τ) := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_add_div h2τ_pos, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hqmod : q % 2 ^ (K - τ) = (a' * (x % 2 ^ (K - τ)) + c / 2 ^ τ) % 2 ^ (K - τ) := by
    simp only [q]
    conv_lhs => rw [Nat.add_mod, Nat.mul_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [haxc, h2K, hmod, h2L, hdiv, hqmod]

/-- Algebraic reduction in the proof of Proposition 1: factoring
`a = 2 ^ τ * a'` removes `c % 2 ^ τ` and reduces the modulus from `2 ^ K` to `2 ^ (K - τ)` and
the divisor from `2 ^ (L - 1)` to `2 ^ (L - 1 - τ)`. -/
theorem almostInvertible_reduction {K L a c x : ℕ} (hKL : L - 1 ≤ K)
    (ha0 : 1 ≤ a) (haL : a < 2 ^ L) :
    let τ := trailingZeros a
    let a' := a / 2 ^ τ
    ((a * x + c) % 2 ^ K) / 2 ^ (L - 1) =
      ((a' * (x % 2 ^ (K - τ)) + c / 2 ^ τ) % 2 ^ (K - τ)) / 2 ^ (L - 1 - τ) :=
  almostInvertible_reduction_of_trailingZeros_le hKL ha0 (trailingZeros_le_sub_one ha0 haL)

/-- Bijection between `Fin (2 ^ K)` and `Fin (2 ^ τ) × Fin (2 ^ (K - τ))` via quotient and
remainder by `2 ^ (K - τ)`. -/
private def finTwoPowSplitEquiv {K τ : ℕ} (hτK : τ ≤ K) :
    Fin (2 ^ K) ≃ Fin (2 ^ τ) × Fin (2 ^ (K - τ)) where
  toFun x :=
    (⟨x.val / 2 ^ (K - τ), by
        have h : 2 ^ K = 2 ^ (K - τ) * 2 ^ τ := by rw [← pow_add, Nat.sub_add_cancel hτK]
        exact Nat.div_lt_of_lt_mul (h ▸ x.isLt)⟩,
     ⟨x.val % 2 ^ (K - τ), Nat.mod_lt _ (by positivity)⟩)
  invFun p :=
    ⟨2 ^ (K - τ) * p.1.val + p.2.val, by
      have h : 2 ^ K = 2 ^ (K - τ) * 2 ^ τ := by rw [← pow_add, Nat.sub_add_cancel hτK]
      rw [h]
      have hp1 : p.1.val + 1 ≤ 2 ^ τ := p.1.isLt
      have hp2 : p.2.val < 2 ^ (K - τ) := p.2.isLt
      calc 2 ^ (K - τ) * p.1.val + p.2.val < 2 ^ (K - τ) * p.1.val + 2 ^ (K - τ) := by omega
        _ = 2 ^ (K - τ) * (p.1.val + 1) := by ring
        _ ≤ 2 ^ (K - τ) * 2 ^ τ := Nat.mul_le_mul_left _ hp1⟩
  left_inv x := Fin.ext (Nat.div_add_mod x.val (2 ^ (K - τ)))
  right_inv p := by
    have hpos : 0 < 2 ^ (K - τ) := by positivity
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · simp only
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · simp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

/-- For odd `a'`, the affine map `x' ↦ (a' * x' + c') % 2 ^ m` is a permutation of
`Fin (2 ^ m)`. -/
private noncomputable def oddAffineEquiv (m a' c' : ℕ) (ha' : Odd a') :
    Fin (2 ^ m) ≃ Fin (2 ^ m) :=
  Equiv.ofBijective
    (fun x' : Fin (2 ^ m) => ⟨(a' * x'.val + c') % 2 ^ m, Nat.mod_lt _ (by positivity)⟩)
    (Finite.injective_iff_bijective.1 fun x₁ x₂ h => by
      have hval : (a' * x₁.val + c') % 2 ^ m = (a' * x₂.val + c') % 2 ^ m :=
        congrArg Fin.val h
      have hcop : Nat.Coprime (2 ^ m) a' :=
        Nat.Coprime.pow_left m (Nat.coprime_comm.1 ha'.coprime_two_right)
      have hmod : x₁.val ≡ x₂.val [MOD 2 ^ m] :=
        Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_right_cancel' c' hval)
      exact Fin.ext (by
        rw [Nat.ModEq, Nat.mod_eq_of_lt x₁.isLt, Nat.mod_eq_of_lt x₂.isLt] at hmod
        exact hmod))

private theorem oddAffineEquiv_apply (m a' c' : ℕ) (ha' : Odd a') (x' : Fin (2 ^ m)) :
    (oddAffineEquiv m a' c' ha' x').val = (a' * x'.val + c') % 2 ^ m :=
  rfl

/-- For `d ≤ m` and `b < 2 ^ (m - d)`, there are exactly `2 ^ d` elements `z : Fin (2 ^ m)`
satisfying `z.val / 2 ^ d = b`. -/
private theorem card_filter_div_two_pow {m d b : ℕ} (hd : d ≤ m) (hb : b < 2 ^ (m - d)) :
    #{z : Fin (2 ^ m) | z.val / 2 ^ d = b} = 2 ^ d := by
  have h2d_pos : 0 < 2 ^ d := by positivity
  have h2m : 2 ^ m = 2 ^ d * 2 ^ (m - d) := by rw [← pow_add, Nat.add_sub_cancel' hd]
  let e : Fin (2 ^ d) ≃ {z : Fin (2 ^ m) // z.val / 2 ^ d = b} :=
    { toFun := fun t =>
        ⟨⟨2 ^ d * b + t.val, by
          rw [h2m]
          calc 2 ^ d * b + t.val < 2 ^ d * b + 2 ^ d := by omega
            _ = 2 ^ d * (b + 1) := by ring
            _ ≤ 2 ^ d * 2 ^ (m - d) := Nat.mul_le_mul_left _ hb⟩,
         by rw [Nat.mul_add_div h2d_pos, Nat.div_eq_of_lt t.isLt, Nat.add_zero]⟩
      invFun := fun z => ⟨z.1.val % 2 ^ d, Nat.mod_lt _ h2d_pos⟩
      left_inv := fun t => Fin.ext (by simp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt])
      right_inv := fun z => Subtype.ext (Fin.ext (by
        simp only
        have h := Nat.div_add_mod z.1.val (2 ^ d)
        rw [z.2] at h
        exact h)) }
  have hcard : #{z : Fin (2 ^ m) | z.val / 2 ^ d = b} =
      Fintype.card {z : Fin (2 ^ m) // z.val / 2 ^ d = b} := by
    rw [Fintype.card_subtype]
  rw [hcard, ← Fintype.card_congr e, Fintype.card_fin]

/-- Generalization of Proposition 1 to any nonzero `a : ℕ` with `trailingZeros a ≤ L - 1`. -/
theorem card_filter_almostInvertible_of_trailingZeros_le {K L a b c : ℕ} (hL : 1 ≤ L)
    (hKL : L - 1 ≤ K) (ha0 : 1 ≤ a) (hτL : trailingZeros a ≤ L - 1)
    (hb : b < 2 ^ (K + 1 - L)) :
    #{x : Fin (2 ^ K) | ((a * x.val + c) % 2 ^ K) / 2 ^ (L - 1) = b} = 2 ^ (L - 1) := by
  set τ := trailingZeros a
  set a' := a / 2 ^ τ
  have hτK : τ ≤ K := hτL.trans hKL
  have ha'_odd : Odd a' := (trailingZeros_mul_div_and_odd (by omega)).2
  have hred : ∀ x : Fin (2 ^ K),
      (((a * x.val + c) % 2 ^ K) / 2 ^ (L - 1) = b) ↔
        (((a' * (x.val % 2 ^ (K - τ)) + c / 2 ^ τ) % 2 ^ (K - τ)) / 2 ^ (L - 1 - τ) = b) := by
    intro x
    rw [almostInvertible_reduction_of_trailingZeros_le hKL ha0 hτL]
  rw [filter_congr (fun x _ => hred x)]
  -- Reindex `x : Fin (2 ^ K)` by `(q, x') : Fin (2 ^ τ) × Fin (2 ^ (K - τ))`
  let e1 := finTwoPowSplitEquiv hτK
  let e2 := Equiv.prodCongrRight (fun _ : Fin (2 ^ τ) =>
    oddAffineEquiv (K - τ) a' (c / 2 ^ τ) ha'_odd)
  let e := e1.trans e2
  have hpred : ∀ x : Fin (2 ^ K),
      (((a' * (x.val % 2 ^ (K - τ)) + c / 2 ^ τ) % 2 ^ (K - τ)) / 2 ^ (L - 1 - τ) = b) ↔
        ((e x).2.val / 2 ^ (L - 1 - τ) = b) := by
    intro x
    simp only [e, e1, e2, Equiv.trans_apply, Equiv.prodCongrRight_apply, finTwoPowSplitEquiv,
      Equiv.coe_fn_mk, oddAffineEquiv_apply]
  rw [filter_congr (fun x _ => hpred x)]
  have hcard_eq : #{x : Fin (2 ^ K) | (e x).2.val / 2 ^ (L - 1 - τ) = b} =
      #{p : Fin (2 ^ τ) × Fin (2 ^ (K - τ)) | p.2.val / 2 ^ (L - 1 - τ) = b} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl))
  rw [hcard_eq]
  have hprod :
      (univ.filter fun p : Fin (2 ^ τ) × Fin (2 ^ (K - τ)) =>
          p.2.val / 2 ^ (L - 1 - τ) = b) =
        (univ : Finset (Fin (2 ^ τ))) ×ˢ
          (univ.filter fun z : Fin (2 ^ (K - τ)) => z.val / 2 ^ (L - 1 - τ) = b) := by
    ext ⟨q, z⟩
    simp
  change #(univ.filter fun p : Fin (2 ^ τ) × Fin (2 ^ (K - τ)) =>
      p.2.val / 2 ^ (L - 1 - τ) = b) = 2 ^ (L - 1)
  rw [hprod, card_product, card_univ, Fintype.card_fin]
  have hd : L - 1 - τ ≤ K - τ := by omega
  have hsub : K - τ - (L - 1 - τ) = K + 1 - L := by omega
  rw [card_filter_div_two_pow hd (hsub ▸ hb), ← pow_add, Nat.add_sub_cancel' hτL]

/-- **Proposition 1**: given integers `K, L` satisfying
`K ≥ L - 1 ≥ 0` (i.e., `1 ≤ L` and `L - 1 ≤ K`), `a ∈ [1, 2 ^ L)`, `b ∈ [0, 2 ^ (K - L + 1))`,
and `c : ℕ` (in particular any `c ∈ [0, 2 ^ K)`), there are exactly `2 ^ (L - 1)` integers
`x ∈ [0, 2 ^ K)` satisfying `((a * x + c) % 2 ^ K) / 2 ^ (L - 1) = b`. -/
theorem card_filter_almostInvertible {K L a b c : ℕ} (hL : 1 ≤ L) (hKL : L - 1 ≤ K)
    (ha0 : 1 ≤ a) (haL : a < 2 ^ L) (hb : b < 2 ^ (K + 1 - L)) :
    #{x : Fin (2 ^ K) | ((a * x.val + c) % 2 ^ K) / 2 ^ (L - 1) = b} = 2 ^ (L - 1) :=
  card_filter_almostInvertible_of_trailingZeros_le hL hKL ha0 (trailingZeros_le_sub_one ha0 haL) hb

/-- **Example 1** (`main.tex:281-299`): the solutions `x ∈ [0, 64)` to
`((6 * x + 10) % 64) / 4 = 5` are precisely `{2, 23, 34, 55}`. -/
theorem example_almostInvertible_sols :
    ({x : Fin 64 | ((6 * x.val + 10) % 64) / 4 = 5} : Finset (Fin 64)) =
      {⟨2, by omega⟩, ⟨23, by omega⟩, ⟨34, by omega⟩, ⟨55, by omega⟩} := by
  decide

/-- **Example 1** (`main.tex:281-299`): the equation `((6 * x + 10) % 64) / 4 = 5` has exactly
`4 = 2 ^ (3 - 1)` solutions in `[0, 64)`. -/
theorem example_almostInvertible_card :
    #{x : Fin 64 | ((6 * x.val + 10) % 64) / 4 = 5} = 4 := by
  simpa using card_filter_almostInvertible (K := 6) (L := 3) (a := 6) (b := 5) (c := 10)
    (by omega) (by omega) (by omega) (by omega) (by omega)

end Papers.arxiv_1202_4961

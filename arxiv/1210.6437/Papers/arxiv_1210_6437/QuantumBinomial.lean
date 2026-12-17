/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.FieldTheory.RatFunc.Basic
public import PaperLib.Algebra.QuantumGroup.QuantumInteger.Catalan
public import PaperLib.Algebra.QuantumGroup.QuantumInteger.Chebyshev
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Signed quantum binomials and subset inversion counts

The signed quantum binomial coefficients $\begin{bmatrix} m \\ k \end{bmatrix}_q$ for
$m \in \mathbb{Z}$ and $k \in \mathbb{N}$, the subset inversion count $\ell(S, T)$ of §3.1,
Lemma 3.2.2 (`lem:binom`), and the subset-cancellation identity Eq. (3.7) (`toprove`) of
Cautis, Kamnitzer and Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`).

The quantum integers `[r]_q` and quantum factorials `[k]_q!` are `TauCeti.quantumInteger` and
`TauCeti.quantumFactorial`. The quantum binomial `qBinom q m k` is the value at `v = q` of the
Laurent polynomial `TauCeti.signedLaurentQuantumBinomial m k` in `ℤ[v, v⁻¹]`, and its identities
are the images of the corresponding identities in `ℤ[v, v⁻¹]`.

## Hypotheses on the quantum parameter

Three hypotheses on the parameter `q` of a field `K` are in use in this formalization, each
implying the next.

* `Transcendental ℚ q` (with `CharZero K`) is the hypothesis of the main theorems. It implies
  that `q` is generic: `isGenericQuantumParameter_of_transcendental`. The instance `CharZero K`
  provides the `ℚ`-algebra structure on `K` that the statement refers to.
* `TauCeti.IsGenericQuantumParameter q` says that `q ≠ 0` and that `q` is not a root of unity.
  It is equivalent to the non-vanishing of all `[k]_q!`
  (`TauCeti.forall_quantumFactorial_ne_zero_iff`), so it is what dividing by quantum integers
  needs. It implies `q - q⁻¹ ≠ 0`: `TauCeti.IsGenericQuantumParameter.sub_inv_ne_zero`.
* `q - q⁻¹ ≠ 0`, that is `q ∉ {0, 1, -1}`, is what the quotient formula
  `[r]_q = (q ^ r - q ^ (-r)) / (q - q⁻¹)` needs in order to agree with the Laurent polynomial
  `[r]_v`. It implies `q ≠ 0`: `TauCeti.ne_zero_of_sub_inv_ne_zero`.

Each identity of `qBinom` below is stated under the weakest of these that it needs:

* no hypothesis for identities among the `qBinom q m k` with integer coefficients (`qBinom_inv`,
  `qBinom_neg`, `qBinom_natCast_eq_zero_of_lt`, `qBinom_natCast_self`, `qBinom_natCast_symm`), and
  for `qBinom_succ_right_eq`, both sides of which vanish when `q - q⁻¹ = 0`;
* `q ≠ 0` for identities with powers of `q` as coefficients (`qBinom_succ_succ`,
  `qBinom_succ_succ'`) and for the comparison `qBinom_natCast_of_ne_zero` with
  `TauCeti.quantumBinomial`;
* `q - q⁻¹ ≠ 0` for identities with quantum integers as coefficients (`qBinom_one_right`,
  `qBinom_mul_quantumFactorial`);
* `[k]_q! ≠ 0` for the quotient formula `qBinom_eq_prod_div`.

All are images under `qBinom_eq_laurentEval` of identities in `ℤ[v, v⁻¹]`.

## Main definitions

* `qBinom q m k`: the signed quantum binomial coefficient
  $\begin{bmatrix} m \\ k \end{bmatrix}_q$.
* `invCount S T`: the number $\ell(S, T)$ of pairs `(i, j) ∈ S × T` with `i < j`.

## Main results

* `qBinom_eq_laurentEval`: `qBinom u m k` is the value at a unit `u` of
  `TauCeti.signedLaurentQuantumBinomial m k`.
* `qBinom_natCast_of_ne_zero`: for a natural upper argument and `q ≠ 0`, `qBinom` is
  `TauCeti.quantumBinomial`.
* `qBinom_mul_quantumFactorial`: `[m choose k]_q [k]_q! = [m]_q [m - 1]_q ⋯ [m - k + 1]_q`.
* `qBinom_succ_succ`, `qBinom_succ_succ'`: the two Pascal rules.
* `qBinom_neg`: the reflection `[-m choose k]_q = (-1) ^ k [m + k - 1 choose k]_q`.
* `qBinom_eq_sum_invCount`, `qBinom_eq_sum_invCount_neg`: Lemma 3.2.2, the quantum binomial as a
  sum over `k`-element subsets weighted by inversion counts.
* `commutator_subset_sum`: Eq. (3.7).
-/

public section

open scoped BigOperators
open Finset TauCeti

namespace Papers.arxiv_1210_6437

section SignedQBinom

variable {K : Type*} [Field K]

/-- A parameter transcendental over `ℚ` is generic: it is nonzero and not a root of unity. -/
theorem isGenericQuantumParameter_of_transcendental [CharZero K] {q : K}
    (hq : Transcendental ℚ q) : IsGenericQuantumParameter q :=
  isGenericQuantumParameter_iff.mpr ⟨hq.ne_zero, fun n hn h ↦
    hq ⟨.X ^ n - .C 1, Polynomial.X_pow_sub_C_ne_zero hn 1, by simp [h]⟩⟩

/-- A parameter `q` transcendental over `ℚ` satisfies `q - q⁻¹ ≠ 0`. -/
theorem sub_inv_ne_zero_of_transcendental [CharZero K] {q : K}
    (hq : Transcendental ℚ q) : q - q⁻¹ ≠ 0 :=
  (isGenericQuantumParameter_of_transcendental hq).sub_inv_ne_zero

open Classical in
/-- The signed quantum binomial coefficient $\begin{bmatrix} m \\ k \end{bmatrix}_q$ for
$m \in \mathbb{Z}$ and $k \in \mathbb{N}$: the value at `v = q` of the Laurent polynomial
`TauCeti.signedLaurentQuantumBinomial m k`, for every `q ≠ 0`. In particular at a root of unity
it is the value of that Laurent polynomial, where the quotient
`[m]_q [m - 1]_q ⋯ [m - k + 1]_q / [k]_q!` may be `0 / 0`. At `q = 0`, where Laurent polynomials
have no value, it is the integer binomial coefficient `Ring.choose m k`, the value at `v = 1`. -/
noncomputable def qBinom (q : K) (m : ℤ) (k : ℕ) : K :=
  laurentEval (if hq : q = 0 then 1 else Units.mk0 q hq) (signedLaurentQuantumBinomial m k)

/-- At a unit `u`, `qBinom u m k` is the value of `TauCeti.signedLaurentQuantumBinomial m k`. -/
theorem qBinom_eq_laurentEval (u : Kˣ) (m : ℤ) (k : ℕ) :
    qBinom (u : K) m k = laurentEval u (signedLaurentQuantumBinomial m k) := by
  simp [qBinom]

/-- At `q = 0`, `qBinom` is the integer binomial coefficient. -/
theorem qBinom_zero_left (m : ℤ) (k : ℕ) : qBinom (0 : K) m k = (Ring.choose m k : ℤ) := by
  simp [qBinom]

/-- `[m choose 0]_q = 1`. -/
@[simp]
theorem qBinom_zero_right (q : K) (m : ℤ) : qBinom q m 0 = 1 := by
  simp [qBinom]

/-- The quantum binomial coefficients are invariant under `q ↦ q⁻¹`. -/
@[simp]
theorem qBinom_inv (q : K) (m : ℤ) (k : ℕ) : qBinom q⁻¹ m k = qBinom q m k := by
  obtain rfl | hq := eq_or_ne q 0
  · rw [inv_zero]
  lift q to Kˣ using hq.isUnit
  rw [← Units.val_inv_eq_inv_val, qBinom_eq_laurentEval, qBinom_eq_laurentEval,
    ← laurentEval_invert, invert_signedLaurentQuantumBinomial]

/-- The reflection `[-m choose k]_q = (-1) ^ k [m + k - 1 choose k]_q`. -/
theorem qBinom_neg (q : K) (m : ℤ) (k : ℕ) :
    qBinom q (-m) k = (-1 : K) ^ k * qBinom q (m + k - 1) k := by
  simp only [qBinom, signedLaurentQuantumBinomial_neg, map_mul, map_pow, map_neg, map_one]

/-! ### Natural upper argument -/

/-- `[n choose k]_q = 0` for natural numbers `n < k`. -/
theorem qBinom_natCast_eq_zero_of_lt (q : K) {n k : ℕ} (h : n < k) : qBinom q (n : ℤ) k = 0 := by
  simp [qBinom, laurentQuantumBinomial_eq_zero_of_lt h]

/-- `[n choose n]_q = 1`. -/
@[simp]
theorem qBinom_natCast_self (q : K) (n : ℕ) : qBinom q (n : ℤ) n = 1 := by
  simp [qBinom]

/-- The symmetry `[n choose n - k]_q = [n choose k]_q` for natural numbers `k ≤ n`. -/
theorem qBinom_natCast_symm (q : K) {n k : ℕ} (h : k ≤ n) :
    qBinom q (n : ℤ) (n - k) = qBinom q (n : ℤ) k := by
  simp only [qBinom, signedLaurentQuantumBinomial_natCast, laurentQuantumBinomial_symm h]

/-- For a natural upper argument and `q ≠ 0`, `qBinom q n k` is `TauCeti.quantumBinomial q n k`.
(At `q = 0` the Pascal recurrence defining `TauCeti.quantumBinomial` degenerates, and the two
differ: `qBinom 0 2 1 = 2` and `quantumBinomial 0 2 1 = 0`.) -/
theorem qBinom_natCast_of_ne_zero {q : K} (hq : q ≠ 0) (n k : ℕ) :
    qBinom q (n : ℤ) k = quantumBinomial q n k := by
  lift q to Kˣ using hq.isUnit
  rw [qBinom_eq_laurentEval, signedLaurentQuantumBinomial_natCast,
    laurentEval_laurentQuantumBinomial]

/-! ### The Pascal rules -/

/-- The Pascal rule
`[m + 1 choose k + 1]_q = q ^ (-(k + 1)) [m choose k + 1]_q + q ^ (m - k) [m choose k]_q`
for `q ≠ 0`. -/
theorem qBinom_succ_succ {q : K} (hq : q ≠ 0) (m : ℤ) (k : ℕ) :
    qBinom q (m + 1) (k + 1) =
      q ^ (-(k + 1 : ℤ)) * qBinom q m (k + 1) + q ^ (m - k) * qBinom q m k := by
  lift q to Kˣ using hq.isUnit
  simp only [qBinom_eq_laurentEval, signedLaurentQuantumBinomial_succ_succ, map_add, map_mul,
    laurentEval_T, Units.val_zpow_eq_zpow_val]
  exact add_comm _ _

/-- The Pascal rule
`[m + 1 choose k + 1]_q = q ^ (k + 1) [m choose k + 1]_q + q ^ (-(m - k)) [m choose k]_q`
for `q ≠ 0`, the image of `qBinom_succ_succ` under `q ↦ q⁻¹`. -/
theorem qBinom_succ_succ' {q : K} (hq : q ≠ 0) (m : ℤ) (k : ℕ) :
    qBinom q (m + 1) (k + 1) =
      q ^ (k + 1 : ℤ) * qBinom q m (k + 1) + q ^ (-(m - k)) * qBinom q m k := by
  simpa only [qBinom_inv, inv_zpow', neg_neg] using qBinom_succ_succ (inv_ne_zero hq) m k

/-! ### Identities involving quantum integers -/

/-- `[m choose 1]_q = [m]_q`. -/
@[simp]
theorem qBinom_one_right {q : K} (hq : q - q⁻¹ ≠ 0) (m : ℤ) :
    qBinom q m 1 = quantumInteger q m := by
  lift q to Kˣ using (ne_zero_of_sub_inv_ne_zero hq).isUnit
  rw [qBinom_eq_laurentEval, signedLaurentQuantumBinomial_one_right,
    laurentEval_laurentQuantumInteger hq]

/-- The quantum integer identity $[a]_q^2 - 1 = [a - 1]_q [a + 1]_q$. -/
theorem quantumInteger_sq_sub_one {q : K} (hq : q - q⁻¹ ≠ 0) (a : ℤ) :
    quantumInteger q a ^ 2 - 1 = quantumInteger q (a - 1) * quantumInteger q (a + 1) := by
  have h := quantumInteger_mul_add_sub q a (a - 1) 1
  rw [show a - 1 + 1 = a by ring, show a - (a - 1) = 1 by ring, quantumInteger_one hq] at h
  linear_combination h

/-- The quantum integer identity $q [r]_q - [r - 1]_q = q^r$. -/
theorem quantumInteger_mul_q_sub_pred {q : K} (hq : q - q⁻¹ ≠ 0) (r : ℤ) :
    q * quantumInteger q r - quantumInteger q (r - 1) = q ^ r := by
  have h := quantumInteger_add q r (-1)
  rw [show r + (-1) = r - 1 by ring, quantumInteger_neg, quantumInteger_one hq,
    neg_neg, zpow_one] at h
  linear_combination -h

/-- The quantum integer identity $[r]_q - q^{-1} [r + 1]_q = -q^{-(r + 1)}$. -/
theorem quantumInteger_sub_q_inv_succ {q : K} (hq : q - q⁻¹ ≠ 0) (r : ℤ) :
    quantumInteger q r - q⁻¹ * quantumInteger q (r + 1) = -(q ^ (-(r + 1))) := by
  have h := quantumInteger_add q (-1) (r + 1)
  rw [show (-1 : ℤ) + (r + 1) = r by ring, quantumInteger_neg,
    quantumInteger_one hq, zpow_neg_one] at h
  linear_combination h

/-- The quantum integer identity $q^{m+1} - q [m+1]_q = -[m]_q$. -/
theorem pow_succ_sub_mul_quantumInteger {q : K} (hq : q - q⁻¹ ≠ 0) (m : ℕ) :
    q ^ (m + 1) - q * quantumInteger q ((m + 1 : ℕ) : ℤ) = -quantumInteger q (m : ℤ) := by
  have h := quantumInteger_mul_q_sub_pred hq ((m + 1 : ℕ) : ℤ)
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring, zpow_natCast] at h
  linear_combination -h

/-- $\binom{r + 1}{r}_q = [r + 1]_q$. -/
theorem qBinom_succ_self {q : K} (hq : q - q⁻¹ ≠ 0) (r : ℕ) :
    qBinom q ((r + 1 : ℕ) : ℤ) r = quantumInteger q ((r + 1 : ℕ) : ℤ) := by
  rw [← qBinom_one_right hq, ← qBinom_natCast_symm q (Nat.le_add_left 1 r), Nat.add_sub_cancel]

/-- $\binom{r + 1}{r}_q \neq 0$ for generic $q$. -/
theorem qBinom_succ_ne_zero {q : K} (hq : IsGenericQuantumParameter q) (r : ℕ) :
    qBinom q ((r + 1 : ℕ) : ℤ) r ≠ 0 := by
  rw [qBinom_succ_self hq.sub_inv_ne_zero]
  exact quantumInteger_ne_zero hq (by omega)

/-- The alternating $q$-binomial sum of Lemma 6.1.1 (`le:singlesum`):
$\sum_{t=0}^c (-1)^t q^{(c-1)t} \begin{bmatrix} c \\ t \end{bmatrix}_q = \delta_{c,0}$. -/
theorem qBinom_alt_sum {q : K} (hq : q ≠ 0) (c : ℕ) :
    ∑ t ∈ range (c + 1),
      (-1 : K) ^ t * q ^ (((c : ℤ) - 1) * (t : ℤ)) * qBinom q (c : ℤ) t =
      if c = 0 then 1 else 0 := by
  rw [← sum_alternating_quantumBinomial hq c]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [qBinom_natCast_of_ne_zero hq, mul_comm ((c : ℤ) - 1)]

/-- $\binom{r + 1}{r}_q = [r + 1]_q$ for `TauCeti.quantumBinomial`. -/
theorem quantumBinomial_succ_self {q : K} (hq : q - q⁻¹ ≠ 0) (r : ℕ) :
    quantumBinomial q (r + 1) r = quantumInteger q ((r + 1 : ℕ) : ℤ) := by
  rw [← quantumBinomial_symm q (Nat.le_add_right r 1), Nat.add_sub_cancel_left,
    quantumBinomial_one_right hq]

/-- The product formula `[m choose k]_q [k]_q! = [m]_q [m - 1]_q ⋯ [m - k + 1]_q`. -/
theorem qBinom_mul_quantumFactorial {q : K} (hq : q - q⁻¹ ≠ 0) (m : ℤ) (k : ℕ) :
    qBinom q m k * quantumFactorial q k = ∏ j ∈ range k, quantumInteger q (m - j) := by
  lift q to Kˣ using (ne_zero_of_sub_inv_ne_zero hq).isUnit
  rw [qBinom_eq_laurentEval, ← laurentEval_laurentQuantumFactorial hq, ← map_mul,
    signedLaurentQuantumBinomial_mul_laurentQuantumFactorial, map_prod]
  simp only [laurentEval_laurentQuantumInteger hq]

/-- Whenever `[k]_q! ≠ 0`, `[m choose k]_q = [m]_q [m - 1]_q ⋯ [m - k + 1]_q / [k]_q!`. -/
theorem qBinom_eq_prod_div {q : K} {k : ℕ} (hk : quantumFactorial q k ≠ 0) (m : ℤ) :
    qBinom q m k = (∏ j ∈ range k, quantumInteger q (m - j)) / quantumFactorial q k := by
  obtain rfl | hk₀ := eq_or_ne k 0
  · simp
  · exact eq_div_of_mul_eq hk
      (qBinom_mul_quantumFactorial (sub_inv_ne_zero_of_quantumFactorial_ne_zero hk₀ hk) m k)

/-- The absorption identity `[m choose k + 1]_v [k + 1]_v = [m choose k]_v [m - k]_v` in
`ℤ[v, v⁻¹]`, for every integer upper argument. -/
private theorem signedLaurentQuantumBinomial_succ_right_eq (m : ℤ) (k : ℕ) :
    signedLaurentQuantumBinomial m (k + 1) * laurentQuantumInteger (k + 1) =
      signedLaurentQuantumBinomial m k * laurentQuantumInteger (m - k) := by
  have h := signedLaurentQuantumBinomial_mul_laurentQuantumFactorial m (k + 1)
  rw [prod_range_succ, ← signedLaurentQuantumBinomial_mul_laurentQuantumFactorial m k,
    laurentQuantumFactorial_succ] at h
  exact mul_right_cancel₀ (laurentQuantumFactorial_ne_zero k) (by linear_combination h)

/-- The absorption identity `[m choose k + 1]_q [k + 1]_q = [m choose k]_q [m - k]_q`, for every
`q`. (When `q - q⁻¹ = 0` both quantum integers are `0`.) -/
theorem qBinom_succ_right_eq (q : K) (m : ℤ) (k : ℕ) :
    qBinom q m (k + 1) * quantumInteger q (k + 1) =
      qBinom q m k * quantumInteger q (m - k) := by
  by_cases hq : q - q⁻¹ = 0
  · simp [quantumInteger_def, hq]
  lift q to Kˣ using (ne_zero_of_sub_inv_ne_zero hq).isUnit
  simp only [qBinom_eq_laurentEval, ← laurentEval_laurentQuantumInteger hq, ← map_mul,
    signedLaurentQuantumBinomial_succ_right_eq]

/-- The Pascal-type identity behind the commutation relation of divided powers (Eq. (4.1) of
`arXiv:1210.6437v4` and the square switch `eq:commutation`):
`[r - k]_q [m choose k + 1]_q + [m + r + 1 - k]_q [m choose k]_q =
[r + 1]_q [m + 1 choose k + 1]_q`, for `q ≠ 0`. -/
theorem quantumInteger_mul_qBinom_succ_succ {q : K} (hq : q ≠ 0) (m : ℤ) (r k : ℕ) :
    quantumInteger q (r - k) * qBinom q m (k + 1) +
      quantumInteger q (m + r + 1 - k) * qBinom q m k =
    quantumInteger q ((r + 1 : ℕ) : ℤ) * qBinom q (m + 1) (k + 1) := by
  have h₁ : quantumInteger q (r + 1) * q ^ (k + 1 : ℤ) =
      q ^ (r + 1 : ℤ) * quantumInteger q (k + 1) + quantumInteger q (r - k) := by
    have h := quantumInteger_add q ((r : ℤ) - k) (k + 1)
    rw [show (r : ℤ) - k + (k + 1) = r + 1 by ring] at h
    have e₁ : q ^ (-(k + 1 : ℤ)) * q ^ (k + 1 : ℤ) = 1 := by
      rw [← zpow_add₀ hq, neg_add_cancel, zpow_zero]
    have e₂ : q ^ ((r : ℤ) - k) * q ^ (k + 1 : ℤ) = q ^ (r + 1 : ℤ) := by
      rw [← zpow_add₀ hq]; congr 1; ring
    linear_combination q ^ (k + 1 : ℤ) * h + quantumInteger q (r - k) * e₁ +
      quantumInteger q (k + 1) * e₂
  have h₂ : quantumInteger q (m + r + 1 - k) =
      q ^ (r + 1 : ℤ) * quantumInteger q (m - k) + q ^ (-(m - k)) * quantumInteger q (r + 1) := by
    rw [← quantumInteger_add]; congr 1; ring
  rw [qBinom_succ_succ' hq, h₂, Nat.cast_succ]
  linear_combination -qBinom q m (k + 1) * h₁ - q ^ (r + 1 : ℤ) * qBinom_succ_right_eq q m k

end SignedQBinom

section InvCount

/-- Number of ordered pairs `(i, j) ∈ S × T` with `i < j`, written $\ell(S, T)$ in §3.1. -/
def invCount {n : ℕ} (S T : Finset (Fin n)) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ p.fst < p.snd).card

/-- `ℓ(S, T)` as a sum over `i ∈ S` of the number of `j ∈ T` with `i < j`. -/
theorem invCount_eq_sum {n : ℕ} (S T : Finset (Fin n)) :
    invCount S T = ∑ i ∈ S, (T.filter fun j ↦ i < j).card := by
  unfold invCount
  rw [card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [card_eq_sum_ones, sum_filter]

/-- `ℓ(∅, T) = 0`. -/
@[simp]
theorem invCount_empty_left {n : ℕ} (T : Finset (Fin n)) : invCount ∅ T = 0 := by
  simp [invCount]

/-- `ℓ(S, ∅) = 0`. -/
@[simp]
theorem invCount_empty_right {n : ℕ} (S : Finset (Fin n)) : invCount S ∅ = 0 := by
  simp [invCount]

/-- `ℓ({r}, T)` is the number of elements of `T` above `r`. -/
theorem invCount_singleton_left {n : ℕ} (r : Fin n) (T : Finset (Fin n)) :
    invCount {r} T = (T.filter fun j ↦ r < j).card := by
  simp [invCount_eq_sum]

/-- `ℓ(S, {r})` is the number of elements of `S` below `r`. -/
theorem invCount_singleton_right {n : ℕ} (S : Finset (Fin n)) (r : Fin n) :
    invCount S {r} = (S.filter fun i ↦ i < r).card := by
  rw [invCount_eq_sum, card_eq_sum_ones, sum_filter]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : i < r <;> simp [filter_singleton, h]

/-- `ℓ` is additive over disjoint unions in its first argument. -/
theorem invCount_union_left {n : ℕ} {S₁ S₂ T : Finset (Fin n)} (h : Disjoint S₁ S₂) :
    invCount (S₁ ∪ S₂) T = invCount S₁ T + invCount S₂ T := by
  simp only [invCount_eq_sum, sum_union h]

/-- `ℓ` is additive over disjoint unions in its second argument. -/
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
  have hswap : ((T ×ˢ S).filter fun p ↦ p.fst < p.snd).card =
      ((S ×ˢ T).filter fun p ↦ p.snd < p.fst).card := by
    refine card_bij (fun p _ ↦ (p.snd, p.fst)) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.left.right, hp.left.left⟩, hp.right⟩
    · intro p₁ _ p₂ _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨(p.snd, p.fst), ⟨⟨hp.left.right, hp.left.left⟩, hp.right⟩, rfl⟩
  rw [hswap, ← card_union_of_disjoint]
  · have hunion : ((S ×ˢ T).filter fun p ↦ p.fst < p.snd) ∪
        ((S ×ˢ T).filter fun p ↦ p.snd < p.fst) = S ×ˢ T := by
      ext p
      simp only [mem_union, mem_filter, mem_product]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp
        have hne : p.fst ≠ p.snd := fun heq ↦ Finset.disjoint_left.mp h hp.left (heq ▸ hp.right)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, hgt⟩
    rw [hunion, card_product]
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [mem_filter] at hp1 hp2
    exact lt_asymm hp1.right hp2.right

/-- For `T ⊆ S`, `ℓ(S \ T, U) + ℓ(T, U) = ℓ(S, U)`. -/
theorem invCount_sdiff_left {n : ℕ} {S T : Finset (Fin n)} (U : Finset (Fin n)) (h : T ⊆ S) :
    invCount (S \ T) U + invCount T U = invCount S U := by
  rw [← invCount_union_left disjoint_sdiff_self_left, sdiff_union_of_subset h]

/-- For `U ⊆ T`, `ℓ(S, T \ U) + ℓ(S, U) = ℓ(S, T)`. -/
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
    exact ⟨⟨j, hj.left, rfl⟩, (hemb i j).mpr hj.right⟩
  · intro j₁ _ j₂ _ h; exact emb.injective h
  · intro y hy
    simp only [mem_filter, mem_map] at hy
    rcases hy.left with ⟨j, hj, rfl⟩
    exact ⟨j, mem_filter.mpr ⟨hj, (hemb i j).mp hy.right⟩, rfl⟩

/-- Reversing the order of `Fin n` exchanges the two arguments of `ℓ`. -/
theorem invCount_map_rev {n : ℕ} (S T : Finset (Fin n)) :
    invCount (S.map Fin.revPerm.toEmbedding) (T.map Fin.revPerm.toEmbedding) = invCount T S := by
  unfold invCount
  refine card_bij' (fun p _ ↦ (p.snd.rev, p.fst.rev)) (fun p _ ↦ (p.snd.rev, p.fst.rev))
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p _ ↦ by simp) (fun p _ ↦ by simp)
  · simpa [and_comm] using hp
  · simpa [and_comm] using hp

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

private theorem disjoint_map_castSucc_last {n : ℕ} (S : Finset (Fin n)) :
    Disjoint (S.map Fin.castSuccEmb) {Fin.last n} := by
  rw [disjoint_singleton_right]
  intro hmem
  rcases mem_map.mp hmem with ⟨a, _, ha⟩
  exact (Fin.castSucc_lt_last a).ne ha

private theorem map_castSucc_preimage_of_notMem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∉ S) :
    (S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).map Fin.castSuccEmb = S := by
  ext x
  simp only [mem_map, mem_preimage, Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro hx
    have hne : x ≠ Fin.last n := fun heq ↦ h (heq ▸ hx)
    exact ⟨x.castPred hne, by simpa only [Fin.castSucc_castPred x hne] using hx,
      Fin.castSucc_castPred x hne⟩

private theorem map_castSucc_preimage_union_last {n : ℕ} {S : Finset (Fin (n + 1))}
    (h : Fin.last n ∈ S) :
    (S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).map Fin.castSuccEmb ∪
      {Fin.last n} = S := by
  ext x
  simp only [mem_union, mem_map, mem_preimage, mem_singleton, Fin.castSuccEmb_apply]
  constructor
  · rintro (⟨a, ha, rfl⟩ | rfl)
    · exact ha
    · exact h
  · intro hx
    by_cases hlast : x = Fin.last n
    · exact Or.inr hlast
    · left
      exact ⟨x.castPred hlast, by simpa only [Fin.castSucc_castPred x hlast] using hx,
        Fin.castSucc_castPred x hlast⟩

private theorem powersetCard_univ_eq_empty_of_lt {n k : ℕ} (h : n < k) :
    powersetCard k (univ : Finset (Fin n)) = ∅ :=
  powersetCard_eq_empty.mpr (by rwa [card_univ, Fintype.card_fin])

private theorem sum_invCount_filter_notMem_last {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    (n m : ℕ) :
    ∑ S ∈ (powersetCard m (univ : Finset (Fin (n + 1)))).filter (fun S ↦ Fin.last n ∉ S),
      q ^ (2 * (invCount S (univ \ S) : ℤ)) =
      q ^ (2 * (m : ℤ)) *
        ∑ S ∈ powersetCard m (univ : Finset (Fin n)),
          q ^ (2 * (invCount S (univ \ S) : ℤ)) := by
  rw [mul_sum]
  refine sum_bij' (fun S _ ↦ S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
    (fun S _ ↦ S.map Fin.castSuccEmb) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS ⊢
    have hc := congrArg Finset.card (map_castSucc_preimage_of_notMem hS.right)
    rw [card_map] at hc
    exact hc.trans hS.left
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS ⊢
    refine ⟨by rw [card_map]; exact hS, ?_⟩
    exact disjoint_singleton_right.mp (disjoint_map_castSucc_last S)
  · intro S hS
    simp only [mem_filter] at hS
    exact map_castSucc_preimage_of_notMem hS.right
  · intro S _
    ext a
    simp only [mem_preimage, mem_map, Fin.castSuccEmb_apply,
      (Fin.castSucc_injective n).eq_iff, exists_eq_right]
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    set S' := S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    have hS_eq : S = S'.map Fin.castSuccEmb := (map_castSucc_preimage_of_notMem hS.right).symm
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
    have hcardS' : S'.card = m := by
      have hc := congrArg Finset.card hS_eq; rw [card_map] at hc; omega
    rw [hc_eq, hS_eq, invCount_union_right (disjoint_map_castSucc_last _),
      invCount_map_castSucc, invCount_map_castSucc_last, hcardS']
    push_cast
    rw [← zpow_add₀ hq]
    congr 1; ring

private theorem sum_invCount_filter_mem_last {K : Type*} [Field K] (q : K) (n k : ℕ) :
    ∑ S ∈ (powersetCard (k + 1) (univ : Finset (Fin (n + 1)))).filter
        (fun S ↦ Fin.last n ∈ S),
      q ^ (2 * (invCount S (univ \ S) : ℤ)) =
      ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
        q ^ (2 * (invCount S (univ \ S) : ℤ)) := by
  refine sum_bij' (fun S _ ↦ S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
    (fun S _ ↦ S.map Fin.castSuccEmb ∪ {Fin.last n}) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS ⊢
    set S' := S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    have hc := congrArg Finset.card (map_castSucc_preimage_union_last hS.right)
    rw [card_union_of_disjoint (disjoint_map_castSucc_last S'), card_map, card_singleton] at hc
    omega
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS ⊢
    refine ⟨?_, mem_union_right _ (mem_singleton_self _)⟩
    rw [card_union_of_disjoint (disjoint_map_castSucc_last S), card_map, card_singleton, hS]
  · intro S hS
    simp only [mem_filter] at hS
    exact map_castSucc_preimage_union_last hS.right
  · intro S _
    ext a
    simp only [mem_preimage, mem_union, mem_map, mem_singleton, Fin.castSuccEmb_apply]
    constructor
    · rintro (⟨b, hb, hba⟩ | hlast)
      · exact Fin.castSucc_injective _ hba ▸ hb
      · exact absurd hlast (Fin.castSucc_lt_last a).ne
    · intro ha; exact Or.inl ⟨a, ha, rfl⟩
  · intro S hS
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hS
    set S' := S.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    have hS_eq : S = S'.map Fin.castSuccEmb ∪ {Fin.last n} :=
      (map_castSucc_preimage_union_last hS.right).symm
    have hc_eq : (univ \ S : Finset (Fin (n + 1))) = (univ \ S').map Fin.castSuccEmb := by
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
    rw [hc_eq, hS_eq, invCount_union_left (disjoint_map_castSucc_last S'),
      invCount_map_castSucc, invCount_last_map_castSucc, add_zero]

/-- **Lemma 3.2.2 (`lem:binom`)**, first identity:
$$\begin{bmatrix} n \\ k \end{bmatrix}_q = q^{-k(n-k)} \sum_{S \subseteq \{1,\dots,n\},\, |S|=k}
q^{2\ell(S, S^c)}.$$ -/
theorem qBinom_eq_sum_invCount {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n k : ℕ) :
    qBinom q (n : ℤ) k =
      q ^ (-(k * (n - k) : ℤ)) *
        ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
          q ^ (2 * (invCount S (univ \ S) : ℤ)) := by
  rw [qBinom_natCast_of_ne_zero hq]
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [quantumBinomial_zero_succ,
        powersetCard_univ_eq_empty_of_lt (Nat.zero_lt_succ k), sum_empty, mul_zero]
  | succ n ih =>
    cases k with
    | zero => simp [powersetCard_zero]
    | succ k =>
      by_cases hkn : k ≤ n
      · rw [quantumBinomial_succ_succ' q,
          ← sum_filter_add_sum_filter_not (powersetCard (k + 1) (univ : Finset (Fin (n + 1))))
            (fun S ↦ Fin.last n ∈ S),
          sum_invCount_filter_notMem_last hq n (k + 1),
          sum_invCount_filter_mem_last q n k, mul_add, ih k, ih (k + 1)]
        by_cases hklt : k < n
        · have hinv : q⁻¹ ^ (n - k) = q ^ (-((n - k : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_natCast, inv_pow]
          have hpow : q ^ (k + 1) = q ^ ((k + 1 : ℕ) : ℤ) := (zpow_natCast q _).symm
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hq, hinv,
            ← zpow_add₀ hq, hpow, ← zpow_add₀ hq]
          congr 1
          · congr 1
            have hkn' : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Nat.cast_sub hkn
            have heq : (-(↑(k + 1) * (↑(n + 1) - ↑(k + 1))) : ℤ) =
                -↑(n - k) + -(↑k * (↑n - ↑k)) := by rw [hkn']; push_cast; ring
            rw [heq]
          · congr 1
            have heq : (-(↑(k + 1) * (↑(n + 1) - ↑(k + 1))) + 2 * ↑(k + 1) : ℤ) =
                ↑(k + 1) + -(↑(k + 1) * (↑n - ↑(k + 1))) := by push_cast; ring
            rw [heq]
        · have hkeq : k = n := by omega
          subst hkeq
          rw [powersetCard_univ_eq_empty_of_lt (Nat.lt_succ_self k)]
          simp
      · rw [quantumBinomial_eq_zero_of_lt q (Nat.succ_lt_succ (Nat.lt_of_not_ge hkn)),
          powersetCard_univ_eq_empty_of_lt (Nat.succ_lt_succ (Nat.lt_of_not_ge hkn)),
          sum_empty, mul_zero]

/-- **Lemma 3.2.2 (`lem:binom`)**, second identity (obtained by `q ↦ q⁻¹`). -/
theorem qBinom_eq_sum_invCount_neg {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (n k : ℕ) :
    qBinom q (n : ℤ) k =
      q ^ ((k : ℤ) * ((n : ℤ) - k)) *
        ∑ S ∈ powersetCard k (univ : Finset (Fin n)),
          q ^ (-(2 * (invCount S (univ \ S) : ℤ))) := by
  have h := qBinom_eq_sum_invCount (inv_ne_zero hq) n k
  rw [qBinom_inv] at h
  rw [h]
  congr 1
  · rw [inv_zpow', neg_neg]
  · refine sum_congr rfl fun S _ ↦ ?_
    rw [inv_zpow']

/-- Generalization of `qBinom_eq_sum_invCount` to an arbitrary finite subset `U ⊆ Fin n`. -/
theorem qBinom_eq_sum_invCount_subset {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {n : ℕ} (U : Finset (Fin n)) (k : ℕ) :
    qBinom q (U.card : ℤ) k =
      q ^ (-(k * (U.card - k) : ℤ)) *
        ∑ S ∈ powersetCard k U, q ^ (2 * (invCount S (U \ S) : ℤ)) := by
  rw [qBinom_eq_sum_invCount hq U.card k]
  congr 1
  let e : Fin U.card ≃o U := U.orderIsoOfFin rfl
  let emb : Fin U.card ↪ Fin n := ⟨fun i ↦ (e i).val, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  have hemb_lt : ∀ i j : Fin U.card, emb i < emb j ↔ i < j := fun i j ↦ e.lt_iff_lt
  have hemb_symm : ∀ (x : Fin n) (hx : x ∈ U), emb (e.symm ⟨x, hx⟩) = x := fun x hx ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  refine sum_bij' (fun A _ ↦ A.map emb)
    (fun S _ ↦ S.preimage emb emb.injective.injOn) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    rw [mem_powersetCard] at hA ⊢
    refine ⟨?_, by rw [card_map]; exact hA.right⟩
    intro x hx; rcases mem_map.mp hx with ⟨i, _, rfl⟩; exact (e i).property
  · intro S hS
    rw [mem_powersetCard] at hS ⊢
    refine ⟨subset_univ _, ?_⟩
    have himg : (S.preimage emb emb.injective.injOn).map emb = S := by
      ext x
      simp only [mem_map, mem_preimage]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        exact ⟨e.symm ⟨x, hS.left hx⟩, by rwa [hemb_symm], hemb_symm x (hS.left hx)⟩
    have hc := congrArg Finset.card himg; rw [card_map] at hc; exact hc.trans hS.right
  · intro A _; ext i; simp
  · intro S hS
    rw [mem_powersetCard] at hS
    ext x
    simp only [mem_map, mem_preimage]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hx
      exact ⟨e.symm ⟨x, hS.left hx⟩, by rwa [hemb_symm], hemb_symm x (hS.left hx)⟩
  · intro A _
    have hcomp : U \ A.map emb = (univ \ A).map emb := by
      ext x
      simp only [mem_sdiff, mem_map, mem_univ, true_and]
      constructor
      · rintro ⟨hxU, hxA⟩
        refine ⟨e.symm ⟨x, hxU⟩, ?_, hemb_symm x hxU⟩
        intro hmem; exact hxA ⟨e.symm ⟨x, hxU⟩, hmem, hemb_symm x hxU⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨(e i).property, ?_⟩
        rintro ⟨j, hj, hji⟩; exact hi (emb.injective hji ▸ hj)
    rw [hcomp, invCount_map_orderEmb emb hemb_lt]

/-- Second identity of `lem:binom` for an arbitrary subset `U ⊆ Fin n`. -/
theorem qBinom_eq_sum_invCount_neg_subset {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {n : ℕ} (U : Finset (Fin n)) (k : ℕ) :
    qBinom q (U.card : ℤ) k =
      q ^ ((k : ℤ) * ((U.card : ℤ) - k)) *
        ∑ S ∈ powersetCard k U, q ^ (-(2 * (invCount S (U \ S) : ℤ))) := by
  have h := qBinom_eq_sum_invCount_subset (inv_ne_zero hq) U k
  rw [qBinom_inv] at h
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
      ((e ⟨i.val, by omega⟩).val ∈ S ∧ (e ⟨i.val + 1, by omega⟩).val ∈ T) ∨
      ((e ⟨i.val, by omega⟩).val ∈ T ∧ (e ⟨i.val + 1, by omega⟩).val ∈ S) := by
    by_contra hall
    push Not at hall
    have hconst : ∀ k : ℕ, (hk : k < m) →
        ((e ⟨k, hk⟩).val ∈ S ↔ (e ⟨0, by omega⟩).val ∈ S) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hi := hall ⟨k, by omega⟩
        have hmem0 : (e ⟨k, by omega⟩).val ∈ S ∪ T := (e ⟨k, by omega⟩).property
        have hmem1 : (e ⟨k + 1, hk⟩).val ∈ S ∪ T := (e ⟨k + 1, hk⟩).property
        rw [mem_union] at hmem0 hmem1
        rw [← ih (by omega)]
        constructor
        · intro h1
          rcases hmem0 with h0S | h0T
          · exact h0S
          · exact absurd h1 (hi.right h0T)
        · intro h0
          rcases hmem1 with h1S | h1T
          · exact h1S
          · exact absurd h1T (hi.left h0)
    rcases hS with ⟨s0, hs0⟩
    rcases hT with ⟨t0, ht0⟩
    let is := e.symm ⟨s0, mem_union_left T hs0⟩
    let it := e.symm ⟨t0, mem_union_right S ht0⟩
    have hs_mem : (e ⟨is.val, is.isLt⟩).val ∈ S := by
      have : (⟨is.val, is.isLt⟩ : Fin m) = is := rfl
      rw [this]; simpa [is] using hs0
    have ht_mem : (e ⟨it.val, it.isLt⟩).val ∈ S :=
      (hconst it.val it.isLt).mpr ((hconst is.val is.isLt).mp hs_mem)
    have ht_eq : (e ⟨it.val, it.isLt⟩).val = t0 := by
      have : (⟨it.val, it.isLt⟩ : Fin m) = it := rfl
      rw [this]; simp [it]
    rw [ht_eq] at ht_mem
    exact Finset.disjoint_left.mp hdisj ht_mem ht0
  obtain ⟨i, h⟩ := hex
  have hlt : (e ⟨i.val, by omega⟩).val < (e ⟨i.val + 1, by omega⟩).val :=
    e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val))
  have hno : ∀ x ∈ S ∪ T,
      ¬((e ⟨i.val, by omega⟩).val < x ∧ x < (e ⟨i.val + 1, by omega⟩).val) := by
    intro x hx ⟨hlt1, hlt2⟩
    set j := e.symm ⟨x, hx⟩
    have h1 : (⟨i.val, by omega⟩ : Fin m) < j := by
      rw [← e.lt_iff_lt]
      simp only [j, OrderIso.apply_symm_apply]
      exact Subtype.mk_lt_mk.mpr hlt1
    have h2 : j < (⟨i.val + 1, by omega⟩ : Fin m) := by
      rw [← e.lt_iff_lt]
      simp only [j, OrderIso.apply_symm_apply]
      exact Subtype.mk_lt_mk.mpr hlt2
    have h1' : i.val < j.val := h1
    have h2' : j.val < i.val + 1 := h2
    omega
  rcases h with ⟨hs, ht⟩ | ⟨ht, hs⟩
  · exact ⟨_, hs, _, ht, Or.inl ⟨hlt, hno⟩⟩
  · exact ⟨_, hs, _, ht, Or.inr ⟨hlt, hno⟩⟩

private lemma invCount_singleton_erase_eq_sub {n : ℕ} (S : Finset (Fin n)) (r : Fin n)
    (hr : r ∈ S) :
    invCount {r} (S.erase r) = S.card - 1 - ((S.orderIsoOfFin rfl).symm ⟨r, hr⟩).val := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  let ir : Fin S.card := e.symm ⟨r, hr⟩
  rw [invCount_singleton_left]
  have hbij : ((S.erase r).filter fun j ↦ r < j).card =
      (univ.filter fun i : Fin S.card ↦ ir < i).card := by
    refine card_bij (fun x hx ↦ e.symm ⟨x, mem_of_mem_erase (mem_filter.mp hx).left⟩) ?_ ?_ ?_
    · intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [← e.lt_iff_lt]
      simpa [ir] using hx.right
    · intro x₁ hx₁ x₂ hx₂ heq
      have h' := congrArg (fun a ↦ (e a).val) heq
      simpa using h'
    · intro i hi
      rw [mem_filter] at hi
      have hlt : r < (e i).val := by
        have h' : (⟨r, hr⟩ : S) < e i := by simpa [ir] using e.lt_iff_lt.mpr hi.right
        exact Subtype.mk_lt_mk.mp h'
      refine ⟨(e i).val, mem_filter.mpr ⟨mem_erase.mpr ⟨hlt.ne', (e i).property⟩, hlt⟩, ?_⟩
      simp
  rw [hbij]
  have hbi : (univ.filter fun i : Fin S.card ↦ ir < i).card =
      (range (S.card - 1 - ir.val)).card := by
    refine card_bij (fun i _ ↦ i.val - ir.val - 1) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi; rw [mem_range]
      have hlt : ir.val < i.val := hi.right; have hi2 := i.isLt; omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [mem_filter] at hi₁ hi₂
      have h1 : ir.val < i₁.val := hi₁.right; have h2 : ir.val < i₂.val := hi₂.right
      exact Fin.ext (by omega)
    · intro k hk
      rw [mem_range] at hk
      have hir : ir.val < S.card := ir.isLt
      refine ⟨⟨ir.val + 1 + k, by omega⟩, ?_, ?_⟩
      · rw [mem_filter]
        exact ⟨mem_univ _,
          Fin.mk_lt_mk.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))⟩
      · dsimp only; omega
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

private theorem invCount_sdiff_sub_erase {n : ℕ} (S T : Finset (Fin n)) {r : Fin n}
    (hr : r ∈ S \ T) :
    (invCount {r} T : ℤ) - invCount {r} (S.erase r) =
      (invCount {r} (T \ S) : ℤ) - invCount {r} ((S \ T).erase r) := by
  have hT_split : T = (T \ S) ∪ (S ∩ T) := by
    ext x; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  have hT_disj : Disjoint (T \ S) (S ∩ T) :=
    disjoint_sdiff_self_left.mono_right inter_subset_left
  have hS_split : S.erase r = ((S \ T).erase r) ∪ (S ∩ T) := by
    ext x
    simp only [mem_erase, mem_union, mem_sdiff, mem_inter]
    have hrnotT : r ∉ T := (mem_sdiff.mp hr).right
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

private theorem commutator_subset_sum_empty_left {K : Type*} [Field K] {q : K}
    (hq : q - q⁻¹ ≠ 0) {n : ℕ} (B : Finset (Fin n)) :
    -(∑ r ∈ B, q ^ (2 * ((invCount {r} (B.erase r) : ℤ) + 1))) =
      q ^ ((B.card : ℤ) + 1) * quantumInteger q (-(B.card : ℤ)) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  rw [quantumInteger_neg, mul_neg, neg_inj]
  let e : Fin B.card ≃o B := B.orderIsoOfFin rfl
  have hsum : ∑ r ∈ B, q ^ (2 * ((invCount {r} (B.erase r) : ℤ) + 1)) =
      ∑ j : Fin B.card, q ^ (2 * ((B.card - 1 - j.val : ℕ) : ℤ) + 2) := by
    refine sum_bij' (fun r hr ↦ e.symm ⟨r, hr⟩) (fun j _ ↦ (e j).val)
      (fun _ _ ↦ mem_univ _) (fun j _ ↦ (e j).property)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) ?_
    intro r hr
    rw [invCount_singleton_erase_eq_sub B r hr]
    congr 1
  rw [hsum, quantumInteger_natCast_eq_sum hq, mul_sum,
    Fin.sum_univ_eq_sum_range (fun j ↦ q ^ (2 * ((B.card - 1 - j : ℕ) : ℤ) + 2))]
  rw [← sum_range_reflect (fun j ↦ q ^ (2 * ((B.card - 1 - j : ℕ) : ℤ) + 2)) B.card]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  rw [← zpow_add₀ hq0]
  congr 1
  have h1 : B.card - 1 - (B.card - 1 - j) = j := by omega
  rw [h1]; ring

private theorem commutator_subset_sum_empty_right {K : Type*} [Field K] {q : K}
    (hq : q - q⁻¹ ≠ 0) {n : ℕ} (A : Finset (Fin n)) :
    ∑ r ∈ A, q ^ (2 * -(invCount {r} (A.erase r) : ℤ)) =
      q ^ (-(A.card : ℤ) + 1) * quantumInteger q (A.card : ℤ) := by
  have hq0 : q ≠ 0 := ne_zero_of_sub_inv_ne_zero hq
  let e : Fin A.card ≃o A := A.orderIsoOfFin rfl
  have hsum : ∑ r ∈ A, q ^ (2 * -(invCount {r} (A.erase r) : ℤ)) =
      ∑ j : Fin A.card, q ^ (-(2 * ((A.card - 1 - j.val : ℕ) : ℤ))) := by
    refine sum_bij' (fun r hr ↦ e.symm ⟨r, hr⟩) (fun j _ ↦ (e j).val)
      (fun _ _ ↦ mem_univ _) (fun j _ ↦ (e j).property)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) ?_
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

private theorem invCount_singleton_of_adj_mem {n : ℕ} {U : Finset (Fin n)} {u v : Fin n}
    (hv : v ∈ U) (huv : u < v) (hno : ∀ x ∈ U, ¬(u < x ∧ x < v)) :
    invCount {u} U = invCount {v} (U.erase v) + 1 := by
  rw [invCount_singleton_left, invCount_singleton_left]
  have hfil : U.filter (fun j ↦ u < j) =
      insert v ((U.erase v).filter (fun j ↦ v < j)) := by
    ext x; simp only [mem_filter, mem_insert, mem_erase]
    constructor
    · rintro ⟨hxU, hxu⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · right; refine ⟨⟨hxv, hxU⟩, ?_⟩
        rcases lt_or_gt_of_ne hxv with hlt | hgt
        · exact absurd ⟨hxu, hlt⟩ (hno x hxU)
        · exact hgt
    · rintro (rfl | ⟨⟨_, hxU⟩, hxv⟩)
      · exact ⟨hv, huv⟩
      · exact ⟨hxU, lt_trans huv hxv⟩
  rw [hfil, card_insert_of_notMem]
  simp only [mem_filter, mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true]

private theorem invCount_singleton_of_adj_notMem {n : ℕ} {U : Finset (Fin n)} {u v : Fin n}
    (hv : v ∉ U) (huv : u < v) (hno : ∀ x ∈ U, ¬(u < x ∧ x < v)) :
    invCount {u} (U.erase u) = invCount {v} U := by
  rw [invCount_singleton_left, invCount_singleton_left]
  congr 1; ext x; simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨_, hxU⟩, hxu⟩
    refine ⟨hxU, ?_⟩
    have hne : x ≠ v := fun heq ↦ hv (heq ▸ hxU)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd ⟨hxu, hlt⟩ (hno x hxU)
    · exact hgt
  · rintro ⟨hxU, hxv⟩
    exact ⟨⟨(lt_trans huv hxv).ne', hxU⟩, lt_trans huv hxv⟩

private theorem commutator_subset_sum_erase_adj {K : Type*} [Field K] (q : K) {n : ℕ}
    {A B : Finset (Fin n)} (hAB : Disjoint A B) {s t : Fin n} (hs : s ∈ A) (ht : t ∈ B)
    (hadj : (s < t ∧ ∀ x ∈ A ∪ B, ¬(s < x ∧ x < t)) ∨
      (t < s ∧ ∀ x ∈ A ∪ B, ¬(t < x ∧ x < s))) :
    (∑ r ∈ A, q ^ (2 * ((invCount {r} B : ℤ) - invCount {r} (A.erase r)))) -
    (∑ r ∈ B, q ^ (2 * (-(invCount {r} A : ℤ) + invCount {r} (B.erase r) + 1))) =
    (∑ r ∈ A.erase s,
      q ^ (2 * ((invCount {r} (B.erase t) : ℤ) - invCount {r} ((A.erase s).erase r)))) -
    (∑ r ∈ B.erase t,
      q ^ (2 * (-(invCount {r} (A.erase s) : ℤ) + invCount {r} ((B.erase t).erase r) + 1))) := by
  have hs_t_cancel : (invCount {s} B : ℤ) - invCount {s} (A.erase s) =
      -(invCount {t} A : ℤ) + invCount {t} (B.erase t) + 1 := by
    rcases hadj with ⟨hst, hno⟩ | ⟨hts, hno⟩
    · have h1 := invCount_singleton_of_adj_mem ht hst (fun x hx ↦ hno x (mem_union_right A hx))
      have h2 := invCount_singleton_of_adj_notMem (Finset.disjoint_right.mp hAB ht) hst
        (fun x hx ↦ hno x (mem_union_left B hx))
      omega
    · have h1 := invCount_singleton_of_adj_notMem (Finset.disjoint_left.mp hAB hs) hts
        (fun x hx ↦ hno x (mem_union_right A hx))
      have h2 := invCount_singleton_of_adj_mem hs hts (fun x hx ↦ hno x (mem_union_left B hx))
      omega
  have hlt_iff_of : ∀ r ∈ A ∪ B, r ≠ s → r ≠ t → (r < s ↔ r < t) := by
    intro r hr hrs hrt
    rcases hadj with ⟨hst, hno⟩ | ⟨hts, hno⟩
    · refine ⟨fun h ↦ lt_trans h hst, fun h ↦ ?_⟩
      rcases lt_or_gt_of_ne hrs with hlt | hgt
      · exact hlt
      · exact absurd ⟨hgt, h⟩ (hno r hr)
    · refine ⟨fun h ↦ ?_, fun h ↦ lt_trans h hts⟩
      rcases lt_or_gt_of_ne hrt with hlt | hgt
      · exact hlt
      · exact absurd ⟨hgt, h⟩ (hno r hr)
  have hA'_eq : ∑ r ∈ A.erase s, q ^ (2 * ((invCount {r} B : ℤ) - invCount {r} (A.erase r))) =
      ∑ r ∈ A.erase s,
        q ^ (2 * ((invCount {r} (B.erase t) : ℤ) - invCount {r} ((A.erase s).erase r))) := by
    refine sum_congr rfl fun r hr ↦ ?_
    congr 2
    have hrs : r ≠ s := (mem_erase.mp hr).left
    have hrA : r ∈ A := (mem_erase.mp hr).right
    have hrt : r ≠ t := fun heq ↦ Finset.disjoint_left.mp hAB hrA (heq ▸ ht)
    have hlt := hlt_iff_of r (mem_union_left B hrA) hrs hrt
    rw [invCount_singleton_erase_step (r := r) ht,
      invCount_singleton_erase_step (r := r) (mem_erase.mpr ⟨hrs.symm, hs⟩),
      Finset.erase_right_comm]
    simp only [hlt]; push_cast; ring
  have hB'_eq :
      ∑ r ∈ B.erase t, q ^ (2 * (-(invCount {r} A : ℤ) + invCount {r} (B.erase r) + 1)) =
      ∑ r ∈ B.erase t,
        q ^ (2 * (-(invCount {r} (A.erase s) : ℤ) + invCount {r} ((B.erase t).erase r) + 1)) := by
    refine sum_congr rfl fun r hr ↦ ?_
    congr 2
    have hrt : r ≠ t := (mem_erase.mp hr).left
    have hrB : r ∈ B := (mem_erase.mp hr).right
    have hrs : r ≠ s := fun heq ↦ Finset.disjoint_right.mp hAB hrB (heq ▸ hs)
    have hlt := hlt_iff_of r (mem_union_right A hrB) hrs hrt
    rw [invCount_singleton_erase_step (r := r) hs,
      invCount_singleton_erase_step (r := r) (mem_erase.mpr ⟨hrt.symm, ht⟩),
      Finset.erase_right_comm]
    simp only [hlt]; push_cast; ring
  rw [← add_sum_erase _ _ hs, ← add_sum_erase _ _ ht, hA'_eq, hB'_eq, hs_t_cancel]
  ring

private theorem commutator_subset_sum_disjoint_aux {K : Type*} [Field K] {q : K}
    (hq : q - q⁻¹ ≠ 0) {n : ℕ} (A B : Finset (Fin n)) (hAB : Disjoint A B) :
    (∑ r ∈ A, q ^ (2 * ((invCount {r} B : ℤ) - invCount {r} (A.erase r)))) -
    (∑ r ∈ B, q ^ (2 * (-(invCount {r} A : ℤ) + invCount {r} (B.erase r) + 1))) =
      q ^ ((B.card : ℤ) - A.card + 1) * quantumInteger q ((A.card : ℤ) - B.card) := by
  induction hn : min A.card B.card generalizing A B with
  | zero =>
    rcases Nat.min_eq_zero_iff.mp hn with hA | hB
    · rw [card_eq_zero.mp hA]
      simp only [sum_empty, zero_sub, card_empty, Nat.cast_zero, sub_zero,
        invCount_empty_right, neg_zero, zero_add]
      exact commutator_subset_sum_empty_left hq B
    · rw [card_eq_zero.mp hB]
      simp only [sum_empty, sub_zero, card_empty, Nat.cast_zero, zero_sub, invCount_empty_right]
      exact commutator_subset_sum_empty_right hq A
  | succ m ih =>
    have hA_ne : A.Nonempty := card_pos.mp (by omega)
    have hB_ne : B.Nonempty := card_pos.mp (by omega)
    rcases exists_adjacent_pair hAB hA_ne hB_ne with ⟨s, hs, t, ht, hadj⟩
    rw [commutator_subset_sum_erase_adj q hAB hs ht hadj]
    have hdisj' : Disjoint (A.erase s) (B.erase t) :=
      hAB.mono (erase_subset _ _) (erase_subset _ _)
    have hmin' : min (A.erase s).card (B.erase t).card = m := by
      rw [card_erase_of_mem hs, card_erase_of_mem ht]; omega
    have hih := ih (A.erase s) (B.erase t) hdisj' hmin'
    have hcardA : ((A.erase s).card : ℤ) = (A.card : ℤ) - 1 := by
      rw [card_erase_of_mem hs, Nat.cast_sub (Finset.one_le_card.mpr hA_ne), Nat.cast_one]
    have hcardB : ((B.erase t).card : ℤ) = (B.card : ℤ) - 1 := by
      rw [card_erase_of_mem ht, Nat.cast_sub (Finset.one_le_card.mpr hB_ne), Nat.cast_one]
    rw [hcardA, hcardB, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hih
    exact hih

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
  have hAB : Disjoint (S \ T) (T \ S) :=
    disjoint_sdiff_self_left.mono_right sdiff_subset
  have hspec := commutator_subset_sum_disjoint_aux hq (S \ T) (T \ S) hAB
  have hcard : ((T \ S).card : ℤ) - (S \ T).card = (T.card : ℤ) - S.card := by
    have h1 : (S \ T).card + (S ∩ T).card = S.card := card_sdiff_add_card_inter S T
    have h2 : (T \ S).card + (T ∩ S).card = T.card := card_sdiff_add_card_inter T S
    rw [inter_comm] at h2; omega
  have hcard' : ((S \ T).card : ℤ) - (T \ S).card = (S.card : ℤ) - T.card := by omega
  rw [hcard, hcard'] at hspec
  rw [← hspec]
  congr 1
  · refine sum_congr rfl fun r hr ↦ ?_
    rw [invCount_sdiff_sub_erase S T hr]
  · refine sum_congr rfl fun r hr ↦ ?_
    congr 2
    have h := invCount_sdiff_sub_erase T S hr
    omega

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

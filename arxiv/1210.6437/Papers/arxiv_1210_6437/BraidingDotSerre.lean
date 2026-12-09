/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingRepCat

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Integer Identities and Serre Relations in $\dot{U}^n(\mathfrak{gl}_m)$

Formalizes the quantum integer / $q$-binomial identities, weight reflections `swapWeight`,
and divided-power and generalized Serre relations (`dotTrunc_serre_E_gen`) in
`DotUqGlTrunc K q m n` used in §6.1 of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`).
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Quantum Integer and $q$-Binomial Identities -/

section QuantumIdentities

variable {K : Type u} [Field K] {q : K}

theorem quantumInteger_sq_sub_one (hq : IsGenericQuantumParameter q) (a : ℤ) :
    quantumInteger q a ^ 2 - 1 = quantumInteger q (a - 1) * quantumInteger q (a + 1) := by
  have h := quantumInteger_sub q a (a - 1)
  rw [show a - (a - 1) = 1 by ring, show a - 1 + 1 = a by ring,
    quantumInteger_one hq.sub_inv_ne_zero] at h
  linear_combination -h

theorem quantumInteger_mul_q_sub_pred (hq : IsGenericQuantumParameter q) (r : ℤ) :
    q * quantumInteger q r - quantumInteger q (r - 1) = q ^ r := by
  have h := quantumInteger_add q r (-1)
  rw [show r + (-1) = r - 1 by ring, quantumInteger_neg, quantumInteger_one hq.sub_inv_ne_zero,
    neg_neg, zpow_one] at h
  linear_combination -h

theorem quantumInteger_sub_q_inv_succ (hq : IsGenericQuantumParameter q) (r : ℤ) :
    quantumInteger q r - q⁻¹ * quantumInteger q (r + 1) = -(q ^ (-(r + 1))) := by
  have h := quantumInteger_add q (-1) (r + 1)
  rw [show (-1 : ℤ) + (r + 1) = r by ring, quantumInteger_neg,
    quantumInteger_one hq.sub_inv_ne_zero, zpow_neg_one] at h
  linear_combination h

/-- The $q$-binomial product identity:
$\prod_{j=0}^{c-1} (1 - x q^{2j}) = \sum_{t=0}^c (-1)^t x^t q^{(c-1)t} \begin{bmatrix} c \\ t
\end{bmatrix}_q$. -/
private theorem qBinom_prod_identity (hq : IsGenericQuantumParameter q) (x : K) (c : ℕ) :
    ∏ j ∈ range c, (1 - x * q ^ (2 * (j : ℤ))) =
      ∑ t ∈ range (c + 1),
        (-1 : K) ^ t * x ^ t * q ^ (((c : ℤ) - 1) * (t : ℤ)) * qBinom q (c : ℤ) t := by
  have h0 : q ≠ 0 := hq.ne_zero
  induction c with
  | zero => simp
  | succ c ih =>
    rw [prod_range_succ, ih, mul_sub, mul_one, Finset.sum_mul]
    conv_rhs => rw [sum_range_succ']
    simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zpow_zero, qBinom_zero_right]
    have hsplit :
        ∑ t ∈ range (c + 1),
          (-1 : K) ^ (t + 1) * x ^ (t + 1) *
            q ^ ((((c + 1 : ℕ) : ℤ) - 1) * ((t + 1 : ℕ) : ℤ)) *
            qBinom q ((c + 1 : ℕ) : ℤ) (t + 1) =
        ∑ t ∈ range (c + 1),
          ((-1 : K) ^ (t + 1) * x ^ (t + 1) * q ^ (((c : ℤ) - 1) * ((t + 1 : ℕ) : ℤ)) *
              qBinom q (c : ℤ) (t + 1) -
            ((-1 : K) ^ t * x ^ t * q ^ (((c : ℤ) - 1) * (t : ℤ)) * qBinom q (c : ℤ) t) *
              (x * q ^ (2 * (c : ℤ)))) := by
      refine sum_congr rfl fun t _ ↦ ?_
      rw [show ((c + 1 : ℕ) : ℤ) = (c : ℤ) + 1 by push_cast; ring, qBinom_add_one_succ' hq, mul_add]
      have he1 : q ^ (((c : ℤ) + 1 - 1) * ((t + 1 : ℕ) : ℤ)) * q ^ (-((t : ℤ) + 1)) =
          q ^ (((c : ℤ) - 1) * ((t + 1 : ℕ) : ℤ)) := by
        rw [← zpow_add₀ h0]; congr 1; push_cast; ring
      have he2 : q ^ (((c : ℤ) + 1 - 1) * ((t + 1 : ℕ) : ℤ)) * q ^ ((c : ℤ) - (t : ℤ)) =
          q ^ (((c : ℤ) - 1) * (t : ℤ)) * q ^ (2 * (c : ℤ)) := by
        rw [← zpow_add₀ h0, ← zpow_add₀ h0]; congr 1; push_cast; ring
      have hp1 : (-1 : K) ^ (t + 1) = -((-1 : K) ^ t) := by rw [pow_succ]; ring
      have hx1 : x ^ (t + 1) = x ^ t * x := pow_succ x t
      calc
        (-1 : K) ^ (t + 1) * x ^ (t + 1) * q ^ (((c : ℤ) + 1 - 1) * ((t + 1 : ℕ) : ℤ)) *
            (q ^ (-((t : ℤ) + 1)) * qBinom q (c : ℤ) (t + 1)) +
          (-1 : K) ^ (t + 1) * x ^ (t + 1) * q ^ (((c : ℤ) + 1 - 1) * ((t + 1 : ℕ) : ℤ)) *
            (q ^ ((c : ℤ) - (t : ℤ)) * qBinom q (c : ℤ) t)
            = (-1 : K) ^ (t + 1) * x ^ (t + 1) *
                (q ^ (((c : ℤ) + 1 - 1) * ((t + 1 : ℕ) : ℤ)) * q ^ (-((t : ℤ) + 1))) *
                qBinom q (c : ℤ) (t + 1) +
              (-1 : K) ^ (t + 1) * x ^ (t + 1) *
                (q ^ (((c : ℤ) + 1 - 1) * ((t + 1 : ℕ) : ℤ)) * q ^ ((c : ℤ) - (t : ℤ))) *
                qBinom q (c : ℤ) t := by ring
        _ = (-1 : K) ^ (t + 1) * x ^ (t + 1) * q ^ (((c : ℤ) - 1) * ((t + 1 : ℕ) : ℤ)) *
              qBinom q (c : ℤ) (t + 1) -
            ((-1 : K) ^ t * x ^ t * q ^ (((c : ℤ) - 1) * (t : ℤ)) * qBinom q (c : ℤ) t) *
              (x * q ^ (2 * (c : ℤ))) := by
          rw [he1, he2, hp1, hx1]; ring
    rw [hsplit, Finset.sum_sub_distrib]
    have hshift :
        (∑ t ∈ range (c + 1),
          (-1 : K) ^ (t + 1) * x ^ (t + 1) * q ^ (((c : ℤ) - 1) * ((t + 1 : ℕ) : ℤ)) *
            qBinom q (c : ℤ) (t + 1)) + 1 =
        ∑ t ∈ range (c + 1),
          (-1 : K) ^ t * x ^ t * q ^ (((c : ℤ) - 1) * (t : ℤ)) * qBinom q (c : ℤ) t := by
      have hlast : qBinom q (c : ℤ) (c + 1) = 0 := qBinom_eq_zero_of_nat_lt hq (Nat.lt_succ_self c)
      rw [sum_range_succ, hlast, mul_zero, add_zero]
      conv_rhs => rw [sum_range_succ']
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zpow_zero, qBinom_zero_right]
    linear_combination -hshift

/-- Alternating $q$-binomial sum used in Lemma 6.1.1 (`le:singlesum`):
$\sum_{t=0}^c (-1)^t q^{(c-1)t} \begin{bmatrix} c \\ t \end{bmatrix}_q = \delta_{c,0}$. -/
theorem qBinom_alt_sum (hq : IsGenericQuantumParameter q) (c : ℕ) :
    ∑ t ∈ range (c + 1),
      (-1 : K) ^ t * q ^ (((c : ℤ) - 1) * (t : ℤ)) * qBinom q (c : ℤ) t =
      if c = 0 then 1 else 0 := by
  have h := qBinom_prod_identity hq (1 : K) c
  simp only [one_pow, mul_one, one_mul] at h
  rw [← h]
  cases c with
  | zero => simp
  | succ c =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, prod_range_succ']
    simp

end QuantumIdentities

/-! ### 2. Weight Reflections and $\dot{U}^n(\mathfrak{gl}_m)$ Relations -/

section DotTruncRelations

variable {K : Type u} [Field K] {q : K}

/-- Simple reflection $s_i(\underline{k})$ swapping coordinates $i$ and $i+1$ of
$\underline{k} \in \mathbb{Z}^m$. -/
@[expose] def swapWeight {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) : GlWeight m :=
  fun j ↦
    if (j : ℕ) = i.val then k ⟨i.val + 1, by omega⟩
    else if (j : ℕ) = i.val + 1 then k ⟨i.val, by omega⟩
    else k j

theorem swapWeight_apply_left {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    swapWeight i k ⟨i.val, by omega⟩ = k ⟨i.val + 1, by omega⟩ := by
  simp [swapWeight]

theorem swapWeight_apply_right {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    swapWeight i k ⟨i.val + 1, by omega⟩ = k ⟨i.val, by omega⟩ := by
  simp [swapWeight]

theorem swapWeight_apply_other {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (j : Fin m)
    (hj0 : (j : ℕ) ≠ i.val) (hj1 : (j : ℕ) ≠ i.val + 1) :
    swapWeight i k j = k j := by
  simp [swapWeight, hj0, hj1]

theorem swapWeight_involutive {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    swapWeight i (swapWeight i k) = k := by
  ext j
  by_cases h0 : (j : ℕ) = i.val
  · simp only [swapWeight, h0, ↓reduceIte, show ¬ (i.val + 1 = i.val) by omega]
    congr 1; exact Fin.ext h0.symm
  · by_cases h1 : (j : ℕ) = i.val + 1
    · simp only [swapWeight, h1, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]
      congr 1; exact Fin.ext h1.symm
    · simp [swapWeight, h0, h1]

theorem isNBounded_swapWeight {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    IsNBounded n (swapWeight i k) ↔ IsNBounded n k := by
  constructor
  · intro h j
    by_cases h0 : (j : ℕ) = i.val
    · have h' := h ⟨i.val + 1, by omega⟩
      rw [swapWeight_apply_right,
        (Fin.ext h0.symm : (⟨i.val, by omega⟩ : Fin m) = j)] at h'
      exact h'
    · by_cases h1 : (j : ℕ) = i.val + 1
      · have h' := h ⟨i.val, by omega⟩
        rw [swapWeight_apply_left,
          (Fin.ext h1.symm : (⟨i.val + 1, by omega⟩ : Fin m) = j)] at h'
        exact h'
      · have h' := h j
        rwa [swapWeight_apply_other i k j h0 h1] at h'
  · intro h j
    dsimp only [swapWeight]
    split_ifs <;> exact h _

theorem weightSum_swapWeight {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    weightSum (swapWeight i k) = weightSum k := by
  let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
  have hcomp : swapWeight i k = k ∘ σ := by
    ext j
    by_cases h0 : (j : ℕ) = i.val
    · have hj : j = ⟨i.val, by omega⟩ := Fin.ext h0
      rw [hj]; simp [swapWeight, σ]
    · by_cases h1 : (j : ℕ) = i.val + 1
      · have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext h1
        rw [hj]; simp [swapWeight, σ]
      · have hj0 : j ≠ ⟨i.val, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
        have hj1 : j ≠ ⟨i.val + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        simp [swapWeight, h0, h1, σ, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
  dsimp only [weightSum]
  rw [hcomp]
  exact Equiv.sum_comp σ k

theorem weightPairing_swapWeight {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    weightPairing (swapWeight i k) i = -weightPairing k i := by
  simp only [weightPairing, swapWeight_apply_left, swapWeight_apply_right]; ring

theorem weightPairing_swapWeight_adj {m : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    weightPairing (swapWeight j k) i = weightPairing k i + weightPairing k j := by
  simp only [weightPairing, swapWeight]
  rcases hadj with h | h
  · simp only [show ¬ (i.val = j.val) by omega, show ¬ (i.val = j.val + 1) by omega, h, ↓reduceIte]
    rw [show (⟨j.val, by omega⟩ : Fin m) = ⟨i.val + 1, by omega⟩ from Fin.ext h.symm]; ring
  · simp only [h.symm, show ¬ (j.val + 1 = j.val) by omega, show ¬ (j.val + 1 + 1 = j.val) by omega,
      Nat.succ_ne_self (j.val + 1), ↓reduceIte]
    rw [show (⟨j.val + 1, by omega⟩ : Fin m) = ⟨i.val, by omega⟩ from Fin.ext h]; ring

theorem weightPairing_add_simpleRoot {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ) :
    weightPairing (k + r • simpleRoot i) i = weightPairing k i + 2 * (r : ℤ) := by
  simp only [weightPairing, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    simpleRoot, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]; ring

theorem weightPairing_sub_simpleRoot {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ) :
    weightPairing (k - r • simpleRoot i) i = weightPairing k i - 2 * (r : ℤ) := by
  simp only [weightPairing, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    simpleRoot, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]; ring

theorem weightPairing_add_simpleRoot_adj {m : ℕ} (k : GlWeight m) {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    weightPairing (k + 1 • simpleRoot i) j = weightPairing k j - 1 := by
  simp only [weightPairing, Pi.add_apply, one_nsmul, simpleRoot]
  rcases hadj with h | h
  · simp only [h.symm, show ¬ (i.val + 1 = i.val) by omega, show ¬ (i.val + 1 + 1 = i.val) by omega,
      Nat.succ_ne_self (i.val + 1), ↓reduceIte]; ring
  · simp only [show ¬ (j.val = i.val) by omega, show ¬ (j.val = i.val + 1) by omega, h,
      ↓reduceIte]; ring

theorem swapWeight_eq_triple {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {a b c : ℕ}
    (h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i) :
    k + c • simpleRoot i - b • simpleRoot i + a • simpleRoot i = swapWeight i k := by
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    simpleRoot, swapWeight, weightPairing] at h ⊢
  by_cases h0 : (j : ℕ) = i.val
  · simp only [h0, ↓reduceIte]
    rw [show j = ⟨i.val, by omega⟩ from Fin.ext h0]; linarith
  · by_cases h1 : (j : ℕ) = i.val + 1
    · simp only [h1, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]
      rw [show j = ⟨i.val + 1, by omega⟩ from Fin.ext h1]; linarith
    · simp only [h0, h1, ↓reduceIte]; ring

theorem swapWeight_eq_sub_add {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {a b : ℕ}
    (h : -(a : ℤ) + (b : ℤ) = weightPairing k i) :
    k - b • simpleRoot i + a • simpleRoot i = swapWeight i k := by
  have h0 := swapWeight_eq_triple i k (a := a) (b := b) (c := 0) (by simpa using h)
  simpa only [zero_smul, add_zero] using h0

theorem swapWeight_eq_add_sub {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {a b : ℕ}
    (h : -(a : ℤ) + (b : ℤ) = weightPairing k i) :
    k + a • simpleRoot i - b • simpleRoot i = swapWeight i k := by
  rw [← swapWeight_eq_sub_add i k h]; abel

theorem swapWeight_add_simpleRoot_same {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    swapWeight i k - 1 • simpleRoot i = swapWeight i (k + 1 • simpleRoot i) := by
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, one_nsmul, simpleRoot, swapWeight]
  by_cases h0 : (j : ℕ) = i.val
  · simp only [h0, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]; ring
  · by_cases h1 : (j : ℕ) = i.val + 1
    · simp only [h1, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]; ring
    · simp only [h0, h1, ↓reduceIte]; ring

theorem swapWeight_add_simpleRoot_adj {m : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    swapWeight j k + 1 • simpleRoot i + 1 • simpleRoot j = swapWeight j (k + 1 • simpleRoot i) := by
  ext x; simp only [Pi.add_apply, one_nsmul, simpleRoot, swapWeight]
  rcases hadj with h | h
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem swapWeight_braid_add_simpleRoot {m : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    swapWeight i (swapWeight j k) + 1 • simpleRoot j =
      swapWeight i (swapWeight j (k + 1 • simpleRoot i)) := by
  have h1 := swapWeight_add_simpleRoot_adj hadj k
  have h2 := swapWeight_add_simpleRoot_adj hadj.symm (swapWeight j k)
  have h3 := swapWeight_add_simpleRoot_same i (swapWeight j k + 1 • simpleRoot j)
  have hswap : swapWeight j k + 1 • simpleRoot i + 1 • simpleRoot j =
      swapWeight j k + 1 • simpleRoot j + 1 • simpleRoot i := by abel
  rw [← h1, hswap, ← h3, ← h2]
  ext x; simp

theorem swapWeight_eq_sub_add_plus_one {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {A B : ℕ}
    (h : -(A : ℤ) + (B : ℤ) = weightPairing k i + 1) :
    k - B • simpleRoot i + A • simpleRoot i = swapWeight i (k + 1 • simpleRoot i) := by
  rw [← swapWeight_add_simpleRoot_same]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    Nat.cast_one, Pi.one_apply, simpleRoot, swapWeight, weightPairing] at h ⊢
  by_cases hj0 : (j : ℕ) = i.val
  · simp only [hj0, ↓reduceIte]
    rw [show j = ⟨i.val, by omega⟩ from Fin.ext hj0]; linarith
  · by_cases hj1 : (j : ℕ) = i.val + 1
    · simp only [hj1, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]
      rw [show j = ⟨i.val + 1, by omega⟩ from Fin.ext hj1]; linarith
    · simp only [hj0, hj1, ↓reduceIte]; ring

/-- Object $\underline{k}$ in $\dot{U}^n(\mathfrak{gl}_m)$. -/
abbrev dotTruncObj {q : K} (m n : ℕ) (k : GlWeight m) : DotUqGlTrunc K q m n :=
  (toDotSubQuot K q m (IsNBounded n)).obj (DotUqGl.obj k)

/-- Divided-power raising morphism $E_i^{(r)} \mathbf{1}_{\underline{k}}$ in
$\dot{U}^n(\mathfrak{gl}_m)$. -/
@[expose] def dotTruncE {q : K} {m n : ℕ} (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n (k + r • simpleRoot i) :=
  (toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.eDiv i r k)

/-- Divided-power lowering morphism $F_i^{(r)} \mathbf{1}_{\underline{k}}$ in
$\dot{U}^n(\mathfrak{gl}_m)$. -/
@[expose] def dotTruncF {q : K} {m n : ℕ} (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n (k - r • simpleRoot i) :=
  (toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.fDiv i r k)

private theorem toDotTrunc_map_rel {m n : ℕ} {X Y : FreeDotUqGl K m} {f : X ⟶ Y}
    (hf : DotRelPred K q m f) :
    (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map f) = 0 := by
  rw [toLinearQuot_map_eq_zero hf, Functor.map_zero]

private theorem toDotTrunc_eqToHom {m n : ℕ} {X Y : FreeDotUqGl K m} (h : X = Y) :
    (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map (eqToHom h)) =
      eqToHom (congrArg
        (fun Z ↦ (toDotSubQuot K q m (IsNBounded n)).obj ((toDotUqGl K q m).obj Z)) h) := by
  subst h; simp

theorem dotTrunc_hom_eq_zero_of_not_isNBounded_src {m n : ℕ} {k l : GlWeight m}
    (hk : ¬ IsNBounded n k) (f : dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) : f = 0 := by
  rw [← Category.id_comp f,
    dotTrunc_id_eq_zero_of_not_isNBounded (X := dotTruncObj (q := q) m n k) hk, Limits.zero_comp]

theorem dotTrunc_hom_eq_zero_of_not_isNBounded_tgt {m n : ℕ} {k l : GlWeight m}
    (hl : ¬ IsNBounded n l) (f : dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) : f = 0 := by
  rw [← Category.comp_id f,
    dotTrunc_id_eq_zero_of_not_isNBounded (X := dotTruncObj (q := q) m n l) hl, Limits.comp_zero]

theorem dotTruncE_eq_zero_of_gt {m n : ℕ} (i : Fin (m - 1)) {r : ℕ} (hr : n < r) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) i r k = 0 := by
  by_cases hk : IsNBounded n k
  · apply dotTrunc_hom_eq_zero_of_not_isNBounded_tgt
    intro h2
    have h1 := hk ⟨i.val, by omega⟩
    have h3 := h2 ⟨i.val, by omega⟩
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
      ↓reduceIte] at h3
    omega
  · exact dotTrunc_hom_eq_zero_of_not_isNBounded_src hk _

theorem dotTruncF_eq_zero_of_gt {m n : ℕ} (i : Fin (m - 1)) {r : ℕ} (hr : n < r) (k : GlWeight m) :
    dotTruncF (q := q) (n := n) i r k = 0 := by
  by_cases hk : IsNBounded n k
  · apply dotTrunc_hom_eq_zero_of_not_isNBounded_tgt
    intro h2
    have h1 := hk ⟨i.val, by omega⟩
    have h3 := h2 ⟨i.val, by omega⟩
    simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
      ↓reduceIte] at h3
    omega
  · exact dotTrunc_hom_eq_zero_of_not_isNBounded_src hk _

theorem dotTruncE_zero {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) i 0 k ≫ eqToHom (by simp) = 𝟙 (dotTruncObj m n k) := by
  have h := toDotTrunc_map_rel (n := n) (DotRelPred.eDiv_zero (K := K) (q := q) i k)
  simp only [Functor.map_sub, Functor.map_comp] at h
  rw [(toDotUqGl K q m).map_id, (toDotSubQuot K q m (IsNBounded n)).map_id] at h
  have heq : (toDotSubQuot K q m (IsNBounded n)).map
      ((toDotUqGl K q m).map (eqToHom (by simp : FreeDotUqGl.ofWeight (k + 0 • simpleRoot i) =
        FreeDotUqGl.ofWeight k))) = eqToHom (by simp) :=
    toDotTrunc_eqToHom (by simp)
  rw [heq] at h
  exact sub_eq_zero.mp h

theorem dotTruncF_zero {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncF (q := q) (n := n) i 0 k ≫ eqToHom (by simp) = 𝟙 (dotTruncObj m n k) := by
  have h := toDotTrunc_map_rel (n := n) (DotRelPred.fDiv_zero (K := K) (q := q) i k)
  simp only [Functor.map_sub, Functor.map_comp] at h
  rw [(toDotUqGl K q m).map_id, (toDotSubQuot K q m (IsNBounded n)).map_id] at h
  have heq : (toDotSubQuot K q m (IsNBounded n)).map
      ((toDotUqGl K q m).map (eqToHom (by simp : FreeDotUqGl.ofWeight (k - 0 • simpleRoot i) =
        FreeDotUqGl.ofWeight k))) = eqToHom (by simp) :=
    toDotTrunc_eqToHom (by simp)
  rw [heq] at h
  exact sub_eq_zero.mp h

theorem dotTrunc_div_E {m n : ℕ} (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) i r k ≫ dotTruncE i s (k + r • simpleRoot i) =
      qBinom q ((r + s : ℕ) : ℤ) r •
        (dotTruncE i (r + s) k ≫
          eqToHom (congrArg (dotTruncObj m n) (by rw [add_smul, add_assoc]))) := by
  have h := toDotTrunc_map_rel (n := n) (DotRelPred.rel_div_E (K := K) (q := q) i r s k)
  simp only [Functor.map_sub, Functor.map_comp, Functor.map_smul, toDotTrunc_eqToHom] at h
  exact sub_eq_zero.mp h

theorem dotTrunc_div_F {m n : ℕ} (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m) :
    dotTruncF (q := q) (n := n) i r k ≫ dotTruncF i s (k - r • simpleRoot i) =
      qBinom q ((r + s : ℕ) : ℤ) r •
        (dotTruncF i (r + s) k ≫
          eqToHom (congrArg (dotTruncObj m n) (by rw [add_smul, sub_add_eq_sub_sub]))) := by
  have h := toDotTrunc_map_rel (n := n) (DotRelPred.rel_div_F (K := K) (q := q) i r s k)
  simp only [Functor.map_sub, Functor.map_comp, Functor.map_smul, toDotTrunc_eqToHom] at h
  exact sub_eq_zero.mp h

theorem dotTrunc_comm_EF {m n : ℕ} {i j : Fin (m - 1)} (hij : i ≠ j) (r s : ℕ) (k : GlWeight m) :
    dotTruncF (q := q) (n := n) j s k ≫ dotTruncE i r (k - s • simpleRoot j) =
      dotTruncE i r k ≫ dotTruncF j s (k + r • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (by
          ext x; simp only [Pi.add_apply, Pi.sub_apply]; ring)) := by
  have h := toDotTrunc_map_rel (n := n) (DotRelPred.rel_comm_EF (K := K) (q := q) hij r s k)
  simp only [Functor.map_sub, Functor.map_comp, toDotTrunc_eqToHom] at h
  exact sub_eq_zero.mp h

theorem weight_switch_eq {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) {r s t : ℕ}
    (ht : t ≤ r ∧ t ≤ s) :
    k + (r - t) • simpleRoot i - (s - t) • simpleRoot i =
      k - s • simpleRoot i + r • simpleRoot i := by
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  rw [Nat.cast_sub ht.left, Nat.cast_sub ht.right]; ring

theorem dotTrunc_switch {m n : ℕ} (i : Fin (m - 1)) (r s : ℕ) (k : GlWeight m) :
    dotTruncF (q := q) (n := n) i s k ≫ dotTruncE i r (k - s • simpleRoot i) =
      ∑ t ∈ range (min r s + 1),
        qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
          (if ht : t ≤ r ∧ t ≤ s then
            dotTruncE i (r - t) k ≫
            dotTruncF i (s - t) (k + (r - t) • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (weight_switch_eq k i ht))
          else 0) := by
  have h := toDotTrunc_map_rel (n := n) (DotRelPred.rel_switch (K := K) (q := q) i r s k)
  rw [Functor.map_sub, Functor.map_sub, Functor.map_comp, Functor.map_comp,
    Functor.map_sum, Functor.map_sum] at h
  have hsum :
      ∑ t ∈ range (min r s + 1),
        (toDotSubQuot K q m (IsNBounded n)).map ((toDotUqGl K q m).map
          (qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
            if ht : t ≤ r ∧ t ≤ s then
              FreeDotUqGl.eDiv i (r - t) k ≫
              FreeDotUqGl.fDiv i (s - t) (k + (r - t) • simpleRoot i) ≫
              eqToHom (congrArg FreeDotUqGl.ofWeight (weight_switch_eq k i ht))
            else 0)) =
      ∑ t ∈ range (min r s + 1),
        qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
          (if ht : t ≤ r ∧ t ≤ s then
            dotTruncE i (r - t) k ≫
            dotTruncF i (s - t) (k + (r - t) • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (weight_switch_eq k i ht))
          else 0) := by
    refine sum_congr rfl fun t _ ↦ ?_
    simp only [Functor.map_smul]
    congr 1
    split_ifs with ht
    · simp only [Functor.map_comp, toDotTrunc_eqToHom]; rfl
    · simp only [Functor.map_zero]
  rw [hsum] at h
  exact sub_eq_zero.mp h

theorem dotTrunc_serre_E {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) i 1 k ≫ dotTruncE j 1 (k + 1 • simpleRoot i) ≫
        dotTruncE i 1 (k + 1 • simpleRoot i + 1 • simpleRoot j) =
      dotTruncE j 1 k ≫ dotTruncE i 2 (k + 1 • simpleRoot j) ≫
          eqToHom (congrArg (dotTruncObj m n) (by
            rw [two_smul, one_smul, one_smul]; ext x; simp only [Pi.add_apply]; ring)) +
        dotTruncE i 2 k ≫ dotTruncE j 1 (k + 2 • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (by
            rw [two_smul, one_smul, one_smul]; ext x; simp only [Pi.add_apply]; ring)) := by
  have h := toDotTrunc_map_rel (n := n) (DotRelPred.rel_serre_E (K := K) (q := q) hadj k)
  simp only [Functor.map_sub, Functor.map_add, Functor.map_comp, toDotTrunc_eqToHom] at h
  exact sub_eq_zero.mp h

theorem eqToHom_comp_dotTruncE {m n : ℕ} (i : Fin (m - 1)) (r : ℕ)
    {k₁ k₂ : GlWeight m} (h : k₁ = k₂) :
    eqToHom (congrArg (dotTruncObj (q := q) m n) h) ≫ dotTruncE i r k₂ =
      dotTruncE i r k₁ ≫ eqToHom (congrArg (dotTruncObj m n) (by rw [h])) := by
  subst h; simp

theorem eqToHom_comp_dotTruncF {m n : ℕ} (i : Fin (m - 1)) (r : ℕ)
    {k₁ k₂ : GlWeight m} (h : k₁ = k₂) :
    eqToHom (congrArg (dotTruncObj (q := q) m n) h) ≫ dotTruncF i r k₂ =
      dotTruncF i r k₁ ≫ eqToHom (congrArg (dotTruncObj m n) (by rw [h])) := by
  subst h; simp

theorem dotTruncE_cast {m n : ℕ} (i : Fin (m - 1)) {a b : ℕ} (hab : a = b) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) i a k ≫
        eqToHom (congrArg (dotTruncObj m n) (by rw [hab])) =
      dotTruncE i b k := by
  subst hab; simp

/-- Divided-power step identity $E_j^{(r)} \gg E_j = [r + 1]_q E_j^{(r+1)}$ in
$\dot{U}^n(\mathfrak{gl}_m)$. -/
theorem dotTrunc_div_E_succ_right (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (j : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) j r k ≫ dotTruncE j 1 (k + r • simpleRoot j) =
      quantumInteger q ((r + 1 : ℕ) : ℤ) •
        (dotTruncE j (r + 1) k ≫
          eqToHom (congrArg (dotTruncObj m n) (by rw [add_smul, add_assoc]))) := by
  rw [dotTrunc_div_E]
  have h1 : qBinom q ((r + 1 : ℕ) : ℤ) r = quantumInteger q ((r + 1 : ℕ) : ℤ) := by
    have hsym := qBinom_symm hq (n := r + 1) (k := 1) (by omega)
    rw [show r + 1 - 1 = r by omega] at hsym
    rw [hsym, qBinom_one_right hq.sub_inv_ne_zero]
  rw [h1]

/-- Helper: $E_j \gg E_j^{(r)} = [r + 1]_q E_j^{(r+1)}$. -/
private theorem dotTrunc_div_E_succ_left (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (j : Fin (m - 1)) (r : ℕ) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) j 1 k ≫ dotTruncE j r (k + 1 • simpleRoot j) =
      quantumInteger q ((r + 1 : ℕ) : ℤ) •
        (dotTruncE j (r + 1) k ≫
          eqToHom (congrArg (dotTruncObj m n) (by
            ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
              Nat.cast_add, Nat.cast_one]; ring))) := by
  rw [dotTrunc_div_E, qBinom_one_right hq.sub_inv_ne_zero]
  have h1r : 1 + r = r + 1 := Nat.add_comm 1 r
  congr 1
  · congr 1; push_cast; ring
  · rw [← dotTruncE_cast j h1r k, Category.assoc, eqToHom_trans]

private theorem dotTrunc_serre_E_gen_zero {m n : ℕ} {i j : Fin (m - 1)} :
    (∀ k : GlWeight m,
      dotTruncE (q := q) (n := n) j 0 k ≫
          dotTruncE i 1 (k + 0 • simpleRoot j) ≫
          dotTruncE j 1 (k + 0 • simpleRoot j + 1 • simpleRoot i) =
        quantumInteger q ((0 : ℕ) : ℤ) •
            (dotTruncE j (0 + 1) k ≫ dotTruncE i 1 (k + (0 + 1) • simpleRoot j) ≫
              eqToHom (congrArg (dotTruncObj m n) (by
                ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
                push_cast; ring))) +
          dotTruncE i 1 k ≫ dotTruncE j (0 + 1) (k + 1 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (by
              ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
              push_cast; ring))) ∧
    (∀ k : GlWeight m,
      dotTruncE (q := q) (n := n) j 1 k ≫
          dotTruncE i 1 (k + 1 • simpleRoot j) ≫
          dotTruncE j 0 (k + 1 • simpleRoot j + 1 • simpleRoot i) =
        dotTruncE j (0 + 1) k ≫ dotTruncE i 1 (k + (0 + 1) • simpleRoot j) ≫
            eqToHom (congrArg (dotTruncObj m n) (by
              ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
              push_cast; ring)) +
          quantumInteger q ((0 : ℕ) : ℤ) •
            (dotTruncE i 1 k ≫ dotTruncE j (0 + 1) (k + 1 • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (by
                ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
                push_cast; ring)))) := by
  constructor
  · intro k
    simp only [Nat.cast_zero, quantumInteger_zero, zero_smul, zero_add]
    have hz := dotTruncE_zero (q := q) (n := n) j k
    have h0 : k + 0 • simpleRoot j = k := by simp
    calc dotTruncE (q := q) (n := n) j 0 k ≫
          dotTruncE i 1 (k + 0 • simpleRoot j) ≫
          dotTruncE j 1 (k + 0 • simpleRoot j + 1 • simpleRoot i)
        = (dotTruncE j 0 k ≫ eqToHom (congrArg (dotTruncObj m n) h0)) ≫
            dotTruncE i 1 k ≫ dotTruncE j 1 (k + 1 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (by rw [h0])) := by
          rw [Category.assoc, ← Category.assoc (eqToHom (congrArg _ h0)),
            eqToHom_comp_dotTruncE i 1 h0, Category.assoc,
            ← Category.assoc (eqToHom _), eqToHom_comp_dotTruncE j 1 (by rw [h0]),
            Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = _ := by
          have hz' : dotTruncE (q := q) (n := n) j 0 k ≫
              eqToHom (congrArg (dotTruncObj m n) h0) = 𝟙 _ := hz
          rw [hz', Category.id_comp]
  · intro k
    simp only [Nat.cast_zero, quantumInteger_zero, zero_smul, add_zero]
    have hz := dotTruncE_zero (q := q) (n := n) j (k + 1 • simpleRoot j + 1 • simpleRoot i)
    have h0 : k + 1 • simpleRoot j + 1 • simpleRoot i + 0 • simpleRoot j =
        k + 1 • simpleRoot j + 1 • simpleRoot i := by simp
    calc dotTruncE (q := q) (n := n) j 1 k ≫
          dotTruncE i 1 (k + 1 • simpleRoot j) ≫
          dotTruncE j 0 (k + 1 • simpleRoot j + 1 • simpleRoot i)
        = dotTruncE j 1 k ≫ dotTruncE i 1 (k + 1 • simpleRoot j) ≫
            (dotTruncE j 0 (k + 1 • simpleRoot j + 1 • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) h0)) ≫
            eqToHom (congrArg (dotTruncObj m n) h0.symm) := by
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      _ = _ := by
          have hz' : dotTruncE (q := q) (n := n) j 0 (k + 1 • simpleRoot j + 1 • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) h0) = 𝟙 _ := hz
          rw [hz', Category.id_comp]

private theorem dotTrunc_serre_E_gen_step_eq1 (hq : IsGenericQuantumParameter q) {m n : ℕ}
    {i j : Fin (m - 1)} (A' : ℕ)
    (ihR : ∀ k : GlWeight m,
      dotTruncE (q := q) (n := n) j (A' + 1) k ≫
          dotTruncE i 1 (k + (A' + 1) • simpleRoot j) ≫
          dotTruncE j 1 (k + (A' + 1) • simpleRoot j + 1 • simpleRoot i) =
        quantumInteger q ((A' + 1 : ℕ) : ℤ) •
            (dotTruncE j (A' + 1 + 1) k ≫ dotTruncE i 1 (k + (A' + 1 + 1) • simpleRoot j) ≫
              eqToHom (congrArg (dotTruncObj m n) (by
                ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
                push_cast; ring))) +
          dotTruncE i 1 k ≫ dotTruncE j (A' + 1 + 1) (k + 1 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (by
              ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
              push_cast; ring))) (k : GlWeight m) :
    let N : ℕ := A' + 2
    quantumInteger q (N : ℤ) •
      (dotTruncE (q := q) (n := n) j N k ≫
        dotTruncE i 1 (k + N • simpleRoot j) ≫
        dotTruncE j 1 (k + N • simpleRoot j + 1 • simpleRoot i)) =
    (quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ)) •
      (dotTruncE j (N + 1) k ≫ dotTruncE i 1 (k + (N + 1) • simpleRoot j) ≫
        eqToHom (congrArg (dotTruncObj m n) (by
          rw [add_smul]; ext x; simp only [Pi.add_apply]; ring))) +
      dotTruncE j 1 k ≫ dotTruncE i 1 (k + 1 • simpleRoot j) ≫
        dotTruncE j N (k + 1 • simpleRoot j + 1 • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (by ext x; simp only [Pi.add_apply]; ring)) := by
  set N : ℕ := A' + 2
  have hpre := congrArg (dotTruncE (q := q) (n := n) j 1 k ≫ ·) (ihR (k + 1 • simpleRoot j))
  rw [← Category.assoc (dotTruncE j 1 k), dotTrunc_div_E_succ_left hq j (A' + 1) k,
    Linear.smul_comp, Preadditive.comp_add, Linear.comp_smul,
    ← Category.assoc (dotTruncE j 1 k), dotTrunc_div_E_succ_left hq j N k,
    Linear.smul_comp, smul_smul] at hpre
  have hwt1 : k + 1 • simpleRoot j + (A' + 1) • simpleRoot j + 1 • simpleRoot i +
      1 • simpleRoot j = k + N • simpleRoot j + 1 • simpleRoot i + 1 • simpleRoot j := by
    have hN : (1 : ℕ) • simpleRoot j + (A' + 1) • simpleRoot j = N • simpleRoot j := by
      rw [← add_smul]; congr 1; omega
    rw [add_assoc k (1 • simpleRoot j), hN]
  have hwa : k + (A' + 1 + 1) • simpleRoot j =
      k + 1 • simpleRoot j + (A' + 1) • simpleRoot j := by
    rw [add_assoc k, ← add_smul]; congr 2; omega
  have hwb : k + (A' + 1 + 1) • simpleRoot j + 1 • simpleRoot i =
      k + 1 • simpleRoot j + (A' + 1) • simpleRoot j + 1 • simpleRoot i := by rw [hwa]
  have hwc : k + (N + 1) • simpleRoot j =
      k + 1 • simpleRoot j + (A' + 1 + 1) • simpleRoot j := by
    rw [add_assoc k, ← add_smul]; congr 2; omega
  have hpre' := congrArg (· ≫ eqToHom (congrArg (dotTruncObj (q := q) m n) hwt1)) hpre
  simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc] at hpre'
  rw [← Category.assoc (eqToHom _), eqToHom_comp_dotTruncE i 1 hwa, Category.assoc,
    ← Category.assoc (eqToHom _), eqToHom_comp_dotTruncE j 1 hwb, Category.assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id,
    ← Category.assoc (eqToHom _), eqToHom_comp_dotTruncE i 1 hwc, Category.assoc,
    eqToHom_trans, eqToHom_trans] at hpre'
  simpa only [eqToHom_trans] using hpre'

private theorem dotTrunc_serre_E_gen_step_eq2 (hq : IsGenericQuantumParameter q) {m n : ℕ}
    {i j : Fin (m - 1)} (A' : ℕ)
    (ihL : ∀ k : GlWeight m,
      dotTruncE (q := q) (n := n) j 1 k ≫
          dotTruncE i 1 (k + 1 • simpleRoot j) ≫
          dotTruncE j (A' + 1) (k + 1 • simpleRoot j + 1 • simpleRoot i) =
        dotTruncE j (A' + 1 + 1) k ≫ dotTruncE i 1 (k + (A' + 1 + 1) • simpleRoot j) ≫
            eqToHom (congrArg (dotTruncObj m n) (by
              ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
              push_cast; ring)) +
          quantumInteger q ((A' + 1 : ℕ) : ℤ) •
            (dotTruncE i 1 k ≫ dotTruncE j (A' + 1 + 1) (k + 1 • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (by
                ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
                push_cast; ring)))) (k : GlWeight m) :
    let N : ℕ := A' + 2
    quantumInteger q (N : ℤ) •
      (dotTruncE (q := q) (n := n) j 1 k ≫
        dotTruncE i 1 (k + 1 • simpleRoot j) ≫
        dotTruncE j N (k + 1 • simpleRoot j + 1 • simpleRoot i)) =
    dotTruncE j N k ≫ dotTruncE i 1 (k + N • simpleRoot j) ≫
        dotTruncE j 1 (k + N • simpleRoot j + 1 • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (by ext x; simp only [Pi.add_apply]; ring)) +
      (quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ)) •
        (dotTruncE i 1 k ≫ dotTruncE j (N + 1) (k + 1 • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (by
            rw [add_smul]; ext x; simp only [Pi.add_apply]; ring))) := by
  set N : ℕ := A' + 2
  have hpost := congrArg (· ≫ dotTruncE (q := q) (n := n) j 1
      (k + 1 • simpleRoot j + 1 • simpleRoot i + (A' + 1) • simpleRoot j)) (ihL k)
  simp only [Preadditive.add_comp, Linear.smul_comp, Category.assoc] at hpost
  have hwd : k + (A' + 1 + 1) • simpleRoot j + 1 • simpleRoot i =
      k + 1 • simpleRoot j + 1 • simpleRoot i + (A' + 1) • simpleRoot j := by
    have h1 : (A' + 1 + 1) • simpleRoot j =
        (1 : ℕ) • simpleRoot j + (A' + 1) • simpleRoot j := by
      rw [← add_smul]; congr 1; omega
    rw [h1]; ext x; simp only [Pi.add_apply]; ring
  have hwe : k + 1 • simpleRoot i + (A' + 1 + 1) • simpleRoot j =
      k + 1 • simpleRoot j + 1 • simpleRoot i + (A' + 1) • simpleRoot j := by
    have h1 : (A' + 1 + 1) • simpleRoot j =
        (1 : ℕ) • simpleRoot j + (A' + 1) • simpleRoot j := by
      rw [← add_smul]; congr 1; omega
    rw [h1]; ext x; simp only [Pi.add_apply]; ring
  rw [dotTrunc_div_E_succ_right hq j (A' + 1), Linear.comp_smul, Linear.comp_smul,
    eqToHom_comp_dotTruncE j 1 hwd, eqToHom_comp_dotTruncE j 1 hwe,
    ← Category.assoc (dotTruncE j N (k + 1 • simpleRoot i)),
    dotTrunc_div_E_succ_right hq j N, Linear.smul_comp, Linear.comp_smul, smul_smul] at hpost
  have hwt2 : k + 1 • simpleRoot j + 1 • simpleRoot i + (A' + 1) • simpleRoot j +
      1 • simpleRoot j = k + 1 • simpleRoot j + 1 • simpleRoot i + N • simpleRoot j := by
    have hN : (A' + 1) • simpleRoot j + (1 : ℕ) • simpleRoot j = N • simpleRoot j := by
      rw [← add_smul]
    rw [add_assoc (k + 1 • simpleRoot j + 1 • simpleRoot i), hN]
  have hpost' := congrArg (· ≫ eqToHom (congrArg (dotTruncObj (q := q) m n) hwt2)) hpost
  simpa only [Preadditive.add_comp, Linear.smul_comp, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id] using hpost'

/-- Simultaneous generalized quantum Serre identities in $\dot{U}^n(\mathfrak{gl}_m)$ for
$|i - j| = 1$ and $A \ge 0$:
- $E_j E_i E_j^{(A)} = [A]_q E_i E_j^{(A+1)} + E_j^{(A+1)} E_i$, and
- $E_j^{(A)} E_i E_j = E_i E_j^{(A+1)} + [A]_q E_j^{(A+1)} E_i$. -/
theorem dotTrunc_serre_E_gen (hq : IsGenericQuantumParameter q) {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (A : ℕ) :
    (∀ k : GlWeight m,
      dotTruncE (q := q) (n := n) j A k ≫
          dotTruncE i 1 (k + A • simpleRoot j) ≫
          dotTruncE j 1 (k + A • simpleRoot j + 1 • simpleRoot i) =
        quantumInteger q (A : ℤ) •
            (dotTruncE j (A + 1) k ≫ dotTruncE i 1 (k + (A + 1) • simpleRoot j) ≫
              eqToHom (congrArg (dotTruncObj m n) (by
                ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
                push_cast; ring))) +
          dotTruncE i 1 k ≫ dotTruncE j (A + 1) (k + 1 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (by
              ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
              push_cast; ring))) ∧
    (∀ k : GlWeight m,
      dotTruncE (q := q) (n := n) j 1 k ≫
          dotTruncE i 1 (k + 1 • simpleRoot j) ≫
          dotTruncE j A (k + 1 • simpleRoot j + 1 • simpleRoot i) =
        dotTruncE j (A + 1) k ≫ dotTruncE i 1 (k + (A + 1) • simpleRoot j) ≫
            eqToHom (congrArg (dotTruncObj m n) (by
              ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
              push_cast; ring)) +
          quantumInteger q (A : ℤ) •
            (dotTruncE i 1 k ≫ dotTruncE j (A + 1) (k + 1 • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (by
                ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
                push_cast; ring)))) := by
  have hadj' : j.val + 1 = i.val ∨ i.val + 1 = j.val := hadj.symm
  induction A with
  | zero => exact dotTrunc_serre_E_gen_zero
  | succ A ih =>
    cases A with
    | zero =>
      have h1 : quantumInteger q ((1 : ℕ) : ℤ) = 1 := by
        simpa using quantumInteger_one hq.sub_inv_ne_zero
      constructor <;> intro k
      · rw [h1, one_smul K]; exact (dotTrunc_serre_E (q := q) (n := n) hadj' k).trans (add_comm _ _)
      · rw [h1, one_smul K]; exact (dotTrunc_serre_E (q := q) (n := n) hadj' k).trans (add_comm _ _)
    | succ A' =>
      set N : ℕ := A' + 2
      rcases ih with ⟨ihR, ihL⟩
      have hprod_ne : quantumInteger q ((A' + 1 : ℕ) : ℤ) *
          quantumInteger q ((N + 1 : ℕ) : ℤ) ≠ 0 :=
        mul_ne_zero (quantumInteger_ne_zero hq (by omega)) (quantumInteger_ne_zero hq (by omega))
      have hsq : quantumInteger q (N : ℤ) * quantumInteger q (N : ℤ) - 1 =
          quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ) := by
        have h := quantumInteger_sq_sub_one hq (N : ℤ)
        rw [sq, show (N : ℤ) - 1 = ((A' + 1 : ℕ) : ℤ) by push_cast [N]; ring,
          ← Nat.cast_add_one N] at h
        exact h
      have hwtR : ∀ (k : GlWeight m),
          k + 1 • simpleRoot j + 1 • simpleRoot i + N • simpleRoot j =
            k + N • simpleRoot j + 1 • simpleRoot i + 1 • simpleRoot j := fun k ↦ by
        ext x; simp only [Pi.add_apply]; ring
      have heq1 := dotTrunc_serre_E_gen_step_eq1 hq A' ihR
      have heq2 := dotTrunc_serre_E_gen_step_eq2 hq A' ihL
      have hcomm : quantumInteger q (N : ℤ) *
          (quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ)) =
          quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ) *
          quantumInteger q (N : ℤ) := by ring
      constructor
      · intro k
        have h1 := congrArg (quantumInteger q (N : ℤ) • ·) (heq1 k)
        have h2 := congrArg (· ≫ eqToHom (congrArg (dotTruncObj (q := q) m n) (hwtR k))) (heq2 k)
        simp only [smul_add, smul_smul, Preadditive.add_comp, Linear.smul_comp,
          Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h1 h2
        rw [h2] at h1
        have h3 : (quantumInteger q (N : ℤ) * quantumInteger q (N : ℤ) - 1) •
            (dotTruncE (q := q) (n := n) j N k ≫
              dotTruncE i 1 (k + N • simpleRoot j) ≫
              dotTruncE j 1 (k + N • simpleRoot j + 1 • simpleRoot i)) =
            (quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ)) •
              (quantumInteger q (N : ℤ) •
                (dotTruncE j (N + 1) k ≫ dotTruncE i 1 (k + (N + 1) • simpleRoot j) ≫
                  eqToHom (congrArg (dotTruncObj m n) (by
                    rw [add_smul]; ext x; simp only [Pi.add_apply]; ring))) +
                dotTruncE i 1 k ≫ dotTruncE j (N + 1) (k + 1 • simpleRoot i) ≫
                  eqToHom (congrArg (dotTruncObj m n) (by
                    rw [add_smul]; ext x; simp only [Pi.add_apply]; ring))) := by
          rw [sub_smul, one_smul K, h1, smul_add, smul_smul, hcomm]; abel
        rw [hsq] at h3
        exact smul_right_injective _ hprod_ne h3
      · intro k
        have h1 := congrArg (· ≫ eqToHom (congrArg (dotTruncObj (q := q) m n) (hwtR k).symm))
          (heq1 k)
        have h2 := congrArg (quantumInteger q (N : ℤ) • ·) (heq2 k)
        simp only [smul_add, smul_smul, Preadditive.add_comp, Linear.smul_comp,
          Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h1 h2
        rw [h1] at h2
        have h3 : (quantumInteger q (N : ℤ) * quantumInteger q (N : ℤ) - 1) •
            (dotTruncE (q := q) (n := n) j 1 k ≫
              dotTruncE i 1 (k + 1 • simpleRoot j) ≫
              dotTruncE j N (k + 1 • simpleRoot j + 1 • simpleRoot i)) =
            (quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ)) •
              (dotTruncE j (N + 1) k ≫ dotTruncE i 1 (k + (N + 1) • simpleRoot j) ≫
                  eqToHom (congrArg (dotTruncObj m n) (by
                    rw [add_smul]; ext x; simp only [Pi.add_apply]; ring)) +
                quantumInteger q (N : ℤ) •
                  (dotTruncE i 1 k ≫ dotTruncE j (N + 1) (k + 1 • simpleRoot i) ≫
                    eqToHom (congrArg (dotTruncObj m n) (by
                      rw [add_smul]; ext x; simp only [Pi.add_apply]; ring)))) := by
          rw [sub_smul, one_smul K, h2, smul_add, smul_smul, hcomm]; abel
        rw [hsq] at h3
        exact smul_right_injective _ hprod_ne h3

end DotTruncRelations


end Papers.arxiv_1210_6437

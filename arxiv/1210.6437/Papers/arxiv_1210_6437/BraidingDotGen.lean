/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingRepCat

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lusztig's Braid Group Generators $T''_{i,-1}$ and $T_i$ in $\dot{U}^n(\mathfrak{gl}_m)$

Formalizes the definitions, Lemma 6.1.1 (`le:singlesum`), and base-case specializations of §6.1
of Cautis–Kamnitzer–Morrison, *Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`):

1. Weight reflections `swapWeight` and the divided-power / Serre relations in
   `DotUqGlTrunc K q m n`, including the simultaneous generalized Serre identities
   `dotTrunc_serre_E_gen`.
2. Lusztig's element $T''_{i,-1} \mathbf{1}_{\underline{k}}$ (`lusztigT''`, Eq. (6.2) `eq:temp3`)
   and **Lemma 6.1.1 (`le:singlesum`)** (`lusztigT''_eq_single_sum` and
   `lusztigT''_eq_single_sum_FE`), proved directly from `DotRelPred.rel_switch` and the
   $q$-binomial alternating sum identity `qBinom_alt_sum`.
3. The rescaled generator $T_i \mathbf{1}_{\underline{k}}$ (`braidGenT`) and its specializations
   at zero-strands (`braidGenT_zero_left`, `braidGenT_zero_right`) and $(1, 1)$
   (`braidGenT_one_one`).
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
    if (j : ℕ) = i.1 then k ⟨i.1 + 1, by omega⟩
    else if (j : ℕ) = i.1 + 1 then k ⟨i.1, by omega⟩
    else k j

theorem swapWeight_apply_left {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    swapWeight i k ⟨i.1, by omega⟩ = k ⟨i.1 + 1, by omega⟩ := by
  simp [swapWeight]

theorem swapWeight_apply_right {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    swapWeight i k ⟨i.1 + 1, by omega⟩ = k ⟨i.1, by omega⟩ := by
  simp [swapWeight]

theorem swapWeight_apply_other {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (j : Fin m)
    (hj0 : (j : ℕ) ≠ i.1) (hj1 : (j : ℕ) ≠ i.1 + 1) :
    swapWeight i k j = k j := by
  simp [swapWeight, hj0, hj1]

theorem swapWeight_involutive {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    swapWeight i (swapWeight i k) = k := by
  ext j
  by_cases h0 : (j : ℕ) = i.1
  · simp only [swapWeight, h0, ↓reduceIte, show ¬ (i.1 + 1 = i.1) by omega]
    congr 1; exact Fin.ext h0.symm
  · by_cases h1 : (j : ℕ) = i.1 + 1
    · simp only [swapWeight, h1, show ¬ (i.1 + 1 = i.1) by omega, ↓reduceIte]
      congr 1; exact Fin.ext h1.symm
    · simp [swapWeight, h0, h1]

theorem isNBounded_swapWeight {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    IsNBounded n (swapWeight i k) ↔ IsNBounded n k := by
  constructor
  · intro h j
    by_cases h0 : (j : ℕ) = i.1
    · have h' := h ⟨i.1 + 1, by omega⟩
      rw [swapWeight_apply_right,
        show (⟨i.1, by omega⟩ : Fin m) = j from Fin.ext h0.symm] at h'
      exact h'
    · by_cases h1 : (j : ℕ) = i.1 + 1
      · have h' := h ⟨i.1, by omega⟩
        rw [swapWeight_apply_left,
          show (⟨i.1 + 1, by omega⟩ : Fin m) = j from Fin.ext h1.symm] at h'
        exact h'
      · have h' := h j
        rwa [swapWeight_apply_other i k j h0 h1] at h'
  · intro h j
    dsimp only [swapWeight]
    split_ifs <;> exact h _

theorem weightSum_swapWeight {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    weightSum (swapWeight i k) = weightSum k := by
  let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
  have hcomp : swapWeight i k = k ∘ σ := by
    ext j
    by_cases h0 : (j : ℕ) = i.1
    · have hj : j = ⟨i.1, by omega⟩ := Fin.ext h0
      rw [hj]; simp [swapWeight, σ]
    · by_cases h1 : (j : ℕ) = i.1 + 1
      · have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h1
        rw [hj]; simp [swapWeight, σ]
      · have hj0 : j ≠ ⟨i.1, by omega⟩ := fun h ↦ h0 (congrArg Fin.val h)
        have hj1 : j ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
        simp [swapWeight, h0, h1, σ, Equiv.swap_apply_of_ne_of_ne hj0 hj1]
  change ∑ j : Fin m, swapWeight i k j = ∑ j : Fin m, k j
  rw [hcomp]
  exact Equiv.sum_comp σ k

theorem weightPairing_swapWeight {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    weightPairing (swapWeight i k) i = -weightPairing k i := by
  simp only [weightPairing, swapWeight_apply_left, swapWeight_apply_right]; ring

theorem weightPairing_swapWeight_adj {m : ℕ} {i j : Fin (m - 1)}
    (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) (k : GlWeight m) :
    weightPairing (swapWeight j k) i = weightPairing k i + weightPairing k j := by
  simp only [weightPairing, swapWeight]
  rcases hadj with h | h
  · simp only [show ¬ (i.1 = j.1) by omega, show ¬ (i.1 = j.1 + 1) by omega, h, ↓reduceIte]
    rw [show (⟨j.1, by omega⟩ : Fin m) = ⟨i.1 + 1, by omega⟩ from Fin.ext h.symm]; ring
  · simp only [h.symm, show ¬ (j.1 + 1 = j.1) by omega, show ¬ (j.1 + 1 + 1 = j.1) by omega,
      show ¬ (j.1 + 1 + 1 = j.1 + 1) by omega, ↓reduceIte]
    rw [show (⟨j.1 + 1, by omega⟩ : Fin m) = ⟨i.1, by omega⟩ from Fin.ext h]; ring

theorem weightPairing_add_simpleRoot {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ) :
    weightPairing (k + r • simpleRoot i) i = weightPairing k i + 2 * (r : ℤ) := by
  simp only [weightPairing, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    simpleRoot, show ¬ (i.1 + 1 = i.1) by omega, ↓reduceIte]; ring

theorem weightPairing_sub_simpleRoot {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ) :
    weightPairing (k - r • simpleRoot i) i = weightPairing k i - 2 * (r : ℤ) := by
  simp only [weightPairing, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    simpleRoot, show ¬ (i.1 + 1 = i.1) by omega, ↓reduceIte]; ring

theorem weightPairing_add_simpleRoot_adj {m : ℕ} (k : GlWeight m) {i j : Fin (m - 1)}
    (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) :
    weightPairing (k + 1 • simpleRoot i) j = weightPairing k j - 1 := by
  simp only [weightPairing, Pi.add_apply, one_nsmul, simpleRoot]
  rcases hadj with h | h
  · simp only [h.symm, show ¬ (i.1 + 1 = i.1) by omega, show ¬ (i.1 + 1 + 1 = i.1) by omega,
      show ¬ (i.1 + 1 + 1 = i.1 + 1) by omega, ↓reduceIte]; ring
  · simp only [show ¬ (j.1 = i.1) by omega, show ¬ (j.1 = i.1 + 1) by omega, h, ↓reduceIte]; ring

theorem swapWeight_eq_triple {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {a b c : ℕ}
    (h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i) :
    k + c • simpleRoot i - b • simpleRoot i + a • simpleRoot i = swapWeight i k := by
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    simpleRoot, swapWeight, weightPairing] at h ⊢
  by_cases h0 : (j : ℕ) = i.1
  · simp only [h0, ↓reduceIte]
    rw [show j = ⟨i.1, by omega⟩ from Fin.ext h0]; linarith
  · by_cases h1 : (j : ℕ) = i.1 + 1
    · simp only [h1, show ¬ (i.1 + 1 = i.1) by omega, ↓reduceIte]
      rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext h1]; linarith
    · simp only [h0, h1, ↓reduceIte]; ring

theorem swapWeight_eq_sub_add {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {a b : ℕ}
    (h : -(a : ℤ) + (b : ℤ) = weightPairing k i) :
    k - b • simpleRoot i + a • simpleRoot i = swapWeight i k := by
  have h0 := swapWeight_eq_triple i k (a := a) (b := b) (c := 0) (by simpa using h)
  simpa only [zero_smul, add_zero] using h0

theorem swapWeight_eq_add_sub {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {a b : ℕ}
    (h : -(a : ℤ) + (b : ℤ) = weightPairing k i) :
    k + a • simpleRoot i - b • simpleRoot i = swapWeight i k := by
  rw [← swapWeight_eq_sub_add i k h]; ext j; simp; ring

theorem swapWeight_add_simpleRoot_same {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    swapWeight i k - 1 • simpleRoot i = swapWeight i (k + 1 • simpleRoot i) := by
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, one_nsmul, simpleRoot, swapWeight]
  by_cases h0 : (j : ℕ) = i.1
  · simp only [h0, show ¬ (i.1 + 1 = i.1) by omega, ↓reduceIte]; ring
  · by_cases h1 : (j : ℕ) = i.1 + 1
    · simp only [h1, show ¬ (i.1 + 1 = i.1) by omega, ↓reduceIte]; ring
    · simp only [h0, h1, ↓reduceIte]; ring

theorem swapWeight_add_simpleRoot_adj {m : ℕ} {i j : Fin (m - 1)}
    (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) (k : GlWeight m) :
    swapWeight j k + 1 • simpleRoot i + 1 • simpleRoot j = swapWeight j (k + 1 • simpleRoot i) := by
  ext x; simp only [Pi.add_apply, one_nsmul, simpleRoot, swapWeight]
  rcases hadj with h | h
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem swapWeight_braid_add_simpleRoot {m : ℕ} {i j : Fin (m - 1)}
    (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) (k : GlWeight m) :
    swapWeight i (swapWeight j k) + 1 • simpleRoot j =
      swapWeight i (swapWeight j (k + 1 • simpleRoot i)) := by
  have h1 := swapWeight_add_simpleRoot_adj hadj k
  have h2 := swapWeight_add_simpleRoot_adj hadj.symm (swapWeight j k)
  have h3 := swapWeight_add_simpleRoot_same i (swapWeight j k + 1 • simpleRoot j)
  have hswap : swapWeight j k + 1 • simpleRoot i + 1 • simpleRoot j =
      swapWeight j k + 1 • simpleRoot j + 1 • simpleRoot i := by ext x; simp; ring
  rw [← h1, hswap, ← h3, ← h2]
  ext x; simp

theorem swapWeight_eq_sub_add_plus_one {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {A B : ℕ}
    (h : -(A : ℤ) + (B : ℤ) = weightPairing k i + 1) :
    k - B • simpleRoot i + A • simpleRoot i = swapWeight i (k + 1 • simpleRoot i) := by
  rw [← swapWeight_add_simpleRoot_same]
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    Nat.cast_one, Pi.one_apply, simpleRoot, swapWeight, weightPairing] at h ⊢
  by_cases hj0 : (j : ℕ) = i.1
  · simp only [hj0, ↓reduceIte]
    rw [show j = ⟨i.1, by omega⟩ from Fin.ext hj0]; linarith
  · by_cases hj1 : (j : ℕ) = i.1 + 1
    · simp only [hj1, show ¬ (i.1 + 1 = i.1) by omega, ↓reduceIte]
      rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext hj1]; linarith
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

theorem dotTrunc_id_eq_zero_of_not_isNBounded {m n : ℕ} {k : GlWeight m} (hk : ¬ IsNBounded n k) :
    𝟙 (dotTruncObj (q := q) m n k) = 0 := by
  rw [← (toDotSubQuot K q m (IsNBounded n)).map_id]
  exact toDotSubQuot_map_id_eq_zero hk

theorem dotTrunc_hom_eq_zero_of_not_isNBounded_src {m n : ℕ} {k l : GlWeight m}
    (hk : ¬ IsNBounded n k) (f : dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) : f = 0 := by
  rw [← Category.id_comp f, dotTrunc_id_eq_zero_of_not_isNBounded hk, Limits.zero_comp]

theorem dotTrunc_hom_eq_zero_of_not_isNBounded_tgt {m n : ℕ} {k l : GlWeight m}
    (hl : ¬ IsNBounded n l) (f : dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) : f = 0 := by
  rw [← Category.comp_id f, dotTrunc_id_eq_zero_of_not_isNBounded hl, Limits.comp_zero]

theorem dotTruncE_eq_zero_of_gt {m n : ℕ} (i : Fin (m - 1)) {r : ℕ} (hr : n < r) (k : GlWeight m) :
    dotTruncE (q := q) (n := n) i r k = 0 := by
  by_cases hk : IsNBounded n k
  · apply dotTrunc_hom_eq_zero_of_not_isNBounded_tgt
    intro h2
    have h1 := hk ⟨i.1, by omega⟩
    have h3 := h2 ⟨i.1, by omega⟩
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
      ↓reduceIte] at h3
    omega
  · exact dotTrunc_hom_eq_zero_of_not_isNBounded_src hk _

theorem dotTruncF_eq_zero_of_gt {m n : ℕ} (i : Fin (m - 1)) {r : ℕ} (hr : n < r) (k : GlWeight m) :
    dotTruncF (q := q) (n := n) i r k = 0 := by
  by_cases hk : IsNBounded n k
  · apply dotTrunc_hom_eq_zero_of_not_isNBounded_tgt
    intro h2
    have h1 := hk ⟨i.1, by omega⟩
    have h3 := h2 ⟨i.1, by omega⟩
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
  rw [Nat.cast_sub ht.1, Nat.cast_sub ht.2]; ring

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
    (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) (k : GlWeight m) :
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

/-- Helper: $E_j^{(r)} \gg E_j = [r + 1]_q E_j^{(r+1)}$. -/
private theorem dotTrunc_div_E_succ_right (hq : IsGenericQuantumParameter q) {m n : ℕ}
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

/-- Simultaneous generalized quantum Serre identities in $\dot{U}^n(\mathfrak{gl}_m)$ for
$|i - j| = 1$ and $A \ge 0$:
- $E_j E_i E_j^{(A)} = [A]_q E_i E_j^{(A+1)} + E_j^{(A+1)} E_i$, and
- $E_j^{(A)} E_i E_j = E_i E_j^{(A+1)} + [A]_q E_j^{(A+1)} E_i$. -/
theorem dotTrunc_serre_E_gen (hq : IsGenericQuantumParameter q) {m n : ℕ} {i j : Fin (m - 1)}
    (hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) (A : ℕ) :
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
  have hadj' : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := hadj.symm
  induction A with
  | zero =>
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
  | succ A ih =>
    cases A with
    | zero =>
      have h1 : quantumInteger q ((1 : ℕ) : ℤ) = 1 := by
        simpa using quantumInteger_one hq.sub_inv_ne_zero
      constructor
      · intro k
        have hs := dotTrunc_serre_E (q := q) (n := n) hadj' k
        rw [h1, one_smul K]
        exact hs.trans (add_comm _ _)
      · intro k
        have hs := dotTrunc_serre_E (q := q) (n := n) hadj' k
        rw [h1, one_smul K]
        exact hs.trans (add_comm _ _)
    | succ A' =>
      set N : ℕ := A' + 2
      rcases ih with ⟨ihR, ihL⟩
      have hqNm : quantumInteger q ((A' + 1 : ℕ) : ℤ) ≠ 0 := quantumInteger_ne_zero hq (by omega)
      have hqNp : quantumInteger q ((N + 1 : ℕ) : ℤ) ≠ 0 := quantumInteger_ne_zero hq (by omega)
      have hprod_ne : quantumInteger q ((A' + 1 : ℕ) : ℤ) *
          quantumInteger q ((N + 1 : ℕ) : ℤ) ≠ 0 := mul_ne_zero hqNm hqNp
      have hsq : quantumInteger q (N : ℤ) * quantumInteger q (N : ℤ) - 1 =
          quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ) := by
        have h := quantumInteger_sq_sub_one hq (N : ℤ)
        rw [sq] at h
        rw [show ((A' + 1 : ℕ) : ℤ) = (N : ℤ) - 1 by push_cast [N]; ring,
          show ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 by push_cast; ring]
        exact h
      have hwtR : ∀ (k : GlWeight m),
          k + 1 • simpleRoot j + 1 • simpleRoot i + N • simpleRoot j =
            k + N • simpleRoot j + 1 • simpleRoot i + 1 • simpleRoot j := fun k ↦ by
        ext x; simp only [Pi.add_apply]; ring
      have heq1 : ∀ k : GlWeight m,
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
              eqToHom (congrArg (dotTruncObj m n) (hwtR k)) := by
        intro k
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
      have heq2 : ∀ k : GlWeight m,
          quantumInteger q (N : ℤ) •
            (dotTruncE (q := q) (n := n) j 1 k ≫
              dotTruncE i 1 (k + 1 • simpleRoot j) ≫
              dotTruncE j N (k + 1 • simpleRoot j + 1 • simpleRoot i)) =
          dotTruncE j N k ≫ dotTruncE i 1 (k + N • simpleRoot j) ≫
              dotTruncE j 1 (k + N • simpleRoot j + 1 • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (hwtR k).symm) +
            (quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ)) •
              (dotTruncE i 1 k ≫ dotTruncE j (N + 1) (k + 1 • simpleRoot i) ≫
                eqToHom (congrArg (dotTruncObj m n) (by
                  rw [add_smul]; ext x; simp only [Pi.add_apply]; ring))) := by
        intro k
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
          rw [sub_smul, one_smul K, h1, smul_add, smul_smul]
          have hcomm : quantumInteger q (N : ℤ) *
              (quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ)) =
              quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ) *
              quantumInteger q (N : ℤ) := by ring
          rw [hcomm]; abel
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
          rw [sub_smul, one_smul K, h2, smul_add, smul_smul]
          have hcomm : quantumInteger q (N : ℤ) *
              (quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ)) =
              quantumInteger q ((A' + 1 : ℕ) : ℤ) * quantumInteger q ((N + 1 : ℕ) : ℤ) *
              quantumInteger q (N : ℤ) := by ring
          rw [hcomm]; abel
        rw [hsq] at h3
        exact smul_right_injective _ hprod_ne h3

end DotTruncRelations

/-! ### 3. Lusztig's $T''_{i,-1}$, Lemma 6.1.1 (`le:singlesum`), and $T_i$ -/

section LusztigT

variable {K : Type u} [Field K] {q : K}

/-- Lusztig's braiding element $T''_{i,-1} \mathbf{1}_{\underline{k}} \in
\mathbf{1}_{s_i(\underline{k})} \dot{U}^n(\mathfrak{gl}_m) \mathbf{1}_{\underline{k}}$
(Eq. (6.2) `eq:temp3` of `arXiv:1210.6437v4`). -/
def lusztigT'' {q : K} {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n (swapWeight i k) :=
  ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
    if h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i then
      ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ))) •
        (dotTruncE i c k ≫
          dotTruncF i b (k + c • simpleRoot i) ≫
          dotTruncE i a (k + c • simpleRoot i - b • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_triple i k h)))
    else 0

/-- Single-sum `F E` expression for $T''_{i,-1}$ over `range (N + 1)`. -/
def lusztigT''SingleFE {q : K} {m n : ℕ} (N : ℕ) (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n (swapWeight i k) :=
  ∑ A ∈ range (N + 1), ∑ B ∈ range (N + 1), if h : -(A : ℤ) + (B : ℤ) = weightPairing k i then
    ((-q) ^ (-(B : ℤ))) • (dotTruncE i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
      eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k h))) else 0

/-- Single-sum `E F` expression for $T''_{i,-1}$ over `range (N + 1)`. -/
def lusztigT''SingleEF {q : K} {m n : ℕ} (N : ℕ) (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n (swapWeight i k) :=
  ∑ A ∈ range (N + 1), ∑ B ∈ range (N + 1), if h : -(A : ℤ) + (B : ℤ) = weightPairing k i then
    ((-q) ^ (-(B : ℤ))) • (dotTruncF i B k ≫ dotTruncE i A (k - B • simpleRoot i) ≫
      eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k h))) else 0

theorem lusztigT''SingleFE_def {q : K} {m n : ℕ} (N : ℕ) (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT''SingleFE (q := q) (n := n) N i k = ∑ A ∈ range (N + 1), ∑ B ∈ range (N + 1),
      if h : -(A : ℤ) + (B : ℤ) = weightPairing k i then ((-q) ^ (-(B : ℤ))) • (dotTruncE i A k ≫
        dotTruncF i B (k + A • simpleRoot i) ≫ eqToHom (congrArg (dotTruncObj m n)
          (swapWeight_eq_add_sub i k h))) else 0 := by rfl

theorem lusztigT''SingleEF_def {q : K} {m n : ℕ} (N : ℕ) (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT''SingleEF (q := q) (n := n) N i k = ∑ A ∈ range (N + 1), ∑ B ∈ range (N + 1),
      if h : -(A : ℤ) + (B : ℤ) = weightPairing k i then ((-q) ^ (-(B : ℤ))) • (dotTruncF i B k ≫
        dotTruncE i A (k - B • simpleRoot i) ≫ eqToHom (congrArg (dotTruncObj m n)
          (swapWeight_eq_sub_add i k h))) else 0 := by rfl

theorem lusztigT''SingleFE_eq_of_ge {m n : ℕ} {N : ℕ} (hN : n ≤ N)
    (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT''SingleFE (q := q) (n := n) N i k = lusztigT''SingleFE n i k := by
  unfold lusztigT''SingleFE
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))]
  · refine sum_congr rfl fun A _ ↦ (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
      fun B _ hBn ↦ ?_).symm
    simp only [mem_range, not_lt] at hBn
    split_ifs with h
    · rw [dotTruncF_eq_zero_of_gt i (by omega), Limits.zero_comp, Limits.comp_zero, smul_zero]
    · rfl
  · intro A _ hAn
    simp only [mem_range, not_lt] at hAn
    exact Finset.sum_eq_zero fun B _ ↦ by
      split_ifs with h
      · rw [dotTruncE_eq_zero_of_gt i (by omega), Limits.zero_comp, smul_zero]
      · rfl

theorem lusztigT''SingleEF_eq_of_ge {m n : ℕ} {N : ℕ} (hN : n ≤ N)
    (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT''SingleEF (q := q) (n := n) N i k = lusztigT''SingleEF n i k := by
  unfold lusztigT''SingleEF
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))]
  · refine sum_congr rfl fun A _ ↦ (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
      fun B _ hBn ↦ ?_).symm
    simp only [mem_range, not_lt] at hBn
    split_ifs with h
    · rw [dotTruncF_eq_zero_of_gt i (by omega), Limits.zero_comp, smul_zero]
    · rfl
  · intro A _ hAn
    simp only [mem_range, not_lt] at hAn
    refine Finset.sum_eq_zero fun B _ ↦ ?_
    split_ifs with h
    · rw [dotTruncE_eq_zero_of_gt i (by omega), Limits.zero_comp, Limits.comp_zero, smul_zero]
    · rfl

/-- When $-A + B = \langle \underline{k}, \alpha_i \rangle$, $E_i^{(A)} F_i^{(B)}
\mathbf{1}_{\underline{k}} = F_i^{(B)} E_i^{(A)} \mathbf{1}_{\underline{k}}$. -/
theorem dotTrunc_switch_zero_pairing (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) {A B : ℕ}
    (h : -(A : ℤ) + (B : ℤ) = weightPairing k i) :
    dotTruncF (q := q) (n := n) i B k ≫
        dotTruncE i A (k - B • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k h)) =
      dotTruncE i A k ≫
        dotTruncF i B (k + A • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k h)) := by
  have hsw := dotTrunc_switch (q := q) (n := n) i A B k
  have htop : weightPairing k i + (A : ℤ) - (B : ℤ) = 0 := by linarith
  rw [htop] at hsw
  have hsum : ∑ t ∈ range (min A B + 1),
      qBinom q (0 : ℤ) t •
        (if ht : t ≤ A ∧ t ≤ B then
          dotTruncE (q := q) (n := n) i (A - t) k ≫
          dotTruncF i (B - t) (k + (A - t) • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (weight_switch_eq k i ht))
        else 0) =
      dotTruncE i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
        eqToHom (congrArg (dotTruncObj m n) (by
          ext j; simp only [Pi.add_apply, Pi.sub_apply]; ring)) := by
    rw [Finset.sum_eq_single 0]
    · simp [qBinom_zero_right]
    · intro t _ ht0
      have hz : (0 : ℤ) = ((0 : ℕ) : ℤ) := rfl
      rw [hz, qBinom_eq_zero_of_nat_lt hq (Nat.pos_of_ne_zero ht0), zero_smul]
    · intro h0; exact False.elim (h0 (mem_range.mpr (Nat.succ_pos _)))
  rw [hsum] at hsw
  rw [← Category.assoc, hsw]
  simp only [Category.assoc, eqToHom_trans]

theorem lusztigT''SingleEF_eq_FE (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (N : ℕ) (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT''SingleEF (q := q) (n := n) N i k = lusztigT''SingleFE N i k := by
  unfold lusztigT''SingleEF lusztigT''SingleFE
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
  split_ifs with h
  · rw [dotTrunc_switch_zero_pairing hq i k h]
  · rfl

/-- **Lemma 6.1.1 (`le:singlesum`, `F E` form)**: in $\dot{U}^n(\mathfrak{gl}_m)$,
$T''_{i,-1} \mathbf{1}_{\underline{k}} = \sum_{-A + B = k_i - k_{i+1}} (-q)^{-B}
F_i^{(B)} E_i^{(A)} \mathbf{1}_{\underline{k}}$. -/
theorem lusztigT''_eq_single_sum_FE (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k = lusztigT''SingleFE n i k := by
  have h0 : q ≠ 0 := hq.ne_zero
  by_cases hk : IsNBounded n k
  · have hexpand : ∀ a b c : ℕ, (h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i) →
        dotTruncE (q := q) (n := n) i c k ≫
          dotTruncF i b (k + c • simpleRoot i) ≫
          dotTruncE i a (k + c • simpleRoot i - b • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_triple i k h)) =
        ∑ t ∈ range (min a b + 1),
          (qBinom q (c : ℤ) t * qBinom q ((a + c - t : ℕ) : ℤ) c) •
            (if ht : t ≤ a ∧ t ≤ b then
              dotTruncE i (a + c - t) k ≫
              dotTruncF i (b - t) (k + (a + c - t) • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k (by
                have ha : ((a + c - t : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - (t : ℤ) :=
                  Nat.cast_sub (by omega)
                have hb : ((b - t : ℕ) : ℤ) = (b : ℤ) - (t : ℤ) := Nat.cast_sub ht.2
                linarith)))
            else 0) := by
      intro a b c h
      rw [← Category.assoc (dotTruncF i b _), dotTrunc_switch i a b (k + c • simpleRoot i)]
      have htop : weightPairing (k + c • simpleRoot i) i + (a : ℤ) - (b : ℤ) = (c : ℤ) := by
        rw [weightPairing_add_simpleRoot]; linarith
      rw [htop, Preadditive.sum_comp, Preadditive.comp_sum]
      refine sum_congr rfl fun t _ ↦ ?_
      rw [Linear.smul_comp, Linear.comp_smul]
      split_ifs with ht
      · have hE := dotTrunc_div_E (q := q) (n := n) i c (a - t) k
        have hsum_eq : c + (a - t) = a + c - t := by omega
        have hbin_eq : qBinom q ((c + (a - t) : ℕ) : ℤ) c = qBinom q ((a + c - t : ℕ) : ℤ) c := by
          rw [hsum_eq]
        rw [hbin_eq] at hE
        have hE' : dotTruncE (q := q) (n := n) i c k ≫
            dotTruncE i (a - t) (k + c • simpleRoot i) =
            qBinom q ((a + c - t : ℕ) : ℤ) c •
              (dotTruncE i (a + c - t) k ≫
                eqToHom (congrArg (dotTruncObj m n) (by
                  ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
                  rw [Nat.cast_sub ht.1, Nat.cast_sub (show t ≤ a + c by omega), Nat.cast_add]
                  ring))) := by
          rw [hE, ← dotTruncE_cast i hsum_eq k, Category.assoc, eqToHom_trans]
        rw [← Category.assoc (dotTruncE i c k), ← Category.assoc (dotTruncE i c k), hE',
          Linear.smul_comp, Linear.smul_comp, smul_smul, Category.assoc, Category.assoc]
        congr 1
        have hEqW : k + (a + c - t) • simpleRoot i =
            k + c • simpleRoot i + (a - t) • simpleRoot i := by
          ext x; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
          rw [Nat.cast_sub ht.1, Nat.cast_sub (show t ≤ a + c by omega), Nat.cast_add]; ring
        simp only [Category.assoc]
        rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hEqW)),
          eqToHom_comp_dotTruncF i (b - t) hEqW]
        simp only [Category.assoc, eqToHom_trans]
      · simp
    unfold lusztigT'' lusztigT''SingleFE
    have h4 :
        ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
          (if h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i then
            ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ))) •
              (dotTruncE (q := q) (n := n) i c k ≫
                dotTruncF i b (k + c • simpleRoot i) ≫
                dotTruncE i a (k + c • simpleRoot i - b • simpleRoot i) ≫
                eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_triple i k h)))
          else 0) =
        ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
          if hAB : -(A : ℤ) + (B : ℤ) = weightPairing k i then
            (∑ c ∈ range (A + 1), ∑ t ∈ range (c + 1),
              (-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
                qBinom q (c : ℤ) t * qBinom q (A : ℤ) c) •
              (dotTruncE i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
                eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k hAB)))
          else 0 := by
      have hLHS_exp :
          ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1),
            (if h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i then
              ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ))) •
                (dotTruncE (q := q) (n := n) i c k ≫
                  dotTruncF i b (k + c • simpleRoot i) ≫
                  dotTruncE i a (k + c • simpleRoot i - b • simpleRoot i) ≫
                  eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_triple i k h)))
            else 0) =
          ∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
            if h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i ∧ t ≤ a ∧ t ≤ b ∧
                t ≤ c ∧ a + c - t ≤ n then
              ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ)) *
                qBinom q (c : ℤ) t * qBinom q ((a + c - t : ℕ) : ℤ) c) •
                (dotTruncE i (a + c - t) k ≫
                  dotTruncF i (b - t) (k + (a + c - t) • simpleRoot i) ≫
                  eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k (by
                    have ha : ((a + c - t : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - (t : ℤ) :=
                      Nat.cast_sub (by omega)
                    have hb : ((b - t : ℕ) : ℤ) = (b : ℤ) - (t : ℤ) := Nat.cast_sub h.2.2.1
                    linarith [h.1]))))
            else 0 := by
        refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ sum_congr rfl fun c hc ↦ ?_
        simp only [mem_range] at ha hb hc
        by_cases h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i
        · simp only [h, ↓reduceDIte, hexpand a b c h, Finset.smul_sum]
          rw [← Finset.sum_subset (Finset.range_mono (show min a b + 1 ≤ n + 1 by omega))]
          · refine sum_congr rfl fun t ht ↦ ?_
            simp only [mem_range] at ht
            have htab : t ≤ a ∧ t ≤ b := ⟨by omega, by omega⟩
            simp only [htab, true_and, and_self, ↓reduceDIte, smul_smul, mul_assoc]
            split_ifs with hcond
            · rfl
            · by_cases htc : t ≤ c
              · have hAn : n < a + c - t := by
                  by_contra hle
                  exact hcond ⟨htc, Nat.le_of_not_lt hle⟩
                rw [dotTruncE_eq_zero_of_gt i hAn, Limits.zero_comp, smul_zero]
              · rw [qBinom_eq_zero_of_nat_lt hq (by omega), zero_mul, mul_zero, mul_zero,
                  zero_smul]
          · intro t _ ht
            simp only [mem_range, not_lt] at ht
            split_ifs with hcond
            · omega
            · rfl
        · simp [h]
      rw [hLHS_exp]
      have hRHS_exp :
          ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1),
            (if hAB : -(A : ℤ) + (B : ℤ) = weightPairing k i then
              (∑ c ∈ range (A + 1), ∑ t ∈ range (c + 1),
                (-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
                  qBinom q (c : ℤ) t * qBinom q (A : ℤ) c) •
                (dotTruncE (q := q) (n := n) i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
                  eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k hAB)))
            else 0) =
          ∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
            if h : -(A : ℤ) + (B : ℤ) = weightPairing k i ∧ t ≤ c ∧ c ≤ A ∧ B + t ≤ n then
              ((-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
                qBinom q (c : ℤ) t * qBinom q (A : ℤ) c) •
                (dotTruncE i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
                  eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k h.1)))
            else 0 := by
        refine sum_congr rfl fun A hA ↦ sum_congr rfl fun B hB ↦ ?_
        simp only [mem_range] at hA hB
        by_cases hAB : -(A : ℤ) + (B : ℤ) = weightPairing k i
        · simp only [hAB, true_and, ↓reduceDIte, Finset.sum_smul]
          by_cases hkA : IsNBounded n (k + A • simpleRoot i)
          · have hBA_le : B + A ≤ n := by
              have h1 := hkA ⟨i.1, by omega⟩
              have h2 := hkA ⟨i.1 + 1, by omega⟩
              simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
                ↓reduceIte, show ¬ (i.1 + 1 = i.1) by omega] at h1 h2
              simp only [weightPairing] at hAB
              omega
            rw [← Finset.sum_subset (Finset.range_mono (show A + 1 ≤ n + 1 by omega))]
            · refine sum_congr rfl fun c hc ↦ ?_
              simp only [mem_range] at hc
              rw [← Finset.sum_subset (Finset.range_mono (show c + 1 ≤ n + 1 by omega))]
              · refine sum_congr rfl fun t ht ↦ ?_
                simp only [mem_range] at ht
                split_ifs with hcond
                · rfl
                · exfalso; exact hcond ⟨by omega, by omega, by omega⟩
              · intro t _ ht
                simp only [mem_range, not_lt] at ht
                split_ifs with hcond
                · omega
                · rfl
            · intro c _ hc
              simp only [mem_range, not_lt] at hc
              refine Finset.sum_eq_zero fun t _ ↦ ?_
              split_ifs with hcond
              · omega
              · rfl
          · have hE0 : dotTruncE (q := q) (n := n) i A k = 0 :=
              dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hkA _
            simp [hE0]
        · simp [hAB]
      rw [hRHS_exp]
      let S := (range (n + 1) ×ˢ range (n + 1)) ×ˢ (range (n + 1) ×ˢ range (n + 1))
      have hfoldL :
          (∑ a ∈ range (n + 1), ∑ b ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
            if h : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i ∧ t ≤ a ∧ t ≤ b ∧
                t ≤ c ∧ a + c - t ≤ n then
              ((-1 : K) ^ b * q ^ ((a : ℤ) * (c : ℤ) - (b : ℤ)) *
                qBinom q (c : ℤ) t * qBinom q ((a + c - t : ℕ) : ℤ) c) •
                (dotTruncE (q := q) (n := n) i (a + c - t) k ≫
                  dotTruncF i (b - t) (k + (a + c - t) • simpleRoot i) ≫
                  eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k (by
                    have ha : ((a + c - t : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - (t : ℤ) :=
                      Nat.cast_sub (by omega)
                    have hb : ((b - t : ℕ) : ℤ) = (b : ℤ) - (t : ℤ) := Nat.cast_sub h.2.2.1
                    linarith [h.1]))))
            else 0) =
          ∑ p ∈ S.filter (fun p ↦ -(p.1.1 : ℤ) + (p.1.2 : ℤ) - (p.2.1 : ℤ) = weightPairing k i ∧
              p.2.2 ≤ p.1.1 ∧ p.2.2 ≤ p.1.2 ∧ p.2.2 ≤ p.2.1 ∧ p.1.1 + p.2.1 - p.2.2 ≤ n),
            if h : -(p.1.1 : ℤ) + (p.1.2 : ℤ) - (p.2.1 : ℤ) = weightPairing k i ∧
                p.2.2 ≤ p.1.1 ∧ p.2.2 ≤ p.1.2 ∧ p.2.2 ≤ p.2.1 ∧ p.1.1 + p.2.1 - p.2.2 ≤ n then
              ((-1 : K) ^ p.1.2 * q ^ ((p.1.1 : ℤ) * (p.2.1 : ℤ) - (p.1.2 : ℤ)) *
                qBinom q (p.2.1 : ℤ) p.2.2 * qBinom q ((p.1.1 + p.2.1 - p.2.2 : ℕ) : ℤ) p.2.1) •
                (dotTruncE i (p.1.1 + p.2.1 - p.2.2) k ≫
                  dotTruncF i (p.1.2 - p.2.2) (k + (p.1.1 + p.2.1 - p.2.2) • simpleRoot i) ≫
                  eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k (by
                    have ha : ((p.1.1 + p.2.1 - p.2.2 : ℕ) : ℤ) =
                        (p.1.1 : ℤ) + (p.2.1 : ℤ) - (p.2.2 : ℤ) := Nat.cast_sub (by omega)
                    have hb : ((p.1.2 - p.2.2 : ℕ) : ℤ) = (p.1.2 : ℤ) - (p.2.2 : ℤ) :=
                      Nat.cast_sub h.2.2.1
                    linarith [h.1]))))
            else 0 := by
        rw [Finset.sum_filter]
        simp only [S, Finset.sum_product]
        refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦
          sum_congr rfl fun c _ ↦ sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> rfl
      have hfoldR :
          (∑ A ∈ range (n + 1), ∑ B ∈ range (n + 1), ∑ c ∈ range (n + 1), ∑ t ∈ range (n + 1),
            if h : -(A : ℤ) + (B : ℤ) = weightPairing k i ∧ t ≤ c ∧ c ≤ A ∧ B + t ≤ n then
              ((-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
                qBinom q (c : ℤ) t * qBinom q (A : ℤ) c) •
                (dotTruncE (q := q) (n := n) i A k ≫ dotTruncF i B (k + A • simpleRoot i) ≫
                  eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k h.1)))
            else 0) =
          ∑ p ∈ S.filter (fun p ↦ -(p.1.1 : ℤ) + (p.1.2 : ℤ) = weightPairing k i ∧
              p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1.1 ∧ p.1.2 + p.2.2 ≤ n),
            if h : -(p.1.1 : ℤ) + (p.1.2 : ℤ) = weightPairing k i ∧
                p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ p.1.1 ∧ p.1.2 + p.2.2 ≤ n then
              ((-1 : K) ^ (p.1.2 + p.2.2) *
                q ^ (((p.1.1 - p.2.1 + p.2.2 : ℕ) : ℤ) * (p.2.1 : ℤ) -
                  ((p.1.2 + p.2.2 : ℕ) : ℤ)) *
                qBinom q (p.2.1 : ℤ) p.2.2 * qBinom q (p.1.1 : ℤ) p.2.1) •
                (dotTruncE i p.1.1 k ≫ dotTruncF i p.1.2 (k + p.1.1 • simpleRoot i) ≫
                  eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k h.1)))
            else 0 := by
        rw [Finset.sum_filter]
        simp only [S, Finset.sum_product]
        refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦
          sum_congr rfl fun c _ ↦ sum_congr rfl fun t _ ↦ ?_
        split_ifs <;> rfl
      rw [hfoldL, hfoldR]
      refine Finset.sum_bij (fun p _ ↦ ((p.1.1 + p.2.1 - p.2.2, p.1.2 - p.2.2), (p.2.1, p.2.2)))
        ?_ ?_ ?_ ?_
      · intro ⟨⟨a, b⟩, ⟨c, t⟩⟩ hp
        simp only [S, mem_filter, mem_product, mem_range] at hp ⊢
        rcases hp with ⟨⟨⟨ha, hb⟩, ⟨hc, ht⟩⟩, hpair, hta, htb, htc, hAn⟩
        refine ⟨⟨⟨by omega, by omega⟩, ⟨hc, ht⟩⟩, ?_, htc, by omega, by omega⟩
        have h1 : ((a + c - t : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - (t : ℤ) := Nat.cast_sub (by omega)
        have h2 : ((b - t : ℕ) : ℤ) = (b : ℤ) - (t : ℤ) := Nat.cast_sub htb
        linarith
      · intro ⟨⟨a₁, b₁⟩, ⟨c₁, t₁⟩⟩ hp₁ ⟨⟨a₂, b₂⟩, ⟨c₂, t₂⟩⟩ hp₂ heq
        simp only [S, mem_filter, mem_product, mem_range] at hp₁ hp₂
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨hA, hB⟩, ⟨hc, ht⟩⟩
        subst hc; subst ht
        have ha : a₁ = a₂ := by omega
        have hb : b₁ = b₂ := by omega
        subst ha; subst hb; rfl
      · intro ⟨⟨A, B⟩, ⟨c, t⟩⟩ hp
        simp only [S, mem_filter, mem_product, mem_range] at hp
        rcases hp with ⟨⟨⟨hA, hB⟩, ⟨hc, ht⟩⟩, hpair, htc, hcA, hBt⟩
        refine ⟨((A - c + t, B + t), (c, t)), ?_, ?_⟩
        · simp only [S, mem_filter, mem_product, mem_range]
          refine ⟨⟨⟨by omega, by omega⟩, ⟨hc, ht⟩⟩, ?_, by omega, by omega, htc, by omega⟩
          have h1 : ((A - c + t : ℕ) : ℤ) = (A : ℤ) - (c : ℤ) + (t : ℤ) := by
            rw [Nat.cast_add, Nat.cast_sub hcA]
          have h2 : ((B + t : ℕ) : ℤ) = (B : ℤ) + (t : ℤ) := Nat.cast_add B t
          linarith
        · ext <;> dsimp <;> omega
      · intro ⟨⟨a, b⟩, ⟨c, t⟩⟩ hp
        simp only [S, mem_filter, mem_product, mem_range] at hp
        rcases hp with ⟨⟨⟨ha, hb⟩, ⟨hc, ht⟩⟩, hpair, hta, htb, htc, hAn⟩
        have h1 : -(a : ℤ) + (b : ℤ) - (c : ℤ) = weightPairing k i ∧
            t ≤ a ∧ t ≤ b ∧ t ≤ c ∧ a + c - t ≤ n := ⟨hpair, hta, htb, htc, hAn⟩
        have h2 : -((a + c - t : ℕ) : ℤ) + ((b - t : ℕ) : ℤ) = weightPairing k i ∧
            t ≤ c ∧ c ≤ a + c - t ∧ b - t + t ≤ n := by
          refine ⟨?_, htc, by omega, by omega⟩
          have ha' : ((a + c - t : ℕ) : ℤ) = (a : ℤ) + (c : ℤ) - (t : ℤ) := Nat.cast_sub (by omega)
          have hb' : ((b - t : ℕ) : ℤ) = (b : ℤ) - (t : ℤ) := Nat.cast_sub htb
          linarith
        dsimp only
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
        congr 1
        rw [show a + c - t - c + t = a by omega, Nat.sub_add_cancel htb]
    rw [h4]
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
    split_ifs with hAB
    · congr 1
      have hinner : ∀ c ∈ range (A + 1),
          ∑ t ∈ range (c + 1),
            (-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
              qBinom q (c : ℤ) t * qBinom q (A : ℤ) c =
          if c = 0 then (-q) ^ (-(B : ℤ)) else 0 := by
        intro c hc
        simp only [mem_range] at hc
        have hfac :
            ∑ t ∈ range (c + 1),
              (-1 : K) ^ (B + t) * q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) *
                qBinom q (c : ℤ) t * qBinom q (A : ℤ) c =
            ((-1 : K) ^ B * q ^ (((A - c : ℕ) : ℤ) * (c : ℤ) - (B : ℤ)) * qBinom q (A : ℤ) c) *
              ∑ t ∈ range (c + 1),
                (-1 : K) ^ t * q ^ (((c : ℤ) - 1) * (t : ℤ)) * qBinom q (c : ℤ) t := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun t _ ↦ ?_
          have hpow1 : (-1 : K) ^ (B + t) = (-1 : K) ^ B * (-1 : K) ^ t := pow_add _ B t
          have hpowq : q ^ (((A - c + t : ℕ) : ℤ) * (c : ℤ) - ((B + t : ℕ) : ℤ)) =
              q ^ (((A - c : ℕ) : ℤ) * (c : ℤ) - (B : ℤ)) *
                q ^ (((c : ℤ) - 1) * (t : ℤ)) := by
            rw [← zpow_add₀ h0]; congr 1; push_cast; ring
          rw [hpow1, hpowq]; ring
        rw [hfac, qBinom_alt_sum hq c]
        split_ifs with hc0
        · subst hc0
          simp only [Nat.cast_zero, mul_zero, zero_sub, qBinom_zero_right, mul_one]
          have hnegB : (-1 : K) ^ (-(B : ℤ)) = (-1 : K) ^ B := by
            rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]
          rw [neg_eq_neg_one_mul q, mul_zpow, hnegB]
        · ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      simp
    · rfl
  · exact (dotTrunc_hom_eq_zero_of_not_isNBounded_src hk _).trans
      (dotTrunc_hom_eq_zero_of_not_isNBounded_src hk _).symm

/-- **Lemma 6.1.1 (`le:singlesum`, `E F` form)**:
$T''_{i,-1} \mathbf{1}_{\underline{k}} = \sum_{-A + B = k_i - k_{i+1}} (-q)^{-B}
E_i^{(A)} F_i^{(B)} \mathbf{1}_{\underline{k}}$. -/
theorem lusztigT''_eq_single_sum (hq : IsGenericQuantumParameter q) {m n : ℕ}
    (i : Fin (m - 1)) (k : GlWeight m) :
    lusztigT'' (q := q) (n := n) i k = lusztigT''SingleEF n i k := by
  rw [lusztigT''_eq_single_sum_FE hq i k, lusztigT''SingleEF_eq_FE hq n i k]

/-- The rescaled braiding generator $T_i \mathbf{1}_{\underline{k}} =
(-1)^{k_i + k_i k_{i+1}} q^{k_i} v^{-k_i k_{i+1}} T''_{i,-1} \mathbf{1}_{\underline{k}}$
(§6.1 of `arXiv:1210.6437v4`, with $v = q^{1/n}$). -/
def braidGenT {u : Kˣ} (v : Kˣ) {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    dotTruncObj (q := (u : K)) m n k ⟶ dotTruncObj m n (swapWeight i k) :=
  ((-1 : K) ^ (k ⟨i.1, by omega⟩ + k ⟨i.1, by omega⟩ * k ⟨i.1 + 1, by omega⟩) *
    (u : K) ^ (k ⟨i.1, by omega⟩) *
    (v : K) ^ (-(k ⟨i.1, by omega⟩ * k ⟨i.1 + 1, by omega⟩))) •
    lusztigT'' (q := (u : K)) (n := n) i k

theorem braidGenT_def {u : Kˣ} (v : Kˣ) {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    braidGenT (u := u) v (n := n) i k =
      ((-1 : K) ^ (k ⟨i.1, by omega⟩ + k ⟨i.1, by omega⟩ * k ⟨i.1 + 1, by omega⟩) *
        (u : K) ^ (k ⟨i.1, by omega⟩) *
        (v : K) ^ (-(k ⟨i.1, by omega⟩ * k ⟨i.1 + 1, by omega⟩))) •
        lusztigT'' (q := (u : K)) (n := n) i k := by rfl

/-- Specialization of $T_i \mathbf{1}_{\underline{k}}$ when $k_i = 0$:
$T_i \mathbf{1}_{\underline{k}} = E_i^{(k_{i+1})} \mathbf{1}_{\underline{k}}$. -/
theorem braidGenT_zero_left {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (hk : IsNBounded n k)
    (hk0 : k ⟨i.1, by omega⟩ = 0) :
    braidGenT (u := u) v (n := n) i k =
      dotTruncE i (k ⟨i.1 + 1, by omega⟩).toNat k ≫
        eqToHom (congrArg (dotTruncObj m n) (by
          have hl_nn : 0 ≤ k ⟨i.1 + 1, by omega⟩ := (hk ⟨i.1 + 1, by omega⟩).1
          have hpair : -((k ⟨i.1 + 1, by omega⟩).toNat : ℤ) + (0 : ℕ) = weightPairing k i := by
            simp [weightPairing, hk0, Int.toNat_of_nonneg hl_nn]
          simpa only [zero_smul, sub_zero] using swapWeight_eq_add_sub i k hpair)) := by
  have hl_nn : 0 ≤ k ⟨i.1 + 1, by omega⟩ := (hk ⟨i.1 + 1, by omega⟩).1
  have hl_le : (k ⟨i.1 + 1, by omega⟩).toNat ≤ n := by
    have h := (hk ⟨i.1 + 1, by omega⟩).2; omega
  unfold braidGenT
  simp only [hk0, zero_mul, add_zero, neg_zero, zpow_zero, mul_one, one_smul]
  rw [lusztigT''_eq_single_sum hq]
  unfold lusztigT''SingleEF
  rw [Finset.sum_eq_single (k ⟨i.1 + 1, by omega⟩).toNat]
  · rw [Finset.sum_eq_single 0]
    · have hpair : -((k ⟨i.1 + 1, by omega⟩).toNat : ℤ) + ((0 : ℕ) : ℤ) = weightPairing k i := by
        simp [weightPairing, hk0, Int.toNat_of_nonneg hl_nn]
      rw [dite_eq_left_of_eq_true (eq_true hpair)]
      simp only [Nat.cast_zero, neg_zero, zpow_zero, one_smul]
      have h1 : k - 0 • simpleRoot i = k := by simp
      have h2 : k + (k ⟨i.1 + 1, by omega⟩).toNat • simpleRoot i = swapWeight i k := by
        rw [← swapWeight_eq_sub_add i k hpair, h1]
      calc dotTruncF (q := (u : K)) (n := n) i 0 k ≫
            dotTruncE i (k ⟨i.1 + 1, by omega⟩).toNat (k - 0 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k hpair))
          = (dotTruncF i 0 k ≫ eqToHom (congrArg (dotTruncObj m n) h1)) ≫
              dotTruncE i (k ⟨i.1 + 1, by omega⟩).toNat k ≫
              eqToHom (congrArg (dotTruncObj m n) h2) := by
            rw [Category.assoc, ← Category.assoc (eqToHom (congrArg _ h1)),
              eqToHom_comp_dotTruncE i _ h1, Category.assoc, eqToHom_trans]
        _ = _ := by rw [dotTruncF_zero, Category.id_comp]
    · intro b _ hb0
      split_ifs with h
      · have hnot : ¬ IsNBounded n (k - b • simpleRoot i) := by
          intro hbd
          have h1 := (hbd ⟨i.1, by omega⟩).1
          simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
            ↓reduceIte, hk0] at h1
          omega
        rw [dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hnot (dotTruncF i b k),
          Limits.zero_comp, smul_zero]
      · rfl
    · intro h0; exact False.elim (h0 (mem_range.mpr (Nat.succ_pos _)))
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with h
    · cases b with
      | zero =>
        simp only [weightPairing, hk0, Nat.cast_zero, add_zero, zero_sub, neg_inj] at h
        exact False.elim (ha (by omega))
      | succ b' =>
        have hnot : ¬ IsNBounded n (k - (b' + 1) • simpleRoot i) := by
          intro hbd
          have h1 := (hbd ⟨i.1, by omega⟩).1
          simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
            ↓reduceIte, hk0] at h1
          omega
        rw [dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hnot (dotTruncF i (b' + 1) k),
          Limits.zero_comp, smul_zero]
    · rfl
  · intro hmem; exact False.elim (hmem (mem_range.mpr (by omega)))

/-- Specialization of $T_i \mathbf{1}_{\underline{k}}$ when $k_{i+1} = 0$:
$T_i \mathbf{1}_{\underline{k}} = F_i^{(k_i)} \mathbf{1}_{\underline{k}}$. -/
theorem braidGenT_zero_right {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (hk : IsNBounded n k)
    (hk1 : k ⟨i.1 + 1, by omega⟩ = 0) :
    braidGenT (u := u) v (n := n) i k =
      dotTruncF i (k ⟨i.1, by omega⟩).toNat k ≫
        eqToHom (congrArg (dotTruncObj m n) (by
          have ha_nn : 0 ≤ k ⟨i.1, by omega⟩ := (hk ⟨i.1, by omega⟩).1
          have hpair : -(0 : ℕ) + ((k ⟨i.1, by omega⟩).toNat : ℤ) = weightPairing k i := by
            simp [weightPairing, hk1, Int.toNat_of_nonneg ha_nn]
          simpa only [zero_smul, add_zero] using swapWeight_eq_sub_add i k hpair)) := by
  have ha_nn : 0 ≤ k ⟨i.1, by omega⟩ := (hk ⟨i.1, by omega⟩).1
  have ha_le : (k ⟨i.1, by omega⟩).toNat ≤ n := by
    have h := (hk ⟨i.1, by omega⟩).2; omega
  have hu : (u : K) ≠ 0 := u.ne_zero
  unfold braidGenT
  simp only [hk1, mul_zero, add_zero, neg_zero, zpow_zero, mul_one]
  rw [lusztigT''_eq_single_sum_FE hq]
  unfold lusztigT''SingleFE
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single (k ⟨i.1, by omega⟩).toNat]
    · have hpair : -((0 : ℕ) : ℤ) + ((k ⟨i.1, by omega⟩).toNat : ℤ) = weightPairing k i := by
        simp [weightPairing, hk1, Int.toNat_of_nonneg ha_nn]
      rw [dite_eq_left_of_eq_true (eq_true hpair), smul_smul]
      have hsc : (-1 : K) ^ k ⟨i.1, by omega⟩ * (u : K) ^ k ⟨i.1, by omega⟩ *
          (-(u : K)) ^ (-((k ⟨i.1, by omega⟩).toNat : ℤ)) = 1 := by
        rw [Int.toNat_of_nonneg ha_nn]
        have hmul : (-1 : K) ^ k ⟨i.1, by omega⟩ * (u : K) ^ k ⟨i.1, by omega⟩ =
            (-(u : K)) ^ k ⟨i.1, by omega⟩ := by
          rw [neg_eq_neg_one_mul (u : K), mul_zpow]
        rw [hmul, ← zpow_add₀ (neg_ne_zero.mpr hu), add_neg_cancel, zpow_zero]
      rw [hsc, one_smul]
      have h1 : k + 0 • simpleRoot i = k := by simp
      have h2 : k - (k ⟨i.1, by omega⟩).toNat • simpleRoot i = swapWeight i k := by
        rw [← swapWeight_eq_add_sub i k hpair, h1]
      calc dotTruncE (q := (u : K)) (n := n) i 0 k ≫
            dotTruncF i (k ⟨i.1, by omega⟩).toNat (k + 0 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_add_sub i k hpair))
          = (dotTruncE i 0 k ≫ eqToHom (congrArg (dotTruncObj m n) h1)) ≫
              dotTruncF i (k ⟨i.1, by omega⟩).toNat k ≫
              eqToHom (congrArg (dotTruncObj m n) h2) := by
            rw [Category.assoc, ← Category.assoc (eqToHom (congrArg _ h1)),
              eqToHom_comp_dotTruncF i _ h1, Category.assoc, eqToHom_trans]
        _ = _ := by rw [dotTruncE_zero, Category.id_comp]
    · intro b _ hb
      split_ifs with h
      · simp only [weightPairing, hk1, Nat.cast_zero, neg_zero, zero_add, sub_zero] at h
        exact False.elim (hb (by omega))
      · rfl
    · intro hmem; exact False.elim (hmem (mem_range.mpr (by omega)))
  · intro a _ ha0
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    split_ifs with h
    · have hnot : ¬ IsNBounded n (k + a • simpleRoot i) := by
        intro hbd
        have h1 := (hbd ⟨i.1 + 1, by omega⟩).1
        simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
          show ¬ (i.1 + 1 = i.1) by omega, ↓reduceIte, hk1] at h1
        omega
      rw [dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hnot (dotTruncE i a k),
        Limits.zero_comp, smul_zero]
    · rfl
  · intro h0; exact False.elim (h0 (mem_range.mpr (Nat.succ_pos _)))

/-- Specialization of $T_i \mathbf{1}_{\underline{k}}$ when $k_i = k_{i+1} = 1$:
$T_i \mathbf{1}_{\underline{k}} = u v^{-1} (\mathbf{1}_{\underline{k}} - u^{-1} E_i F_i
\mathbf{1}_{\underline{k}})$. -/
theorem braidGenT_one_one {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) (v : Kˣ)
    {m n : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (hk : IsNBounded n k)
    (hk0 : k ⟨i.1, by omega⟩ = 1) (hk1 : k ⟨i.1 + 1, by omega⟩ = 1) :
    braidGenT (u := u) v (n := n) i k =
      ((u : K) * (v : K)⁻¹) •
        (eqToHom (congrArg (dotTruncObj m n) (by
            ext j; simp only [swapWeight]
            by_cases h0 : (j : ℕ) = i.1
            · rw [show j = ⟨i.1, by omega⟩ from Fin.ext h0]; simp [hk0, hk1]
            · by_cases h1 : (j : ℕ) = i.1 + 1
              · rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext h1]
                simp [hk0, hk1]
              · simp only [h0, h1, ↓reduceIte])) -
          (u : K)⁻¹ • (dotTruncF i 1 k ≫ dotTruncE i 1 (k - 1 • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (by
              have hpair : -((1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = weightPairing k i := by
                simp [weightPairing, hk0, hk1]
              exact swapWeight_eq_sub_add i k hpair)))) := by
  have hn1 : 1 ≤ n := by have h := (hk ⟨i.1, by omega⟩).2; omega
  have hpair0 : weightPairing k i = 0 := by simp [weightPairing, hk0, hk1]
  unfold braidGenT
  have hsc : (-1 : K) ^ (k ⟨i.1, by omega⟩ + k ⟨i.1, by omega⟩ * k ⟨i.1 + 1, by omega⟩) *
      (u : K) ^ k ⟨i.1, by omega⟩ *
      (v : K) ^ (-(k ⟨i.1, by omega⟩ * k ⟨i.1 + 1, by omega⟩)) = (u : K) * (v : K)⁻¹ := by
    simp only [hk0, hk1, mul_one, zpow_one, zpow_neg_one]
    have h2 : (-1 : K) ^ ((1 : ℤ) + 1) = 1 := by norm_num
    rw [h2, one_mul]
  rw [hsc]
  congr 1
  rw [lusztigT''_eq_single_sum hq]
  unfold lusztigT''SingleEF
  have hinner : ∀ a ∈ range (n + 1),
      (∑ b ∈ range (n + 1),
        if h : -(a : ℤ) + (b : ℤ) = weightPairing k i then
          ((-(u : K)) ^ (-(b : ℤ))) •
            (dotTruncF (q := (u : K)) (n := n) i b k ≫
              dotTruncE i a (k - b • simpleRoot i) ≫
              eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k h)))
        else 0) =
      if ha : a ≤ 1 then
        ((-(u : K)) ^ (-(a : ℤ))) •
          (dotTruncF i a k ≫ dotTruncE i a (k - a • simpleRoot i) ≫
            eqToHom (congrArg (dotTruncObj m n) (swapWeight_eq_sub_add i k (by rw [hpair0]; ring))))
      else 0 := by
    intro a ha
    simp only [mem_range] at ha
    rw [Finset.sum_eq_single a]
    · have hpair_a : -(a : ℤ) + (a : ℤ) = weightPairing k i := by rw [hpair0]; ring
      simp only [hpair_a, ↓reduceDIte]
      split_ifs with ha1
      · rfl
      · have hnot : ¬ IsNBounded n (k - a • simpleRoot i) := by
          intro hbd
          have h1 := (hbd ⟨i.1, by omega⟩).1
          simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
            ↓reduceIte, hk0] at h1
          omega
        rw [dotTrunc_hom_eq_zero_of_not_isNBounded_tgt hnot (dotTruncF i a k),
          Limits.zero_comp, smul_zero]
    · intro b _ hba
      split_ifs with h
      · rw [hpair0] at h; exact False.elim (hba (by omega))
      · rfl
    · intro hmem; exact False.elim (hmem (mem_range.mpr ha))
  rw [Finset.sum_congr rfl hinner]
  rw [← Finset.sum_subset (Finset.range_mono (show 2 ≤ n + 1 by omega))]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_le, le_refl, ↓reduceDIte, Nat.cast_zero, neg_zero, zpow_zero, one_smul,
      Nat.cast_one, zpow_neg_one, inv_neg, neg_smul, ← sub_eq_add_neg]
    congr 1
    have hF0 : k - 0 • simpleRoot i = k := by simp
    have hE0 : k + 0 • simpleRoot i = k := by simp
    have hswap0 : k = swapWeight i k := by
      ext j; simp only [swapWeight]
      by_cases h0 : (j : ℕ) = i.1
      · rw [show j = ⟨i.1, by omega⟩ from Fin.ext h0]; simp [hk0, hk1]
      · by_cases h1 : (j : ℕ) = i.1 + 1
        · rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext h1]; simp [hk0, hk1]
        · simp only [h0, h1, ↓reduceIte]
    have h00 : k - 0 • simpleRoot i + 0 • simpleRoot i = swapWeight i k := by
      simpa only [hF0, hE0] using hswap0
    calc dotTruncF (q := (u : K)) (n := n) i 0 k ≫ dotTruncE i 0 (k - 0 • simpleRoot i) ≫
          eqToHom (congrArg (dotTruncObj m n) h00)
        = (dotTruncF i 0 k ≫ eqToHom (congrArg (dotTruncObj m n) hF0)) ≫
            (dotTruncE i 0 k ≫ eqToHom (congrArg (dotTruncObj m n) hE0)) ≫
            eqToHom (congrArg (dotTruncObj m n) hswap0) := by
          simp only [Category.assoc]
          rw [← Category.assoc (eqToHom (congrArg (dotTruncObj m n) hF0)),
            eqToHom_comp_dotTruncE i 0 hF0]
          simp only [Category.assoc, eqToHom_trans]
      _ = _ := by rw [dotTruncF_zero, dotTruncE_zero, Category.id_comp, Category.id_comp]
  · intro a _ ha
    simp only [mem_range, not_lt] at ha
    simp [show ¬ (a ≤ 1) by omega]

end LusztigT

end Papers.arxiv_1210_6437

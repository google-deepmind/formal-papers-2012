/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Papers.arxiv_1210_6437.BraidingRepCat

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Quantum Integer Identities and Serre Relations in $\dot{U}^n(\mathfrak{gl}_m)$

Formalizes the quantum integer / $q$-binomial identities, weight reflections `swapWeight`,
the free-endpoint divided powers `DotUqGlTrunc.divE`, `DotUqGlTrunc.divF`, and their
divided-power and generalized Serre relations (`DotUqGlTrunc.divE_serre_right`,
`DotUqGlTrunc.divE_serre_left`) in `DotUqGlTrunc K q m n` used in §6.1 of Cautis–Kamnitzer–Morrison,
*Webs and quantum skew Howe duality* (`arXiv:1210.6437v4`).

These relations are the input to Lemma 6.1.1 (`BraidingDotLusztigT`) and to the commutation
relations of $T_i$ with the generators (`BraidingDotComm`), from which Lemma 6.1.3 and hence the
braiding of $\dot{U}^n(\mathfrak{gl}_\bullet)$ in Theorem 6.2.1 are obtained.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### Weight Reflections and $\dot{U}^n(\mathfrak{gl}_m)$ Relations -/

section DotTruncRelations

variable {K : Type u} [Field K] {q : K}

/-- Simple reflection $s_i(\underline{k})$ swapping coordinates $i$ and $i+1$ of
$\underline{k} \in \mathbb{Z}^m$. -/
@[expose] def swapWeight {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) : GlWeight m :=
  fun j ↦
    if (j : ℕ) = i.val then k ⟨i.val + 1, by omega⟩
    else if (j : ℕ) = i.val + 1 then k ⟨i.val, by omega⟩
    else k j

/-- The simple reflection $s_i$ puts $k_{i+1}$ in position $i$. -/
theorem swapWeight_apply_left {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    swapWeight i k ⟨i.val, by omega⟩ = k ⟨i.val + 1, by omega⟩ := by
  simp [swapWeight]

/-- The simple reflection $s_i$ puts $k_i$ in position $i + 1$. -/
theorem swapWeight_apply_right {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    swapWeight i k ⟨i.val + 1, by omega⟩ = k ⟨i.val, by omega⟩ := by
  simp [swapWeight]

/-- The simple reflection $s_i$ fixes the entries in positions other than $i$ and $i + 1$. -/
theorem swapWeight_apply_other {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) (j : Fin m)
    (hj0 : (j : ℕ) ≠ i.val) (hj1 : (j : ℕ) ≠ i.val + 1) :
    swapWeight i k j = k j := by
  simp [swapWeight, hj0, hj1]

/-- The simple reflection is an involution: $s_i(s_i(\underline{k})) = \underline{k}$. -/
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

/-- The simple reflection $s_i$ preserves $n$-boundedness. -/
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

/-- The simple reflection $s_i$ preserves the sum of the entries of a weight. -/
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

/-- $\langle s_i(\underline{k}), \alpha_i \rangle = -\langle \underline{k}, \alpha_i \rangle$. -/
theorem weightPairing_swapWeight {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    weightPairing (swapWeight i k) i = -weightPairing k i := by
  simp only [weightPairing, swapWeight_apply_left, swapWeight_apply_right]; ring

/-- For $|i - j| = 1$, $\langle s_j(\underline{k}), \alpha_i \rangle =
\langle \underline{k}, \alpha_i \rangle + \langle \underline{k}, \alpha_j \rangle$. -/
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

/-- $\langle \underline{k} + r\alpha_i, \alpha_i \rangle =
\langle \underline{k}, \alpha_i \rangle + 2r$. -/
theorem weightPairing_add_simpleRoot {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ) :
    weightPairing (k + r • simpleRoot i) i = weightPairing k i + 2 * (r : ℤ) := by
  simp only [weightPairing, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    simpleRoot, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]; ring

/-- $\langle \underline{k} - r\alpha_i, \alpha_i \rangle =
\langle \underline{k}, \alpha_i \rangle - 2r$. -/
theorem weightPairing_sub_simpleRoot {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) (r : ℕ) :
    weightPairing (k - r • simpleRoot i) i = weightPairing k i - 2 * (r : ℤ) := by
  simp only [weightPairing, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
    simpleRoot, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]; ring

/-- $\langle \underline{k} + \alpha_i, \alpha_i \rangle =
\langle \underline{k}, \alpha_i \rangle + 2$. -/
theorem weightPairing_add_simpleRoot_self {m : ℕ} (k : GlWeight m) (i : Fin (m - 1)) :
    weightPairing (k + simpleRoot i) i = weightPairing k i + 2 := by
  simpa using weightPairing_add_simpleRoot k i 1

/-- For $|i - j| = 1$, $\langle \underline{k} + \alpha_i, \alpha_j \rangle =
\langle \underline{k}, \alpha_j \rangle - 1$. -/
theorem weightPairing_add_simpleRoot_adj {m : ℕ} (k : GlWeight m) {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    weightPairing (k + 1 • simpleRoot i) j = weightPairing k j - 1 := by
  simp only [weightPairing, Pi.add_apply, one_nsmul, simpleRoot]
  rcases hadj with h | h
  · simp only [h.symm, show ¬ (i.val + 1 = i.val) by omega, show ¬ (i.val + 1 + 1 = i.val) by omega,
      Nat.succ_ne_self (i.val + 1), ↓reduceIte]; ring
  · simp only [show ¬ (j.val = i.val) by omega, show ¬ (j.val = i.val + 1) by omega, h,
      ↓reduceIte]; ring

/-- The target of the summand $E_i^{(a)} F_i^{(b)} E_i^{(c)} \mathbf{1}_{\underline{k}}$ of
Eq. (6.2) of `arXiv:1210.6437v4`: if $-a + b - c = \langle \underline{k}, \alpha_i \rangle$ then
$\underline{k} + (c - b + a)\alpha_i = s_i(\underline{k})$. -/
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

/-- If $-a + b = \langle \underline{k}, \alpha_i \rangle$ then
$\underline{k} - b\alpha_i + a\alpha_i = s_i(\underline{k})$. -/
theorem swapWeight_eq_sub_add {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {a b : ℕ}
    (h : -(a : ℤ) + (b : ℤ) = weightPairing k i) :
    k - b • simpleRoot i + a • simpleRoot i = swapWeight i k := by
  have h0 := swapWeight_eq_triple i k (a := a) (b := b) (c := 0) (by simpa using h)
  simpa only [zero_smul, add_zero] using h0

/-- If $-a + b = \langle \underline{k}, \alpha_i \rangle$ then
$\underline{k} + a\alpha_i - b\alpha_i = s_i(\underline{k})$. -/
theorem swapWeight_eq_add_sub {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) {a b : ℕ}
    (h : -(a : ℤ) + (b : ℤ) = weightPairing k i) :
    k + a • simpleRoot i - b • simpleRoot i = swapWeight i k := by
  rw [← swapWeight_eq_sub_add i k h]; abel

/-- $s_i(\underline{k} + \alpha_i) = s_i(\underline{k}) - \alpha_i$. -/
theorem swapWeight_add_simpleRoot_same {m : ℕ} (i : Fin (m - 1)) (k : GlWeight m) :
    swapWeight i k - 1 • simpleRoot i = swapWeight i (k + 1 • simpleRoot i) := by
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, one_nsmul, simpleRoot, swapWeight]
  by_cases h0 : (j : ℕ) = i.val
  · simp only [h0, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]; ring
  · by_cases h1 : (j : ℕ) = i.val + 1
    · simp only [h1, show ¬ (i.val + 1 = i.val) by omega, ↓reduceIte]; ring
    · simp only [h0, h1, ↓reduceIte]; ring

/-- For $|i - j| = 1$, $s_j(\underline{k} + \alpha_i) =
s_j(\underline{k}) + \alpha_i + \alpha_j$. -/
theorem swapWeight_add_simpleRoot_adj {m : ℕ} {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (k : GlWeight m) :
    swapWeight j k + 1 • simpleRoot i + 1 • simpleRoot j = swapWeight j (k + 1 • simpleRoot i) := by
  ext x; simp only [Pi.add_apply, one_nsmul, simpleRoot, swapWeight]
  rcases hadj with h | h
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- For $|i - j| = 1$, $s_i s_j(\underline{k} + \alpha_i) =
s_i s_j(\underline{k}) + \alpha_j$. -/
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

/-- If $-A + B = \langle \underline{k}, \alpha_i \rangle + 1$ then
$\underline{k} - B\alpha_i + A\alpha_i = s_i(\underline{k} + \alpha_i)$. -/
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

namespace DotUqGlTrunc

variable {m n : ℕ}

/-- The divided power $E_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ in
the $n$-bounded quotient $\dot{U}^n(\mathfrak{gl}_m)$ (`arXiv:1210.6437v4`, §4.1), which is zero
unless $\underline{l} = \underline{k} + r\alpha_i$. -/
@[expose] def divE (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l :=
  (toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divE i r k l)

/-- The divided power $F_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ in
the $n$-bounded quotient $\dot{U}^n(\mathfrak{gl}_m)$ (`arXiv:1210.6437v4`, §4.1), which is zero
unless $\underline{l} = \underline{k} - r\alpha_i$. -/
@[expose] def divF (i : Fin (m - 1)) (r : ℕ) (k l : GlWeight m) :
    dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l :=
  (toDotSubQuot K q m (IsNBounded n)).map (DotUqGl.divF i r k l)

/-- In $\dot{U}^n(\mathfrak{gl}_m)$, the generator
$E_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ is zero unless
$\underline{l} = \underline{k} + r\alpha_i$. -/
theorem divE_eq_zero (i : Fin (m - 1)) (r : ℕ) {k l : GlWeight m}
    (h : l ≠ k + r • simpleRoot i) : divE (q := q) (n := n) i r k l = 0 := by
  rw [divE, DotUqGl.divE_eq_zero i r h, Functor.map_zero]

/-- In $\dot{U}^n(\mathfrak{gl}_m)$, the generator
$F_i^{(r)} \mathbf{1}_{\underline{k}} : \underline{k} \to \underline{l}$ is zero unless
$\underline{l} = \underline{k} - r\alpha_i$. -/
theorem divF_eq_zero (i : Fin (m - 1)) (r : ℕ) {k l : GlWeight m}
    (h : l ≠ k - r • simpleRoot i) : divF (q := q) (n := n) i r k l = 0 := by
  rw [divF, DotUqGl.divF_eq_zero i r h, Functor.map_zero]

/-- A morphism of $\dot{U}^n(\mathfrak{gl}_m)$ out of a weight that is not $n$-bounded is zero. -/
theorem hom_eq_zero_of_not_isNBounded_left {k l : GlWeight m} (hk : ¬ IsNBounded n k)
    (f : dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) : f = 0 := by
  rw [← Category.id_comp f,
    dotTrunc_id_eq_zero_of_not_isNBounded (X := dotTruncObj (q := q) m n k) hk, Limits.zero_comp]

/-- A morphism of $\dot{U}^n(\mathfrak{gl}_m)$ into a weight that is not $n$-bounded is zero. -/
theorem hom_eq_zero_of_not_isNBounded_right {k l : GlWeight m} (hl : ¬ IsNBounded n l)
    (f : dotTruncObj (q := q) m n k ⟶ dotTruncObj m n l) : f = 0 := by
  rw [← Category.comp_id f,
    dotTrunc_id_eq_zero_of_not_isNBounded (X := dotTruncObj (q := q) m n l) hl, Limits.comp_zero]

/-- $E_i^{(r)} \mathbf{1}_{\underline{k}} = 0$ in $\dot{U}^n(\mathfrak{gl}_m)$ for $r > n$. -/
theorem divE_eq_zero_of_gt (i : Fin (m - 1)) {r : ℕ} (hr : n < r) (k l : GlWeight m) :
    divE (q := q) (n := n) i r k l = 0 := by
  by_cases hl : l = k + r • simpleRoot i
  · by_cases hk : IsNBounded n k
    · refine hom_eq_zero_of_not_isNBounded_right (fun h2 ↦ ?_) _
      have h1 := hk ⟨i.val, by omega⟩
      have h3 := h2 ⟨i.val, by omega⟩
      simp only [hl, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
        ↓reduceIte] at h3
      omega
    · exact hom_eq_zero_of_not_isNBounded_left hk _
  · exact divE_eq_zero i r hl

/-- $F_i^{(r)} \mathbf{1}_{\underline{k}} = 0$ in $\dot{U}^n(\mathfrak{gl}_m)$ for $r > n$. -/
theorem divF_eq_zero_of_gt (i : Fin (m - 1)) {r : ℕ} (hr : n < r) (k l : GlWeight m) :
    divF (q := q) (n := n) i r k l = 0 := by
  by_cases hl : l = k - r • simpleRoot i
  · by_cases hk : IsNBounded n k
    · refine hom_eq_zero_of_not_isNBounded_right (fun h2 ↦ ?_) _
      have h1 := hk ⟨i.val, by omega⟩
      have h3 := h2 ⟨i.val, by omega⟩
      simp only [hl, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
        ↓reduceIte] at h3
      omega
    · exact hom_eq_zero_of_not_isNBounded_left hk _
  · exact divF_eq_zero i r hl

/-- $E_i^{(r)} \mathbf{1}_{\underline{k}} = 0$ in $\dot{U}^n(\mathfrak{gl}_m)$ for
$r > k_{i+1}$. -/
theorem divE_eq_zero_of_lt (i : Fin (m - 1)) {r : ℕ} {k : GlWeight m}
    (hr : k ⟨i.val + 1, by omega⟩ < r) (l : GlWeight m) :
    divE (q := q) (n := n) i r k l = 0 := by
  by_cases hl : l = k + r • simpleRoot i
  · refine hom_eq_zero_of_not_isNBounded_right (fun h ↦ ?_) _
    have h1 := (h ⟨i.val + 1, by omega⟩).left
    simp only [hl, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
      ↓reduceIte, show ¬ (i.val + 1 = i.val) by omega] at h1
    omega
  · exact divE_eq_zero i r hl

/-- $F_i^{(r)} \mathbf{1}_{\underline{k}} = 0$ in $\dot{U}^n(\mathfrak{gl}_m)$ for $r > k_i$. -/
theorem divF_eq_zero_of_lt (i : Fin (m - 1)) {r : ℕ} {k : GlWeight m}
    (hr : k ⟨i.val, by omega⟩ < r) (l : GlWeight m) :
    divF (q := q) (n := n) i r k l = 0 := by
  by_cases hl : l = k - r • simpleRoot i
  · refine hom_eq_zero_of_not_isNBounded_right (fun h ↦ ?_) _
    have h1 := (h ⟨i.val, by omega⟩).left
    simp only [hl, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, simpleRoot,
      ↓reduceIte] at h1
    omega
  · exact divF_eq_zero i r hl

/-- $E_i^{(0)} \mathbf{1}_{\underline{k}} = \mathbf{1}_{\underline{k}}$. -/
@[simp]
theorem divE_zero (i : Fin (m - 1)) (k : GlWeight m) :
    divE (q := q) (n := n) i 0 k k = 𝟙 (dotTruncObj m n k) := by
  rw [divE, DotUqGl.divE_zero, CategoryTheory.Functor.map_id]

/-- $F_i^{(0)} \mathbf{1}_{\underline{k}} = \mathbf{1}_{\underline{k}}$. -/
@[simp]
theorem divF_zero (i : Fin (m - 1)) (k : GlWeight m) :
    divF (q := q) (n := n) i 0 k k = 𝟙 (dotTruncObj m n k) := by
  rw [divF, DotUqGl.divF_zero, CategoryTheory.Functor.map_id]

/-- $F_j^{(0)} E_i^{(r)} \mathbf{1}_{\underline{k}} = E_i^{(r)} \mathbf{1}_{\underline{k}}$ for
every target weight. -/
theorem divE_comp_divF_zero (i j : Fin (m - 1)) (r : ℕ) {k a : GlWeight m} (l : GlWeight m)
    (ha : a = k + r • simpleRoot i) :
    divE (q := q) (n := n) i r k a ≫ divF j 0 a l = divE i r k l := by
  subst ha
  rcases eq_or_ne l (k + r • simpleRoot i) with rfl | hl
  · rw [divF_zero, Category.comp_id]
  · rw [divE_eq_zero i r hl, divF_eq_zero j 0 (fun h ↦ hl (by simpa using h)), Limits.comp_zero]

/-- $E_j^{(0)} F_i^{(r)} \mathbf{1}_{\underline{k}} = F_i^{(r)} \mathbf{1}_{\underline{k}}$ for
every target weight. -/
theorem divF_comp_divE_zero (i j : Fin (m - 1)) (r : ℕ) {k a : GlWeight m} (l : GlWeight m)
    (ha : a = k - r • simpleRoot i) :
    divF (q := q) (n := n) i r k a ≫ divE j 0 a l = divF i r k l := by
  subst ha
  rcases eq_or_ne l (k - r • simpleRoot i) with rfl | hl
  · rw [divE_zero, Category.comp_id]
  · rw [divF_eq_zero i r hl, divE_eq_zero j 0 (fun h ↦ hl (by simpa using h)), Limits.comp_zero]

/-- Eq. (4.5) of `arXiv:1210.6437v4` for $E$ in $\dot{U}^n(\mathfrak{gl}_m)$:
$E_i^{(s)} E_i^{(r)} \mathbf{1}_{\underline{k}} =
\begin{bmatrix} r + s \\ r \end{bmatrix}_q E_i^{(r + s)} \mathbf{1}_{\underline{k}}$. -/
@[reassoc]
theorem divE_comp_divE (i : Fin (m - 1)) (r s : ℕ) {k a : GlWeight m} (l : GlWeight m)
    (ha : a = k + r • simpleRoot i) :
    divE (q := q) (n := n) i r k a ≫ divE i s a l =
      qBinom q ((r + s : ℕ) : ℤ) r • divE i (r + s) k l := by
  simp only [divE, ← Functor.map_comp, DotUqGl.divE_comp_divE i r s l ha, Functor.map_smul]

/-- Eq. (4.5) of `arXiv:1210.6437v4` for $F$ in $\dot{U}^n(\mathfrak{gl}_m)$:
$F_i^{(s)} F_i^{(r)} \mathbf{1}_{\underline{k}} =
\begin{bmatrix} r + s \\ r \end{bmatrix}_q F_i^{(r + s)} \mathbf{1}_{\underline{k}}$. -/
@[reassoc]
theorem divF_comp_divF (i : Fin (m - 1)) (r s : ℕ) {k a : GlWeight m} (l : GlWeight m)
    (ha : a = k - r • simpleRoot i) :
    divF (q := q) (n := n) i r k a ≫ divF i s a l =
      qBinom q ((r + s : ℕ) : ℤ) r • divF i (r + s) k l := by
  simp only [divF, ← Functor.map_comp, DotUqGl.divF_comp_divF i r s l ha, Functor.map_smul]

/-- $E_i E_i^{(r)} \mathbf{1}_{\underline{k}} = [r + 1]_q E_i^{(r + 1)} \mathbf{1}_{\underline{k}}$,
the case $s = 1$ of Eq. (4.5) of `arXiv:1210.6437v4`. -/
@[reassoc]
theorem divE_comp_divE_one (hq : q - q⁻¹ ≠ 0) (i : Fin (m - 1)) (r : ℕ)
    {k a : GlWeight m} (l : GlWeight m) (ha : a = k + r • simpleRoot i) :
    divE (q := q) (n := n) i r k a ≫ divE i 1 a l =
      quantumInteger q ((r + 1 : ℕ) : ℤ) • divE i (r + 1) k l := by
  have hsym := qBinom_natCast_symm q (n := r + 1) (k := 1) (by omega)
  rw [divE_comp_divE i r 1 l ha, show r + 1 - 1 = r by omega] at *
  rw [hsym, qBinom_one_right hq]

/-- $E_i^{(r)} E_i \mathbf{1}_{\underline{k}} = [r + 1]_q E_i^{(r + 1)} \mathbf{1}_{\underline{k}}$,
the case $r = 1$ of Eq. (4.5) of `arXiv:1210.6437v4`. -/
@[reassoc]
theorem divE_one_comp_divE (hq : q - q⁻¹ ≠ 0) (i : Fin (m - 1)) (r : ℕ)
    {k a : GlWeight m} (l : GlWeight m) (ha : a = k + simpleRoot i) :
    divE (q := q) (n := n) i 1 k a ≫ divE i r a l =
      quantumInteger q ((r + 1 : ℕ) : ℤ) • divE i (r + 1) k l := by
  rw [divE_comp_divE i 1 r l (by rw [one_nsmul, ha]), qBinom_one_right hq,
    Nat.add_comm 1 r]

/-- $F_i F_i^{(r)} \mathbf{1}_{\underline{k}} = [r + 1]_q F_i^{(r + 1)} \mathbf{1}_{\underline{k}}$,
the case $s = 1$ of Eq. (4.5) of `arXiv:1210.6437v4`. -/
@[reassoc]
theorem divF_comp_divF_one (hq : q - q⁻¹ ≠ 0) (i : Fin (m - 1)) (r : ℕ)
    {k a : GlWeight m} (l : GlWeight m) (ha : a = k - r • simpleRoot i) :
    divF (q := q) (n := n) i r k a ≫ divF i 1 a l =
      quantumInteger q ((r + 1 : ℕ) : ℤ) • divF i (r + 1) k l := by
  have hsym := qBinom_natCast_symm q (n := r + 1) (k := 1) (by omega)
  rw [divF_comp_divF i r 1 l ha, show r + 1 - 1 = r by omega] at *
  rw [hsym, qBinom_one_right hq]

/-- Eq. (4.1) of `arXiv:1210.6437v4` in $\dot{U}^n(\mathfrak{gl}_m)$:
$E_i^{(r)} F_i^{(s)} \mathbf{1}_{\underline{k}} =
\sum_t \begin{bmatrix} \langle \underline{k}, \alpha_i \rangle + r - s \\ t \end{bmatrix}_q
F_i^{(s-t)} E_i^{(r-t)} \mathbf{1}_{\underline{k}}$. -/
@[reassoc]
theorem divF_comp_divE (i : Fin (m - 1)) (r s : ℕ) {k a : GlWeight m} (l : GlWeight m)
    (ha : a = k - s • simpleRoot i) :
    divF (q := q) (n := n) i s k a ≫ divE i r a l =
      ∑ t ∈ range (min r s + 1),
        qBinom q (weightPairing k i + (r : ℤ) - (s : ℤ)) t •
          (divE i (r - t) k (k + (r - t) • simpleRoot i) ≫
            divF i (s - t) (k + (r - t) • simpleRoot i) l) := by
  simp only [divE, divF, ← Functor.map_comp, DotUqGl.divF_comp_divE i r s l ha, Functor.map_sum,
    Functor.map_smul]

/-- $E_i F_i^{(s + 1)} \mathbf{1}_{\underline{k}} = F_i^{(s + 1)} E_i \mathbf{1}_{\underline{k}} +
[\langle \underline{k}, \alpha_i \rangle - s]_q F_i^{(s)} \mathbf{1}_{\underline{k}}$, the case
$r = 1$ of Eq. (4.1) of `arXiv:1210.6437v4`. -/
@[reassoc]
theorem divF_succ_comp_divE_one (hq : q - q⁻¹ ≠ 0) (i : Fin (m - 1)) (s : ℕ)
    {k a b : GlWeight m} (l : GlWeight m) (ha : a = k - (s + 1) • simpleRoot i)
    (hb : b = k + simpleRoot i) :
    divF (q := q) (n := n) i (s + 1) k a ≫ divE i 1 a l =
      divE i 1 k b ≫ divF i (s + 1) b l +
        quantumInteger q (weightPairing k i - (s : ℤ)) • divF i s k l := by
  subst hb
  rw [divF_comp_divE i 1 (s + 1) l ha, show min 1 (s + 1) + 1 = 2 by omega, sum_range_succ,
    sum_range_one, qBinom_zero_right, one_smul, qBinom_one_right hq,
    show k + (1 - 0) • simpleRoot i = k + simpleRoot i by simp,
    show k + (1 - 1) • simpleRoot i = k by simp, Nat.sub_self, divE_zero, Category.id_comp,
    show weightPairing k i + ((1 : ℕ) : ℤ) - ((s + 1 : ℕ) : ℤ) = weightPairing k i - (s : ℤ) by
      push_cast; ring]
  rfl

/-- $E_i^{(r + 1)} F_i \mathbf{1}_{\underline{k}} = F_i E_i^{(r + 1)} \mathbf{1}_{\underline{k}} +
[\langle \underline{k}, \alpha_i \rangle + r]_q E_i^{(r)} \mathbf{1}_{\underline{k}}$, the case
$s = 1$ of Eq. (4.1) of `arXiv:1210.6437v4`. -/
@[reassoc]
theorem divF_one_comp_divE_succ (hq : q - q⁻¹ ≠ 0) (i : Fin (m - 1)) (r : ℕ)
    {k a b : GlWeight m} (l : GlWeight m) (ha : a = k - simpleRoot i)
    (hb : b = k + (r + 1) • simpleRoot i) :
    divF (q := q) (n := n) i 1 k a ≫ divE i (r + 1) a l =
      divE i (r + 1) k b ≫ divF i 1 b l +
        quantumInteger q (weightPairing k i + (r : ℤ)) • divE i r k l := by
  subst hb
  rw [divF_comp_divE i (r + 1) 1 l (by rw [ha, one_nsmul]),
    show min (r + 1) 1 + 1 = 2 by omega, sum_range_succ, sum_range_one, qBinom_zero_right,
    one_smul, qBinom_one_right hq, Nat.sub_self,
    show k + (r + 1 - 1) • simpleRoot i = k + r • simpleRoot i by simp,
    show weightPairing k i + ((r + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = weightPairing k i + (r : ℤ) by
      push_cast; ring,
    Nat.add_sub_cancel, divE_comp_divF_zero i i r l rfl]
  rfl

/-- Eq. (4.2) of `arXiv:1210.6437v4` in $\dot{U}^n(\mathfrak{gl}_m)$:
$E_i^{(r)} F_j^{(s)} \mathbf{1}_{\underline{k}} = F_j^{(s)} E_i^{(r)} \mathbf{1}_{\underline{k}}$
for $i \ne j$. -/
@[reassoc]
theorem divF_comp_divE_of_ne {i j : Fin (m - 1)} (hij : i ≠ j) (r s : ℕ)
    {k a b : GlWeight m} (l : GlWeight m) (ha : a = k - s • simpleRoot j)
    (hb : b = k + r • simpleRoot i) :
    divF (q := q) (n := n) j s k a ≫ divE i r a l = divE i r k b ≫ divF j s b l := by
  simp only [divE, divF, ← Functor.map_comp, DotUqGl.divF_comp_divE_of_ne hij r s l ha hb]

/-- Eq. (4.3) of `arXiv:1210.6437v4` for $E$ in $\dot{U}^n(\mathfrak{gl}_m)$:
$E_i E_j E_i \mathbf{1}_{\underline{k}} =
(E_i^{(2)} E_j + E_j E_i^{(2)}) \mathbf{1}_{\underline{k}}$ for $|i - j| = 1$. -/
@[reassoc]
theorem divE_serre {i j : Fin (m - 1)} (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    {k a b c d : GlWeight m} (l : GlWeight m) (ha : a = k + simpleRoot i)
    (hb : b = a + simpleRoot j) (hc : c = k + simpleRoot j) (hd : d = k + 2 • simpleRoot i) :
    divE (q := q) (n := n) i 1 k a ≫ divE j 1 a b ≫ divE i 1 b l =
      divE j 1 k c ≫ divE i 2 c l + divE i 2 k d ≫ divE j 1 d l := by
  simp only [divE, ← Functor.map_comp, ← Functor.map_add,
    DotUqGl.divE_serre hadj l ha hb hc hd]

/-- The two generalized quantum Serre relations `divE_serre_right` and `divE_serre_left`, proved
by simultaneous induction on $A$. -/
private theorem divE_serre_aux (hq : IsGenericQuantumParameter q) {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (A : ℕ) :
    (∀ (k a b c d l : GlWeight m), a = k + A • simpleRoot j → b = a + simpleRoot i →
      c = k + (A + 1) • simpleRoot j → d = k + simpleRoot i →
      divE (q := q) (n := n) j A k a ≫ divE i 1 a b ≫ divE j 1 b l =
        quantumInteger q (A : ℤ) • (divE j (A + 1) k c ≫ divE i 1 c l) +
          divE i 1 k d ≫ divE j (A + 1) d l) ∧
    (∀ (k a b c d l : GlWeight m), a = k + simpleRoot j → b = a + simpleRoot i →
      c = k + (A + 1) • simpleRoot j → d = k + simpleRoot i →
      divE (q := q) (n := n) j 1 k a ≫ divE i 1 a b ≫ divE j A b l =
        divE j (A + 1) k c ≫ divE i 1 c l +
          quantumInteger q (A : ℤ) • (divE i 1 k d ≫ divE j (A + 1) d l)) := by
  induction A with
  | zero =>
    refine ⟨?_, ?_⟩ <;> rintro k a b c d l rfl rfl rfl rfl
    · rw [show k + 0 • simpleRoot j = k by simp, divE_zero, Category.id_comp, Nat.cast_zero,
        quantumInteger_zero, zero_smul, zero_add]
    · rw [Nat.cast_zero, quantumInteger_zero, zero_smul, add_zero, Nat.zero_add,
        show k + 1 • simpleRoot j = k + simpleRoot j by simp]
      rcases eq_or_ne l (k + simpleRoot j + simpleRoot i) with rfl | hl
      · rw [divE_zero, Category.comp_id]
      · rw [divE_eq_zero j 0 (k := k + simpleRoot j + simpleRoot i) (l := l)
            (fun h ↦ hl (by simpa using h)),
          divE_eq_zero i 1 (k := k + simpleRoot j) (l := l) (fun h ↦ hl (by simpa using h))]
        simp only [Limits.comp_zero]
  | succ A ih =>
    obtain ⟨ihR, ihL⟩ := ih
    rcases Nat.eq_zero_or_pos A with rfl | hA
    · have h1 : quantumInteger q ((0 + 1 : ℕ) : ℤ) = 1 := by
        rw [Nat.zero_add, Nat.cast_one]; exact quantumInteger_one hq.sub_inv_ne_zero
      refine ⟨?_, ?_⟩ <;> rintro k a b c d l rfl rfl rfl rfl <;> rw [h1, one_smul] <;>
        exact (divE_serre hadj.symm l (by simp) rfl rfl (by simp)).trans (add_comm _ _)
    · have hc : quantumInteger q ((A + 1 : ℕ) : ℤ) * quantumInteger q ((A + 1 : ℕ) : ℤ) - 1 =
          quantumInteger q (A : ℤ) * quantumInteger q ((A + 1 + 1 : ℕ) : ℤ) := by
        have h := quantumInteger_sq_sub_one hq.sub_inv_ne_zero ((A : ℤ) + 1)
        rw [sq, add_sub_cancel_right] at h
        push_cast
        exact h
      have hne : quantumInteger q (A : ℤ) * quantumInteger q ((A + 1 + 1 : ℕ) : ℤ) ≠ 0 :=
        mul_ne_zero (quantumInteger_ne_zero hq (by omega)) (quantumInteger_ne_zero hq (by omega))
      -- With `X`, `Y` the left sides and `P`, `Q` the two terms on the right of the relations for
      -- `A + 1`, the relations for `A` give `[A + 1] X = [A] [A + 2] P + Y` and
      -- `[A + 1] Y = X + [A] [A + 2] Q`.
      have hX (k l : GlWeight m) := congrArg
        (divE (q := q) (n := n) j 1 k (k + simpleRoot j) ≫ ·)
        (ihR (k + simpleRoot j) (k + (A + 1) • simpleRoot j)
          (k + (A + 1) • simpleRoot j + simpleRoot i) (k + (A + 1 + 1) • simpleRoot j)
          (k + simpleRoot j + simpleRoot i) l (by module) rfl (by module) rfl)
      have hY (k l : GlWeight m) := congrArg
        (· ≫ divE (q := q) (n := n) j 1 (k + (A + 1) • simpleRoot j + simpleRoot i) l)
        (ihL k (k + simpleRoot j) (k + simpleRoot j + simpleRoot i) (k + (A + 1) • simpleRoot j)
          (k + simpleRoot i) (k + (A + 1) • simpleRoot j + simpleRoot i) rfl rfl rfl rfl)
      have e₁ (k : GlWeight m) : k + (A + 1) • simpleRoot j + simpleRoot i =
          k + simpleRoot j + simpleRoot i + A • simpleRoot j := by
        module
      have e₂ (k : GlWeight m) : k + (A + 1) • simpleRoot j + simpleRoot i =
          k + simpleRoot i + (A + 1) • simpleRoot j := by
        module
      simp only [Preadditive.comp_add, Linear.comp_smul, Linear.smul_comp, smul_smul, ← hc,
        divE_one_comp_divE_assoc hq.sub_inv_ne_zero j _ _ rfl] at hX
      simp only [Preadditive.add_comp, Linear.smul_comp, Linear.comp_smul, Category.assoc,
        smul_smul, ← hc, divE_comp_divE_one hq.sub_inv_ne_zero j A _ (e₁ _),
        divE_comp_divE_one hq.sub_inv_ne_zero j (A + 1) _ (e₂ _)] at hY
      refine ⟨?_, ?_⟩ <;> rintro k a b c d l rfl rfl rfl rfl <;>
        refine smul_right_injective _ hne ?_ <;> simp only [← hc]
      · linear_combination (norm := module) quantumInteger q ((A + 1 : ℕ) : ℤ) • hX k l + hY k l
      · linear_combination (norm := module) hX k l + quantumInteger q ((A + 1 : ℕ) : ℤ) • hY k l

/-- Generalized quantum Serre relation in $\dot{U}^n(\mathfrak{gl}_m)$ for $|i - j| = 1$:
$E_j E_i E_j^{(A)} \mathbf{1}_{\underline{k}} =
([A]_q E_i E_j^{(A+1)} + E_j^{(A+1)} E_i) \mathbf{1}_{\underline{k}}$. -/
@[reassoc]
theorem divE_serre_right (hq : IsGenericQuantumParameter q) {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (A : ℕ) {k a b c d : GlWeight m}
    (l : GlWeight m) (ha : a = k + A • simpleRoot j) (hb : b = a + simpleRoot i)
    (hc : c = k + (A + 1) • simpleRoot j) (hd : d = k + simpleRoot i) :
    divE (q := q) (n := n) j A k a ≫ divE i 1 a b ≫ divE j 1 b l =
      quantumInteger q (A : ℤ) • (divE j (A + 1) k c ≫ divE i 1 c l) +
        divE i 1 k d ≫ divE j (A + 1) d l :=
  (divE_serre_aux hq hadj A).left k a b c d l ha hb hc hd

/-- Generalized quantum Serre relation in $\dot{U}^n(\mathfrak{gl}_m)$ for $|i - j| = 1$:
$E_j^{(A)} E_i E_j \mathbf{1}_{\underline{k}} =
(E_i E_j^{(A+1)} + [A]_q E_j^{(A+1)} E_i) \mathbf{1}_{\underline{k}}$. -/
@[reassoc]
theorem divE_serre_left (hq : IsGenericQuantumParameter q) {i j : Fin (m - 1)}
    (hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val) (A : ℕ) {k a b c d : GlWeight m}
    (l : GlWeight m) (ha : a = k + simpleRoot j) (hb : b = a + simpleRoot i)
    (hc : c = k + (A + 1) • simpleRoot j) (hd : d = k + simpleRoot i) :
    divE (q := q) (n := n) j 1 k a ≫ divE i 1 a b ≫ divE j A b l =
      divE j (A + 1) k c ≫ divE i 1 c l +
        quantumInteger q (A : ℤ) • (divE i 1 k d ≫ divE j (A + 1) d l) :=
  (divE_serre_aux hq hadj A).right k a b c d l ha hb hc hd

end DotUqGlTrunc

end DotTruncRelations

end Papers.arxiv_1210_6437

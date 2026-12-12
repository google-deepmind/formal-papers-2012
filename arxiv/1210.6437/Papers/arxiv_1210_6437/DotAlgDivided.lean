/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.IdempotentUqGl

import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Divided Powers in `DotAlgRing`

Establishes the divided-power identities and global commutator relation Eq. (4.1)
(`dotAlgEDiv_mul_dotAlgFDiv`) inside `DotAlgRing K u S` for any generic parameter `u : Kˣ`.
-/

public noncomputable section

open scoped BigOperators
open CategoryTheory Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. Divided Powers and Global Commutator Eq. (4.1) in `DotAlgRing` -/

section DividedPowers

/-- Divided-power raising element $E_i^{(r)} = \frac{1}{[r]_q!} E_i^r$ in `DotAlgRing K u S`. -/
def dotAlgEDiv {K : Type u} [Field K] {u : Kˣ} {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) (r : ℕ) : DotAlgRing K u S :=
  (TauCeti.quantumFactorial (u : K) r)⁻¹ • (DotAlgRing.genE u i ^ r)

/-- Divided-power lowering element $F_i^{(r)} = \frac{1}{[r]_q!} F_i^r$ in `DotAlgRing K u S`. -/
def dotAlgFDiv {K : Type u} [Field K] {u : Kˣ} {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) (r : ℕ) : DotAlgRing K u S :=
  (TauCeti.quantumFactorial (u : K) r)⁻¹ • (DotAlgRing.genF u i ^ r)

@[simp]
theorem dotAlgEDiv_zero {K : Type u} [Field K] {u : Kˣ} {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) : dotAlgEDiv (u := u) (S := S) i 0 = 1 := by
  simp [dotAlgEDiv]

@[simp]
theorem dotAlgFDiv_zero {K : Type u} [Field K] {u : Kˣ} {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) : dotAlgFDiv (u := u) (S := S) i 0 = 1 := by
  simp [dotAlgFDiv]

theorem dotAlgEDiv_one {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} {S : Finset (GlWeight m)} (i : Fin (m - 1)) :
    dotAlgEDiv (u := u) (S := S) i 1 = DotAlgRing.genE u i := by
  simp [dotAlgEDiv, quantumFactorial_def, hq]

theorem dotAlgFDiv_one {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} {S : Finset (GlWeight m)} (i : Fin (m - 1)) :
    dotAlgFDiv (u := u) (S := S) i 1 = DotAlgRing.genF u i := by
  simp [dotAlgFDiv, quantumFactorial_def, hq]

theorem dotAlgEDiv_comm_dotAlgFDiv {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {i j : Fin (m - 1)} (hij : i ≠ j) (r s : ℕ) :
    dotAlgEDiv (u := u) (S := S) i r * dotAlgFDiv j s = dotAlgFDiv j s * dotAlgEDiv i r := by
  unfold dotAlgEDiv dotAlgFDiv
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (_⁻¹)]
  congr 1
  exact Commute.pow_right (Commute.pow_left (DotAlgRing.ef_comm_ne hij) r) s

theorem dotAlgEDiv_comm {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (r s : ℕ) :
    dotAlgEDiv (u := u) (S := S) i r * dotAlgEDiv j s = dotAlgEDiv j s * dotAlgEDiv i r := by
  unfold dotAlgEDiv
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (_⁻¹)]
  congr 1
  exact Commute.pow_right (Commute.pow_left (DotAlgRing.ee_comm hfar) r) s

theorem dotAlgFDiv_comm {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} {i j : Fin (m - 1)} (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val)
    (r s : ℕ) :
    dotAlgFDiv (u := u) (S := S) i r * dotAlgFDiv j s = dotAlgFDiv j s * dotAlgFDiv i r := by
  unfold dotAlgFDiv
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (_⁻¹)]
  congr 1
  exact Commute.pow_right (Commute.pow_left (DotAlgRing.ff_comm hfar) r) s

/-- Diagonal weight-function element $\sum_{\nu \in S} f(\nu) \mathbf{1}_\nu$ in `DotAlgRing`. -/
def dotAlgDiagSum {K : Type u} [Field K] {u : Kˣ} {m : ℕ} {S : Finset (GlWeight m)}
    (f : GlWeight m → K) : DotAlgRing K u S :=
  ∑ ν : S, f ν.val • DotAlgRing.idemp u ν

private theorem qInt_switch_step_one {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0)
    (x : ℤ) (s : ℕ) :
    quantumInteger q x + quantumInteger q (s : ℤ) * quantumInteger q (x - (s : ℤ) - 1) =
      quantumInteger q ((s + 1 : ℕ) : ℤ) * quantumInteger q (x - (s : ℤ)) := by
  have hq0 : q ≠ 0 := by intro h; subst h; rw [inv_zero, sub_zero] at hq; exact hq rfl
  simp only [quantumInteger_def]
  have h1 : q ^ (x - (s : ℤ) - 1) = q ^ x * (q ^ (s : ℤ))⁻¹ * q⁻¹ := by
    rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ hq0, zpow_add₀ hq0, zpow_neg, zpow_neg_one]
  have h2 : q ^ (-(x - (s : ℤ) - 1)) = (q ^ x)⁻¹ * q ^ (s : ℤ) * q := by
    rw [show -(x - (s : ℤ) - 1) = -x + (s : ℤ) + 1 by ring, zpow_add₀ hq0, zpow_add₀ hq0,
      zpow_neg, zpow_one]
  have h3 : q ^ ((s + 1 : ℕ) : ℤ) = q ^ (s : ℤ) * q := by
    rw [Nat.cast_add, Nat.cast_one, zpow_add₀ hq0, zpow_one]
  have h4 : q ^ (-((s + 1 : ℕ) : ℤ)) = (q ^ (s : ℤ))⁻¹ * q⁻¹ := by
    rw [show -((s + 1 : ℕ) : ℤ) = -(s : ℤ) + (-1) by push_cast; ring, zpow_add₀ hq0,
      zpow_neg, zpow_neg_one]
  have h5 : q ^ (x - (s : ℤ)) = q ^ x * (q ^ (s : ℤ))⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_neg]
  have h6 : q ^ (-(x - (s : ℤ))) = (q ^ x)⁻¹ * q ^ (s : ℤ) := by
    rw [show -(x - (s : ℤ)) = -x + (s : ℤ) by ring, zpow_add₀ hq0, zpow_neg]
  have h7 : q ^ (-(s : ℤ)) = (q ^ (s : ℤ))⁻¹ := zpow_neg q s
  have h8 : q ^ (-x) = (q ^ x)⁻¹ := zpow_neg q x
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  field_simp [hq, hq0]
  ring

private theorem qBinom_switch_step_r {K : Type*} [Field K] {q : K}
    (hq : IsGenericQuantumParameter q) (m : ℤ) (r k : ℕ) :
    quantumInteger q ((r : ℤ) - (k : ℤ)) * qBinom q m (k + 1) +
      quantumInteger q (m + (r : ℤ) + 1 - (k : ℤ)) * qBinom q m k =
    quantumInteger q ((r + 1 : ℕ) : ℤ) * qBinom q (m + 1) (k + 1) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  rw [qBinom_add_one_succ hq m k]
  have hrec : qBinom q m (k + 1) * quantumInteger q ((k + 1 : ℕ) : ℤ) =
      qBinom q m k * quantumInteger q (m - (k : ℤ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using qBinom_succ_right hq m k
  have h1 : quantumInteger q ((r + 1 : ℕ) : ℤ) * q ^ (k + 1 : ℤ) -
      quantumInteger q ((r : ℤ) - (k : ℤ)) =
      q ^ (r + 1 : ℤ) * quantumInteger q ((k + 1 : ℕ) : ℤ) := by
    simp only [quantumInteger_def]
    have ha : q ^ ((r + 1 : ℕ) : ℤ) * q ^ (k + 1 : ℤ) =
        q ^ (r + 1 : ℤ) * q ^ ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    have hb : q ^ (-((r + 1 : ℕ) : ℤ)) * q ^ (k + 1 : ℤ) = q ^ (-((r : ℤ) - (k : ℤ))) := by
      rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
    have hc : q ^ (r + 1 : ℤ) * q ^ (-((k + 1 : ℕ) : ℤ)) = q ^ ((r : ℤ) - (k : ℤ)) := by
      rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
    rw [div_mul_eq_mul_div, ← sub_div, mul_div_assoc']
    congr 1
    calc (q ^ ((r + 1 : ℕ) : ℤ) - q ^ (-((r + 1 : ℕ) : ℤ))) * q ^ (k + 1 : ℤ) -
          (q ^ ((r : ℤ) - (k : ℤ)) - q ^ (-((r : ℤ) - (k : ℤ))))
        = q ^ ((r + 1 : ℕ) : ℤ) * q ^ (k + 1 : ℤ) -
          q ^ (-((r + 1 : ℕ) : ℤ)) * q ^ (k + 1 : ℤ) -
          q ^ ((r : ℤ) - (k : ℤ)) + q ^ (-((r : ℤ) - (k : ℤ))) := by ring
      _ = q ^ (r + 1 : ℤ) * q ^ ((k + 1 : ℕ) : ℤ) -
          q ^ (r + 1 : ℤ) * q ^ (-((k + 1 : ℕ) : ℤ)) := by rw [ha, hb, hc]; ring
      _ = q ^ (r + 1 : ℤ) * (q ^ ((k + 1 : ℕ) : ℤ) - q ^ (-((k + 1 : ℕ) : ℤ))) := by ring
  have h2 : q ^ (r + 1 : ℤ) * quantumInteger q (m - (k : ℤ)) +
      quantumInteger q ((r + 1 : ℕ) : ℤ) * q ^ (-(m - (k : ℤ))) =
      quantumInteger q (m + (r : ℤ) + 1 - (k : ℤ)) := by
    simp only [quantumInteger_def]
    have ha : q ^ (r + 1 : ℤ) * q ^ (m - (k : ℤ)) = q ^ (m + (r : ℤ) + 1 - (k : ℤ)) := by
      rw [← zpow_add₀ hq0]; congr 1; ring
    have hb : q ^ (r + 1 : ℤ) * q ^ (-(m - (k : ℤ))) =
        q ^ ((r + 1 : ℕ) : ℤ) * q ^ (-(m - (k : ℤ))) := by push_cast; rfl
    have hc : q ^ (-((r + 1 : ℕ) : ℤ)) * q ^ (-(m - (k : ℤ))) =
        q ^ (-(m + (r : ℤ) + 1 - (k : ℤ))) := by
      rw [← zpow_add₀ hq0]; congr 1; push_cast; ring
    rw [mul_div_assoc', div_mul_eq_mul_div, ← add_div]
    congr 1
    calc q ^ (r + 1 : ℤ) * (q ^ (m - (k : ℤ)) - q ^ (-(m - (k : ℤ)))) +
          (q ^ ((r + 1 : ℕ) : ℤ) - q ^ (-((r + 1 : ℕ) : ℤ))) * q ^ (-(m - (k : ℤ)))
        = q ^ (r + 1 : ℤ) * q ^ (m - (k : ℤ)) - q ^ (r + 1 : ℤ) * q ^ (-(m - (k : ℤ))) +
          q ^ ((r + 1 : ℕ) : ℤ) * q ^ (-(m - (k : ℤ))) -
          q ^ (-((r + 1 : ℕ) : ℤ)) * q ^ (-(m - (k : ℤ))) := by ring
      _ = q ^ (m + (r : ℤ) + 1 - (k : ℤ)) - q ^ (-(m + (r : ℤ) + 1 - (k : ℤ))) := by
          rw [ha, hb, hc]; ring
  have h1' : quantumInteger q ((r : ℤ) - (k : ℤ)) =
      quantumInteger q ((r + 1 : ℕ) : ℤ) * q ^ (k + 1 : ℤ) -
        q ^ (r + 1 : ℤ) * quantumInteger q ((k + 1 : ℕ) : ℤ) := by
    rw [← h1]; ring
  calc quantumInteger q ((r : ℤ) - (k : ℤ)) * qBinom q m (k + 1) +
        quantumInteger q (m + (r : ℤ) + 1 - (k : ℤ)) * qBinom q m k
      = (quantumInteger q ((r + 1 : ℕ) : ℤ) * q ^ (k + 1 : ℤ) -
          q ^ (r + 1 : ℤ) * quantumInteger q ((k + 1 : ℕ) : ℤ)) * qBinom q m (k + 1) +
        (q ^ (r + 1 : ℤ) * quantumInteger q (m - (k : ℤ)) +
          quantumInteger q ((r + 1 : ℕ) : ℤ) * q ^ (-(m - (k : ℤ)))) * qBinom q m k := by
          rw [h1', ← h2]
    _ = quantumInteger q ((r + 1 : ℕ) : ℤ) *
          (q ^ (k + 1 : ℤ) * qBinom q m (k + 1) + q ^ (-(m - (k : ℤ))) * qBinom q m k) -
        q ^ (r + 1 : ℤ) * (qBinom q m (k + 1) * quantumInteger q ((k + 1 : ℕ) : ℤ)) +
        q ^ (r + 1 : ℤ) * (qBinom q m k * quantumInteger q (m - (k : ℤ))) := by ring
    _ = quantumInteger q ((r + 1 : ℕ) : ℤ) *
          (q ^ (k + 1 : ℤ) * qBinom q m (k + 1) + q ^ (-(m - (k : ℤ))) * qBinom q m k) := by
        rw [hrec]; ring

theorem dotAlgEDiv_pow_mul {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) (r s : ℕ) :
    dotAlgEDiv (u := u) (S := S) i s * dotAlgEDiv i r =
      qBinom (u : K) ((r + s : ℕ) : ℤ) r • dotAlgEDiv i (r + s) := by
  unfold dotAlgEDiv
  rw [smul_mul_smul_comm, smul_smul, ← pow_add, add_comm s r]
  congr 1
  have hfr : quantumFactorial (u : K) r ≠ 0 :=
    TauCeti.forall_quantumFactorial_ne_zero_iff.mpr hq r
  have hfs : quantumFactorial (u : K) s ≠ 0 :=
    TauCeti.forall_quantumFactorial_ne_zero_iff.mpr hq s
  have hfrs : quantumFactorial (u : K) (r + s) ≠ 0 :=
    TauCeti.forall_quantumFactorial_ne_zero_iff.mpr hq (r + s)
  rw [qBinom_natCast hq (r + s) r]
  have hle : r ≤ r + s := Nat.le_add_right r s
  rw [TauCeti.quantumBinomial_eq_div hfrs hle, Nat.add_sub_cancel_left]
  field_simp [hfr, hfs, hfrs]

theorem dotAlgFDiv_pow_mul {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) (r s : ℕ) :
    dotAlgFDiv (u := u) (S := S) i s * dotAlgFDiv i r =
      qBinom (u : K) ((r + s : ℕ) : ℤ) r • dotAlgFDiv i (r + s) := by
  unfold dotAlgFDiv
  rw [smul_mul_smul_comm, smul_smul, ← pow_add, add_comm s r]
  congr 1
  have hfr : quantumFactorial (u : K) r ≠ 0 :=
    TauCeti.forall_quantumFactorial_ne_zero_iff.mpr hq r
  have hfs : quantumFactorial (u : K) s ≠ 0 :=
    TauCeti.forall_quantumFactorial_ne_zero_iff.mpr hq s
  have hfrs : quantumFactorial (u : K) (r + s) ≠ 0 :=
    TauCeti.forall_quantumFactorial_ne_zero_iff.mpr hq (r + s)
  rw [qBinom_natCast hq (r + s) r]
  have hle : r ≤ r + s := Nat.le_add_right r s
  rw [TauCeti.quantumBinomial_eq_div hfrs hle, Nat.add_sub_cancel_left]
  field_simp [hfr, hfs, hfrs]

theorem dotAlgEDiv_succ {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) (r : ℕ) :
    DotAlgRing.genE (R := K) u i * dotAlgEDiv (S := S) i r =
      quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) • dotAlgEDiv i (r + 1) := by
  have h1 : DotAlgRing.genE (R := K) u i = dotAlgEDiv (S := S) i 1 := by
    simp [dotAlgEDiv, quantumFactorial_def, hq.sub_inv_ne_zero]
  rw [h1, dotAlgEDiv_pow_mul hq i r 1, qBinom_natCast hq (r + 1) r,
    ← TauCeti.quantumBinomial_symm (u : K) (Nat.le_succ r),
    Nat.succ_eq_add_one, Nat.add_sub_cancel_left, ← qBinom_natCast hq (r + 1) 1,
    qBinom_one_right hq.sub_inv_ne_zero]

theorem dotAlgFDiv_succ_right {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) (s : ℕ) :
    dotAlgFDiv (u := u) (S := S) i s * DotAlgRing.genF u i =
      quantumInteger (u : K) ((s + 1 : ℕ) : ℤ) • dotAlgFDiv i (s + 1) := by
  have h1 : DotAlgRing.genF (R := K) u i = dotAlgFDiv (S := S) i 1 := by
    simp [dotAlgFDiv, quantumFactorial_def, hq.sub_inv_ne_zero]
  rw [h1, dotAlgFDiv_pow_mul hq i 1 s, add_comm 1 s,
    qBinom_one_right hq.sub_inv_ne_zero]

theorem dotAlgEDiv_mul_idemp {K : Type u} [Field K] {u : Kˣ}
    {m : ℕ} {S : Finset (GlWeight m)} (i : Fin (m - 1)) (r : ℕ) (ν : S) :
    dotAlgEDiv (u := u) (S := S) i r * DotAlgRing.idemp u ν =
      if h : ν.val + r • simpleRoot i ∈ S then
        DotAlgRing.idemp u ⟨ν.val + r • simpleRoot i, h⟩ * dotAlgEDiv i r
      else 0 := by
  unfold dotAlgEDiv
  rw [smul_mul_assoc]
  suffices hpow : DotAlgRing.genE (R := K) u i ^ r * DotAlgRing.idemp u ν =
      if h : ν.val + r • simpleRoot i ∈ S then
        DotAlgRing.idemp u ⟨ν.val + r • simpleRoot i, h⟩ * DotAlgRing.genE u i ^ r
      else 0 by
    rw [hpow]; split_ifs
    · rw [mul_smul_comm]
    · simp
  induction r with
  | zero => simp [ν.property]
  | succ r ih =>
    rw [pow_succ', mul_assoc, ih]
    split_ifs with h1 h2
    · rw [← mul_assoc, DotAlgRing.e_mul_idemp]
      have heq : ν.val + r • simpleRoot i + simpleRoot i = ν.val + (r + 1) • simpleRoot i := by
        rw [add_nsmul, one_nsmul]; abel
      have hmem : ν.val + r • simpleRoot i + simpleRoot i ∈ S := heq ▸ h2
      simp only [hmem, ↓reduceDIte, mul_assoc]
      congr 2; exact Subtype.ext heq
    · rw [← mul_assoc, DotAlgRing.e_mul_idemp]
      have heq : ν.val + r • simpleRoot i + simpleRoot i = ν.val + (r + 1) • simpleRoot i := by
        rw [add_nsmul, one_nsmul]; abel
      have hnmem : ν.val + r • simpleRoot i + simpleRoot i ∉ S := heq ▸ h2
      simp only [hnmem, ↓reduceDIte, zero_mul]
    · rw [mul_zero, ← mul_assoc, DotAlgRing.idemp_mul_e]
      have heq : ν.val + (r + 1) • simpleRoot i - simpleRoot i = ν.val + r • simpleRoot i := by
        rw [add_nsmul, one_nsmul]; abel
      have hnmem : ν.val + (r + 1) • simpleRoot i - simpleRoot i ∉ S := heq ▸ h1
      simp only [hnmem, ↓reduceDIte, zero_mul]
    · rw [mul_zero]

theorem dotAlgFDiv_mul_idemp {K : Type u} [Field K] {u : Kˣ}
    {m : ℕ} {S : Finset (GlWeight m)} (i : Fin (m - 1)) (r : ℕ) (ν : S) :
    dotAlgFDiv (u := u) (S := S) i r * DotAlgRing.idemp u ν =
      if h : ν.val - r • simpleRoot i ∈ S then
        DotAlgRing.idemp u ⟨ν.val - r • simpleRoot i, h⟩ * dotAlgFDiv i r
      else 0 := by
  unfold dotAlgFDiv
  rw [smul_mul_assoc]
  suffices hpow : DotAlgRing.genF (R := K) u i ^ r * DotAlgRing.idemp u ν =
      if h : ν.val - r • simpleRoot i ∈ S then
        DotAlgRing.idemp u ⟨ν.val - r • simpleRoot i, h⟩ * DotAlgRing.genF u i ^ r
      else 0 by
    rw [hpow]; split_ifs
    · rw [mul_smul_comm]
    · simp
  induction r with
  | zero => simp [ν.property]
  | succ r ih =>
    rw [pow_succ', mul_assoc, ih]
    split_ifs with h1 h2
    · rw [← mul_assoc, DotAlgRing.f_mul_idemp]
      have heq : ν.val - r • simpleRoot i - simpleRoot i = ν.val - (r + 1) • simpleRoot i := by
        rw [add_nsmul, one_nsmul]; abel
      have hmem : ν.val - r • simpleRoot i - simpleRoot i ∈ S := heq ▸ h2
      simp only [hmem, ↓reduceDIte, mul_assoc]
      congr 2; exact Subtype.ext heq
    · rw [← mul_assoc, DotAlgRing.f_mul_idemp]
      have heq : ν.val - r • simpleRoot i - simpleRoot i = ν.val - (r + 1) • simpleRoot i := by
        rw [add_nsmul, one_nsmul]; abel
      have hnmem : ν.val - r • simpleRoot i - simpleRoot i ∉ S := heq ▸ h2
      simp only [hnmem, ↓reduceDIte, zero_mul]
    · rw [mul_zero, ← mul_assoc, DotAlgRing.idemp_mul_f]
      have heq : ν.val - (r + 1) • simpleRoot i + simpleRoot i = ν.val - r • simpleRoot i := by
        rw [add_nsmul, one_nsmul]; abel
      have hnmem : ν.val - (r + 1) • simpleRoot i + simpleRoot i ∉ S := heq ▸ h1
      simp only [hnmem, ↓reduceDIte, zero_mul]
    · rw [mul_zero]

theorem dotAlgEDiv_mul_idemp_both {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : k ∈ S) (hk' : k + r • simpleRoot i ∈ S) :
    DotAlgRing.idemp u ⟨k + r • simpleRoot i, hk'⟩ * dotAlgEDiv (u := u) (S := S) i r *
      DotAlgRing.idemp u ⟨k, hk⟩ =
      dotAlgEDiv i r * DotAlgRing.idemp u ⟨k, hk⟩ := by
  rw [mul_assoc, dotAlgEDiv_mul_idemp]
  simp only [hk', ↓reduceDIte, ← mul_assoc, DotAlgRing.idemp_mul, ↓reduceIte]

theorem dotAlgFDiv_mul_idemp_both {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (i : Fin (m - 1)) (r : ℕ) (k : GlWeight m)
    (hk : k ∈ S) (hk' : k - r • simpleRoot i ∈ S) :
    DotAlgRing.idemp u ⟨k - r • simpleRoot i, hk'⟩ * dotAlgFDiv (u := u) (S := S) i r *
      DotAlgRing.idemp u ⟨k, hk⟩ =
      dotAlgFDiv i r * DotAlgRing.idemp u ⟨k, hk⟩ := by
  rw [mul_assoc, dotAlgFDiv_mul_idemp]
  simp only [hk', ↓reduceDIte, ← mul_assoc, DotAlgRing.idemp_mul, ↓reduceIte]

theorem qInt_two_eq {K : Type*} [Field K] (u : Kˣ) (hq : (u : K) - (u : K)⁻¹ ≠ 0) :
    quantumInteger (u : K) 2 = (u : K) + ((u⁻¹ : Kˣ) : K) := by
  simp only [quantumInteger_def, Units.val_inv_eq_inv_val]
  have hq0 : (u : K) ≠ 0 := u.ne_zero
  have hsq : (u : K) ^ (2 : ℤ) = (u : K) ^ 2 := zpow_natCast _ 2
  have hnsq : (u : K) ^ (-(2 : ℤ)) = ((u : K) ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  have hq2 : (u : K) ^ 2 - 1 ≠ 0 := by
    intro h
    apply hq
    have : (u : K) - (u : K)⁻¹ = ((u : K) ^ 2 - 1) / (u : K) := by field_simp [hq0]
    rw [this, h, zero_div]
  rw [hsq, hnsq]
  field_simp [hq0, hq, hq2]
  ring

private theorem dotAlgDiagSum_mul_dotAlgDiagSum {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (f g : GlWeight m → K) :
    dotAlgDiagSum (u := u) (S := S) f * dotAlgDiagSum g =
      dotAlgDiagSum (fun ν ↦ f ν * g ν) := by
  unfold dotAlgDiagSum
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro ν _
  rw [Finset.mul_sum, Finset.sum_eq_single ν]
  · simp [DotAlgRing.idemp_mul, smul_smul, mul_comm]
  · intro ν' _ hne; simp [DotAlgRing.idemp_mul, hne.symm]
  · simp

private theorem dotAlgDiagSum_add {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (f g : GlWeight m → K) :
    dotAlgDiagSum (u := u) (S := S) f + dotAlgDiagSum g =
      dotAlgDiagSum (fun ν ↦ f ν + g ν) := by
  unfold dotAlgDiagSum; rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro ν _; rw [add_smul]

private theorem smul_dotAlgDiagSum {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (c : K) (f : GlWeight m → K) :
    c • dotAlgDiagSum (u := u) (S := S) f = dotAlgDiagSum (fun ν ↦ c * f ν) := by
  unfold dotAlgDiagSum; rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro ν _; rw [smul_smul]

private theorem dotAlgDiagSum_one {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} :
    dotAlgDiagSum (u := u) (S := S) (fun _ ↦ 1) = 1 := by
  unfold dotAlgDiagSum
  simp only [one_smul]
  exact DotAlgRing.sum_idemp

private theorem dotAlgDiagSum_mul_idemp {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (f : GlWeight m → K) (ν : S) :
    dotAlgDiagSum (u := u) (S := S) f * DotAlgRing.idemp u ν = f ν.val • DotAlgRing.idemp u ν := by
  unfold dotAlgDiagSum; rw [Finset.sum_mul, Finset.sum_eq_single ν]
  · simp [DotAlgRing.idemp_mul]
  · intro μ _ hne; simp [DotAlgRing.idemp_mul, hne]
  · simp

private theorem genE_mul_dotAlgDiagSum {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (i : Fin (m - 1)) (f : GlWeight m → K) :
    DotAlgRing.genE (R := K) u i * dotAlgDiagSum (S := S) f =
      dotAlgDiagSum (fun ν ↦ f (ν - simpleRoot i)) * DotAlgRing.genE u i := by
  unfold dotAlgDiagSum
  rw [Finset.mul_sum, Finset.sum_mul]
  have hl : ∑ ν : S, DotAlgRing.genE u i * (f ν.val • DotAlgRing.idemp u ν) =
      ∑ ν ∈ Finset.univ.filter (fun ν : S ↦ ν.val + simpleRoot i ∈ S),
        if h : ν.val + simpleRoot i ∈ S then
          f ν.val • (DotAlgRing.idemp u ⟨ν.val + simpleRoot i, h⟩ * DotAlgRing.genE u i)
        else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ν _
    rw [mul_smul_comm, DotAlgRing.e_mul_idemp]; split_ifs <;> simp
  have hr : ∑ μ : S, (f (μ.val - simpleRoot i) • DotAlgRing.idemp u μ) * DotAlgRing.genE u i =
      ∑ μ ∈ Finset.univ.filter (fun μ : S ↦ μ.val - simpleRoot i ∈ S),
        f (μ.val - simpleRoot i) • (DotAlgRing.idemp u μ * DotAlgRing.genE u i) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro μ _
    rw [smul_mul_assoc]
    by_cases hm : μ.val - simpleRoot i ∈ S
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte, DotAlgRing.idemp_mul_e, ↓reduceDIte, smul_zero]
  rw [hl, hr]
  refine Finset.sum_bij (fun ν h ↦ ⟨ν.val + simpleRoot i, (Finset.mem_filter.mp h).right⟩)
    (fun ν _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right]
      exact ν.property)
    (fun ν₁ _ ν₂ _ heq ↦ by
      have hval := congrArg Subtype.val heq; dsimp at hval
      exact Subtype.ext (add_right_cancel hval))
    (fun μ hμ ↦ by
      have hm := (Finset.mem_filter.mp hμ).right
      refine ⟨⟨μ.val - simpleRoot i, hm⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_add_cancel]; exact μ.property
      · exact Subtype.ext (sub_add_cancel _ _))
    (fun ν h ↦ by
      have hm := (Finset.mem_filter.mp h).right
      simp only [hm, ↓reduceDIte, add_sub_cancel_right])

private theorem dotAlgDiagSum_mul_genE {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (i : Fin (m - 1)) (f : GlWeight m → K) :
    dotAlgDiagSum (u := u) (S := S) f * DotAlgRing.genE u i =
      DotAlgRing.genE u i * dotAlgDiagSum (fun ν ↦ f (ν + simpleRoot i)) := by
  rw [genE_mul_dotAlgDiagSum]; congr 1; congr 1; funext ν; simp

private theorem dotAlgDiagSum_mul_dotAlgEDiv {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (i : Fin (m - 1)) (r : ℕ) (f : GlWeight m → K) :
    dotAlgDiagSum (u := u) (S := S) f * dotAlgEDiv i r =
      dotAlgEDiv i r * dotAlgDiagSum (fun ν ↦ f (ν + r • simpleRoot i)) := by
  unfold dotAlgEDiv
  rw [mul_smul_comm, smul_mul_assoc]; congr 1
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← mul_assoc, dotAlgDiagSum_mul_genE, mul_assoc, ih, ← mul_assoc]
    congr 1; congr 1; funext ν; congr 1; rw [add_nsmul, one_nsmul]; abel

private theorem dotAlgDiagSum_mul_genF {K : Type u} [Field K] {u : Kˣ} {m : ℕ}
    {S : Finset (GlWeight m)} (i : Fin (m - 1)) (f : GlWeight m → K) :
    dotAlgDiagSum (u := u) (S := S) f * DotAlgRing.genF u i =
      DotAlgRing.genF u i * dotAlgDiagSum (fun ν ↦ f (ν - simpleRoot i)) := by
  unfold dotAlgDiagSum
  rw [Finset.sum_mul, Finset.mul_sum]
  have hl : ∑ μ : S, (f μ.val • DotAlgRing.idemp u μ) * DotAlgRing.genF u i =
      ∑ μ ∈ Finset.univ.filter (fun μ : S ↦ μ.val + simpleRoot i ∈ S),
        if h : μ.val + simpleRoot i ∈ S then
          f μ.val • (DotAlgRing.genF u i * DotAlgRing.idemp u ⟨μ.val + simpleRoot i, h⟩)
        else 0 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro μ _
    rw [smul_mul_assoc, DotAlgRing.idemp_mul_f]; split_ifs <;> simp
  have hr : ∑ ν : S, DotAlgRing.genF u i * (f (ν.val - simpleRoot i) • DotAlgRing.idemp u ν) =
      ∑ ν ∈ Finset.univ.filter (fun ν : S ↦ ν.val - simpleRoot i ∈ S),
        f (ν.val - simpleRoot i) • (DotAlgRing.genF u i * DotAlgRing.idemp u ν) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro ν _
    rw [mul_smul_comm]
    by_cases hm : ν.val - simpleRoot i ∈ S
    · simp only [hm, ↓reduceIte]
    · simp only [hm, ↓reduceIte, DotAlgRing.f_mul_idemp, ↓reduceDIte, smul_zero]
  rw [hl, hr]
  refine Finset.sum_bij (fun μ h ↦ ⟨μ.val + simpleRoot i, (Finset.mem_filter.mp h).right⟩)
    (fun μ _ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_sub_cancel_right]
      exact μ.property)
    (fun μ₁ _ μ₂ _ heq ↦ by
      have hval := congrArg Subtype.val heq; dsimp at hval
      exact Subtype.ext (add_right_cancel hval))
    (fun ν hν ↦ by
      have hm := (Finset.mem_filter.mp hν).right
      refine ⟨⟨ν.val - simpleRoot i, hm⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_add_cancel]; exact ν.property
      · exact Subtype.ext (sub_add_cancel _ _))
    (fun μ h ↦ by
      have hm := (Finset.mem_filter.mp h).right
      simp only [hm, ↓reduceDIte, add_sub_cancel_right])

/-- Global divided-power commutator Eq. (4.1) in `DotAlgRing K u S`. -/
theorem dotAlgEDiv_mul_dotAlgFDiv_global {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) (r s : ℕ) :
    dotAlgEDiv (u := u) (S := S) i r * dotAlgFDiv i s =
      ∑ t ∈ Finset.range (min r s + 1),
        dotAlgFDiv i (s - t) * dotAlgEDiv i (r - t) *
          dotAlgDiagSum (fun ν ↦ qBinom (u : K) (weightPairing ν i + (r : ℤ) - (s : ℤ)) t) := by
  have hE_Fdiv : ∀ (s : ℕ),
      DotAlgRing.genE (R := K) u i * dotAlgFDiv (S := S) i s =
        dotAlgFDiv i s * DotAlgRing.genE u i +
        if s = 0 then 0 else
          dotAlgFDiv i (s - 1) *
            dotAlgDiagSum (fun ν ↦ quantumInteger (u : K) (weightPairing ν i + 1 - (s : ℤ))) := by
    intro s
    induction s with
    | zero => simp [dotAlgFDiv, quantumFactorial_def]
    | succ s ih =>
      have hqi : quantumInteger (u : K) ((s + 1 : ℕ) : ℤ) ≠ 0 :=
        quantumInteger_ne_zero hq (by omega)
      apply smul_right_injective _ hqi
      dsimp only
      have hlhs : quantumInteger (u : K) ((s + 1 : ℕ) : ℤ) •
          (DotAlgRing.genE (R := K) u i * dotAlgFDiv (S := S) i (s + 1)) =
          (DotAlgRing.genE u i * dotAlgFDiv i s) * DotAlgRing.genF u i := by
        rw [← mul_smul_comm, ← dotAlgFDiv_succ_right hq i s, mul_assoc]
      rw [hlhs, ih, add_mul]
      have hef : DotAlgRing.genE (R := K) (S := S) u i * DotAlgRing.genF u i =
          DotAlgRing.genF u i * DotAlgRing.genE u i +
            dotAlgDiagSum (fun ν ↦ quantumInteger (u : K) (weightPairing ν i)) := by
        have h1 := DotAlgRing.ef_comm_same (R := K) (u := u) (S := S) i
        have h2 : dotAlgDiagSum (u := u) (S := S)
              (fun ν ↦ quantumInteger (u : K) (weightPairing ν i)) =
            ∑ ν : S, ringQInt u (weightPairing ν.val i) • DotAlgRing.idemp u ν := by
          unfold dotAlgDiagSum; apply Finset.sum_congr rfl; intro ν _
          rw [ringQInt_eq_quantumInteger u hq.sub_inv_ne_zero]
        rw [h2, ← h1]; abel
      rw [mul_assoc (dotAlgFDiv i s), hef, mul_add, ← mul_assoc (dotAlgFDiv i s),
        dotAlgFDiv_succ_right hq i s, smul_mul_assoc]
      by_cases hs0 : s = 0
      · subst hs0
        simp only [↓reduceIte, zero_mul, add_zero, one_ne_zero, zero_add, Nat.cast_one,
          add_sub_cancel_right]
        have hq1 : quantumInteger (u : K) (1 : ℤ) = 1 := by
          simp [quantumInteger_def, hq.sub_inv_ne_zero]
        rw [hq1, one_smul, one_smul]
      · simp only [hs0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          Nat.add_sub_cancel]
        have hfs : dotAlgFDiv (u := u) (S := S) i (s - 1) * DotAlgRing.genF u i =
            quantumInteger (u : K) (s : ℤ) • dotAlgFDiv i s := by
          simpa [show s - 1 + 1 = s by omega] using
            dotAlgFDiv_succ_right (u := u) (S := S) hq i (s - 1)
        rw [mul_assoc (dotAlgFDiv i (s - 1)), dotAlgDiagSum_mul_genF,
          ← mul_assoc (dotAlgFDiv i (s - 1)), hfs, smul_mul_assoc, add_assoc, smul_add]
        congr 1
        rw [← mul_smul_comm (quantumInteger (u : K) (s : ℤ)), ← mul_add, ← mul_smul_comm,
          smul_dotAlgDiagSum, smul_dotAlgDiagSum, dotAlgDiagSum_add]
        congr 1; congr 1; funext ν
        have hwp : weightPairing (ν - simpleRoot i) i = weightPairing ν i - 2 := by
          rw [weightPairing_sub, weightPairing_simpleRoot_self]
        rw [hwp]
        have hstep := qInt_switch_step_one hq.sub_inv_ne_zero (weightPairing ν i) s
        have h1 : weightPairing ν i - 2 + 1 - (s : ℤ) =
            weightPairing ν i - (s : ℤ) - 1 := by ring
        have h2 : weightPairing ν i + 1 - ((s + 1 : ℕ) : ℤ) = weightPairing ν i - (s : ℤ) := by
          push_cast; ring
        rw [h1, h2]; exact hstep
  induction r generalizing s with
  | zero =>
    simp [dotAlgEDiv, quantumFactorial_def, dotAlgDiagSum_one]
  | succ r ih =>
    have hqi : quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) ≠ 0 :=
      quantumInteger_ne_zero hq (by omega)
    apply smul_right_injective _ hqi
    dsimp only
    have hlhs : quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) •
        (dotAlgEDiv (u := u) (S := S) i (r + 1) * dotAlgFDiv i s) =
        DotAlgRing.genE u i * (dotAlgEDiv i r * dotAlgFDiv i s) := by
      rw [← smul_mul_assoc, ← dotAlgEDiv_succ hq i r, mul_assoc]
    rw [hlhs, ih s, Finset.mul_sum]
    have hterm : ∀ t ∈ Finset.range (min r s + 1),
        DotAlgRing.genE (R := K) u i *
          (dotAlgFDiv (S := S) i (s - t) * dotAlgEDiv i (r - t) *
            dotAlgDiagSum (fun ν ↦ qBinom (u : K) (weightPairing ν i + (r : ℤ) - (s : ℤ)) t)) =
        dotAlgFDiv i (s - t) * dotAlgEDiv i (r + 1 - t) *
          dotAlgDiagSum (fun ν ↦ quantumInteger (u : K) ((r + 1 - t : ℤ)) *
            qBinom (u : K) (weightPairing ν i + (r : ℤ) - (s : ℤ)) t) +
        if s - t = 0 then 0 else
          dotAlgFDiv i (s - (t + 1)) * dotAlgEDiv i (r + 1 - (t + 1)) *
            dotAlgDiagSum (fun ν ↦
              quantumInteger (u : K)
                (weightPairing ν i + 2 * ((r - t : ℕ) : ℤ) + 1 - ((s - t : ℕ) : ℤ)) *
              qBinom (u : K) (weightPairing ν i + (r : ℤ) - (s : ℤ)) t) := by
      intro t ht
      have htr : t ≤ r := by have := Finset.mem_range.mp ht; omega
      have hts : t ≤ s := by have := Finset.mem_range.mp ht; omega
      rw [← mul_assoc, ← mul_assoc, hE_Fdiv (s - t), add_mul, add_mul]
      congr 1
      · rw [mul_assoc (dotAlgFDiv i (s - t)), dotAlgEDiv_succ hq i (r - t),
          mul_smul_comm, smul_mul_assoc, ← mul_smul_comm, smul_dotAlgDiagSum]
        have hsub : r - t + 1 = r + 1 - t := by omega
        have hcast : ((r + 1 - t : ℕ) : ℤ) = (r + 1 - t : ℤ) := by omega
        rw [hsub, hcast]
      · split_ifs with hst0
        · simp
        · rw [mul_assoc (dotAlgFDiv i (s - t - 1)), dotAlgDiagSum_mul_dotAlgEDiv,
            ← mul_assoc (dotAlgFDiv i (s - t - 1)), mul_assoc _ (dotAlgDiagSum _),
            dotAlgDiagSum_mul_dotAlgDiagSum]
          have hs1 : s - t - 1 = s - (t + 1) := by omega
          have hr1 : r - t = r + 1 - (t + 1) := by omega
          rw [hs1, hr1]
          congr 1; congr 1; funext ν
          rw [weightPairing_add, weightPairing_nsmul, weightPairing_simpleRoot_self]
          congr 2; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.smul_sum]
    have hrhs : ∑ t ∈ Finset.range (min (r + 1) s + 1),
        quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) •
          (dotAlgFDiv (u := u) (S := S) i (s - t) * dotAlgEDiv i (r + 1 - t) *
            dotAlgDiagSum (fun ν ↦
              qBinom (u : K) (weightPairing ν i + ((r + 1 : ℕ) : ℤ) - (s : ℤ)) t)) =
        ∑ t ∈ Finset.range (min (r + 1) s + 1),
          dotAlgFDiv i (s - t) * dotAlgEDiv i (r + 1 - t) *
            dotAlgDiagSum (fun ν ↦
              quantumInteger (u : K) ((r + 1 : ℕ) : ℤ) *
              qBinom (u : K) (weightPairing ν i + (r : ℤ) - (s : ℤ) + 1) t) := by
      apply Finset.sum_congr rfl; intro t _
      rw [← mul_smul_comm, smul_dotAlgDiagSum]; congr 1; congr 1; funext ν; congr 2; push_cast; ring
    rw [hrhs]
    let g1 (t : ℕ) : DotAlgRing K u S :=
      if t ≤ r then
        dotAlgFDiv i (s - t) * dotAlgEDiv i (r + 1 - t) *
          dotAlgDiagSum (fun ν ↦ quantumInteger (u : K) ((r + 1 - t : ℤ)) *
            qBinom (u : K) (weightPairing ν i + (r : ℤ) - (s : ℤ)) t)
      else 0
    let g2 (t : ℕ) : DotAlgRing K u S :=
      if 1 ≤ t then
        dotAlgFDiv i (s - t) * dotAlgEDiv i (r + 1 - t) *
          dotAlgDiagSum (fun ν ↦
            quantumInteger (u : K)
              (weightPairing ν i + 2 * ((r - (t - 1) : ℕ) : ℤ) + 1 - ((s - (t - 1) : ℕ) : ℤ)) *
            qBinom (u : K) (weightPairing ν i + (r : ℤ) - (s : ℤ)) (t - 1))
      else 0
    have hsum1 : ∑ t ∈ Finset.range (min r s + 1),
        dotAlgFDiv (u := u) (S := S) i (s - t) * dotAlgEDiv i (r + 1 - t) *
          dotAlgDiagSum (fun ν ↦ quantumInteger (u : K) ((r + 1 - t : ℤ)) *
            qBinom (u : K) (weightPairing ν i + (r : ℤ) - (s : ℤ)) t) =
        ∑ t ∈ Finset.range (min (r + 1) s + 1), g1 t := by
      by_cases hrs : r < s
      · have hm1 : min r s + 1 = r + 1 := by omega
        have hm2 : min (r + 1) s + 1 = r + 2 := by omega
        rw [hm1, hm2]
        conv_rhs => rw [Finset.sum_range_succ]
        have hlast : g1 (r + 1) = 0 := by simp [g1]
        rw [hlast, add_zero]
        apply Finset.sum_congr rfl; intro t ht
        have htr : t ≤ r := by have := Finset.mem_range.mp ht; omega
        simp [g1, htr]
      · have hm : min r s + 1 = min (r + 1) s + 1 := by omega
        rw [hm]
        apply Finset.sum_congr rfl; intro t ht
        have htr : t ≤ r := by have := Finset.mem_range.mp ht; omega
        simp [g1, htr]
    have hsum2 : ∑ t ∈ Finset.range (min r s + 1),
        (if s - t = 0 then (0 : DotAlgRing K u S) else
          dotAlgFDiv i (s - (t + 1)) * dotAlgEDiv i (r + 1 - (t + 1)) *
            dotAlgDiagSum (fun ν ↦
              quantumInteger (u : K)
                (weightPairing ν i + 2 * ((r - t : ℕ) : ℤ) + 1 - ((s - t : ℕ) : ℤ)) *
              qBinom (u : K) (weightPairing ν i + (r : ℤ) - (s : ℤ)) t)) =
        ∑ t ∈ Finset.range (min (r + 1) s + 1), g2 t := by
      conv_rhs => rw [Finset.sum_range_succ']
      have hg2_0 : g2 0 = 0 := by simp [g2]
      rw [hg2_0, add_zero]
      by_cases hrs : s ≤ r
      · have hm1 : min r s + 1 = s + 1 := by omega
        have hm2 : min (r + 1) s = s := by omega
        rw [hm1, hm2, Finset.sum_range_succ]
        simp only [Nat.sub_self, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl; intro t ht
        have hts : t < s := Finset.mem_range.mp ht
        have hne : s - t ≠ 0 := by omega
        simp [g2, hne]
      · have hm1 : min r s + 1 = r + 1 := by omega
        have hm2 : min (r + 1) s = r + 1 := by omega
        rw [hm1, hm2]
        apply Finset.sum_congr rfl; intro t ht
        have htr : t < r + 1 := Finset.mem_range.mp ht
        have hne : s - t ≠ 0 := by omega
        simp [g2, hne]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro t ht
    have ht_le : t ≤ min (r + 1) s := by have := Finset.mem_range.mp ht; omega
    by_cases ht0 : t = 0
    · subst ht0
      have h0 : ¬ (1 ≤ (0 : ℕ)) := by omega
      simp only [g1, g2, Nat.zero_le, ↓reduceIte, h0, add_zero, Nat.sub_zero,
        CharP.cast_eq_zero, sub_zero, qBinom_zero_right, mul_one, Nat.cast_add, Nat.cast_one]
    · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      by_cases hkr : k + 1 ≤ r
      · simp only [g1, g2, hkr, ↓reduceIte, Nat.le_add_left 1 k, Nat.add_sub_cancel]
        rw [← mul_add, dotAlgDiagSum_add]
        congr 1; congr 1; funext ν
        have hkr' : k ≤ r := by omega
        have hks' : k ≤ s := by omega
        have hc1 : ((r - k : ℕ) : ℤ) = (r : ℤ) - k := Nat.cast_sub hkr'
        have hc2 : ((s - k : ℕ) : ℤ) = (s : ℤ) - k := Nat.cast_sub hks'
        rw [hc1, hc2]
        have hstep := qBinom_switch_step_r hq (weightPairing ν i + (r : ℤ) - (s : ℤ)) r k
        have ha1 : (r + 1 - ((k + 1 : ℕ) : ℤ)) = (r : ℤ) - (k : ℤ) := by push_cast; ring
        have ha2 : weightPairing ν i + 2 * ((r : ℤ) - (k : ℤ)) + 1 - ((s : ℤ) - (k : ℤ)) =
            weightPairing ν i + (r : ℤ) - (s : ℤ) + (r : ℤ) + 1 - (k : ℤ) := by ring
        rw [ha1, ha2]; exact hstep
      · have hk_eq : k = r := by omega
        subst hk_eq
        simp only [g1, g2, hkr, ↓reduceIte, zero_add,
          Nat.le_add_left 1 k, Nat.add_sub_cancel, Nat.sub_self, CharP.cast_eq_zero, mul_zero]
        congr 1; congr 1; funext ν
        have hstep := qBinom_switch_step_r hq (weightPairing ν i + (k : ℤ) - (s : ℤ)) k k
        simp only [sub_self, quantumInteger_zero, zero_mul, zero_add] at hstep
        have hrs : k ≤ s := by omega
        have hc : ((s - k : ℕ) : ℤ) = (s : ℤ) - (k : ℤ) := Nat.cast_sub hrs
        rw [hc]
        have ha : weightPairing ν i + 0 + 1 - ((s : ℤ) - (k : ℤ)) =
            weightPairing ν i + (k : ℤ) - (s : ℤ) + (k : ℤ) + 1 - (k : ℤ) := by ring
        rw [ha]; exact hstep

/-- Divided-power commutator Eq. (4.1) on an idempotent in `DotAlgRing K u S`. -/
theorem dotAlgEDiv_mul_dotAlgFDiv {K : Type u} [Field K] {u : Kˣ}
    (hq : IsGenericQuantumParameter (u : K)) {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) (r s : ℕ) (ν : S) :
    dotAlgEDiv (u := u) (S := S) i r * dotAlgFDiv i s * DotAlgRing.idemp u ν =
      ∑ t ∈ Finset.range (min r s + 1),
        qBinom (u : K) (weightPairing ν.val i + (r : ℤ) - (s : ℤ)) t •
          (dotAlgFDiv i (s - t) * dotAlgEDiv i (r - t) * DotAlgRing.idemp u ν) := by
  rw [dotAlgEDiv_mul_dotAlgFDiv_global hq i r s, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro t _
  rw [mul_assoc, dotAlgDiagSum_mul_idemp, mul_smul_comm]

end DividedPowers

end Papers.arxiv_1210_6437

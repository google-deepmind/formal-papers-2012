/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotyTensor

import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# $\mathfrak{sl}_2$-String Theory and Functoriality for `DotAlgRing`

Develops the finite-dimensional weight theory and functorial operations for `DotAlgRing`:

1. Elementary $\mathfrak{sl}_2$-string theory for `DotAlgRing K u S`-modules over a
   characteristic-zero field `K` with `u : Kˣ` transcendental over `ℚ`:
   `ringQInt_ne_zero_of_transcendental`, `sum_ringQInt_sl2`, `genE_smul_genF_pow_of_hw`,
   `genF_smul_genE_pow_of_lw`, `isDominant_of_max_weightHeight`, `active_weight_swap_of_lt`,
   `exists_active_dominant_perm`, and `active_weight_mem_dominatedFinset`.
2. Subset restriction `DotAlgRing.restrictFinset` (for any `S' ⊆ S`) and constant weight-shift
   invariance `DotAlgRing.shiftEquiv`.
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti HeckeAlgebra

namespace Papers.arxiv_1210_6437

universe u

/-! ### 1. $\mathfrak{sl}_2$-String Theory and Active-Weight Dominance for `DotAlgRing` -/

section Sl2Strings

open DotAlgRing

/-- For a transcendental parameter `u : Kˣ`, `ringQInt u a ≠ 0` whenever `a ≠ 0`. -/
theorem ringQInt_ne_zero_of_transcendental {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {a : ℤ} (ha : a ≠ 0) : ringQInt u a ≠ 0 := by
  have hsub := sub_inv_ne_zero_of_transcendental hq
  rw [ringQInt_eq_inv_mul_zpow_sub hsub]
  refine mul_ne_zero (inv_ne_zero hsub) ?_
  intro h0
  have heq : ((u ^ a : Kˣ) : K) = ((u ^ (-a) : Kˣ) : K) := sub_eq_zero.mp h0
  have hpow : (u : K) ^ (2 * a.natAbs) = 1 := by
    have h1 : (u : K) ^ (2 * a) = 1 := by
      have hu0 : (u : K) ≠ 0 := u.ne_zero
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at heq
      calc (u : K) ^ (2 * a) = (u : K) ^ a * (u : K) ^ a := by rw [two_mul, zpow_add₀ hu0]
        _ = (u : K) ^ (-a) * (u : K) ^ a := by rw [heq]
        _ = 1 := by rw [← zpow_add₀ hu0, neg_add_cancel, zpow_zero]
    rcases Int.natAbs_eq a with hpos | hneg
    · have : ((2 * a.natAbs : ℕ) : ℤ) = 2 * a := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← hpos]
      exact_mod_cast (by rw [← zpow_natCast, this]; exact h1 : ((u : K) ^ (2 * a.natAbs) : K) = 1)
    · have : -((2 * a.natAbs : ℕ) : ℤ) = 2 * a := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_neg, ← hneg]
      have hinv : ((u : K) ^ (2 * a.natAbs))⁻¹ = 1 := by
        rw [← zpow_natCast, ← zpow_neg, this]; exact h1
      exact inv_eq_one.mp hinv
  have hpos : 2 * a.natAbs ≠ 0 := by omega
  have h2 := pow_sub_pow_ne_zero_of_transcendental hq (j := 0) (k := 2 * a.natAbs) hpos
  simp [hpow] at h2

/-- Quantum $\mathfrak{sl}_2$ summation identity:
$\sum_{j=0}^{k} [d - 2j]_u = [k+1]_u [d - k]_u$. -/
theorem sum_ringQInt_sl2 {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (d : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ringQInt u (d - 2 * (j : ℤ)) =
      ringQInt u ((k : ℤ) + 1) * ringQInt u (d - (k : ℤ)) := by
  induction k with
  | zero =>
    simp [ringQInt_eq_inv_mul_zpow_sub hq, inv_mul_cancel₀ hq]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [ringQInt_eq_inv_mul_zpow_sub hq, Units.val_zpow_eq_zpow_val]
    have hu0 : (u : K) ≠ 0 := u.ne_zero
    have hmul : ∀ a b : ℤ, (u : K) ^ a * (u : K) ^ b = (u : K) ^ (a + b) := fun a b ↦
      (zpow_add₀ hu0 a b).symm
    have hsq : ((u : K) - (u : K)⁻¹) ^ 2 ≠ 0 := pow_ne_zero 2 hq
    apply mul_left_cancel₀ hsq
    have hc : ((u : K) - (u : K)⁻¹) * ((u : K) - (u : K)⁻¹)⁻¹ = 1 := mul_inv_cancel₀ hq
    have hlhs : ((u : K) - (u : K)⁻¹) ^ 2 *
        (((u : K) - (u : K)⁻¹)⁻¹ * ((u : K) ^ ((k : ℤ) + 1) - (u : K) ^ (-((k : ℤ) + 1))) *
          (((u : K) - (u : K)⁻¹)⁻¹ * ((u : K) ^ (d - (k : ℤ)) - (u : K) ^ (-(d - (k : ℤ))))) +
        ((u : K) - (u : K)⁻¹)⁻¹ *
          ((u : K) ^ (d - 2 * ((k + 1 : ℕ) : ℤ)) - (u : K) ^ (-(d - 2 * ((k + 1 : ℕ) : ℤ))))) =
        ((u : K) ^ ((k : ℤ) + 1) - (u : K) ^ (-((k : ℤ) + 1))) *
          ((u : K) ^ (d - (k : ℤ)) - (u : K) ^ (-(d - (k : ℤ)))) +
        ((u : K) - (u : K)⁻¹) *
          ((u : K) ^ (d - 2 * ((k + 1 : ℕ) : ℤ)) - (u : K) ^ (-(d - 2 * ((k + 1 : ℕ) : ℤ)))) := by
      calc ((u : K) - (u : K)⁻¹) ^ 2 *
            (((u : K) - (u : K)⁻¹)⁻¹ * ((u : K) ^ ((k : ℤ) + 1) - (u : K) ^ (-((k : ℤ) + 1))) *
              (((u : K) - (u : K)⁻¹)⁻¹ * ((u : K) ^ (d - (k : ℤ)) - (u : K) ^ (-(d - (k : ℤ))))) +
            ((u : K) - (u : K)⁻¹)⁻¹ *
              ((u : K) ^ (d - 2 * ((k + 1 : ℕ) : ℤ)) - (u : K) ^ (-(d - 2 * ((k + 1 : ℕ) : ℤ)))))
          = (((u : K) - (u : K)⁻¹) * ((u : K) - (u : K)⁻¹)⁻¹) ^ 2 *
              (((u : K) ^ ((k : ℤ) + 1) - (u : K) ^ (-((k : ℤ) + 1))) *
                ((u : K) ^ (d - (k : ℤ)) - (u : K) ^ (-(d - (k : ℤ))))) +
            (((u : K) - (u : K)⁻¹) * ((u : K) - (u : K)⁻¹)⁻¹) * (((u : K) - (u : K)⁻¹) *
              ((u : K) ^ (d - 2 * ((k + 1 : ℕ) : ℤ)) -
                (u : K) ^ (-(d - 2 * ((k + 1 : ℕ) : ℤ))))) := by ring
        _ = _ := by rw [hc]; ring
    have hrhs : ((u : K) - (u : K)⁻¹) ^ 2 *
        (((u : K) - (u : K)⁻¹)⁻¹ *
            ((u : K) ^ (((k + 1 : ℕ) : ℤ) + 1) - (u : K) ^ (-(((k + 1 : ℕ) : ℤ) + 1))) *
          (((u : K) - (u : K)⁻¹)⁻¹ *
            ((u : K) ^ (d - ((k + 1 : ℕ) : ℤ)) - (u : K) ^ (-(d - ((k + 1 : ℕ) : ℤ)))))) =
        ((u : K) ^ (((k + 1 : ℕ) : ℤ) + 1) - (u : K) ^ (-(((k + 1 : ℕ) : ℤ) + 1))) *
          ((u : K) ^ (d - ((k + 1 : ℕ) : ℤ)) - (u : K) ^ (-(d - ((k + 1 : ℕ) : ℤ)))) := by
      calc ((u : K) - (u : K)⁻¹) ^ 2 *
            (((u : K) - (u : K)⁻¹)⁻¹ *
                ((u : K) ^ (((k + 1 : ℕ) : ℤ) + 1) - (u : K) ^ (-(((k + 1 : ℕ) : ℤ) + 1))) *
              (((u : K) - (u : K)⁻¹)⁻¹ *
                ((u : K) ^ (d - ((k + 1 : ℕ) : ℤ)) - (u : K) ^ (-(d - ((k + 1 : ℕ) : ℤ))))))
          = (((u : K) - (u : K)⁻¹) * ((u : K) - (u : K)⁻¹)⁻¹) ^ 2 *
              (((u : K) ^ (((k + 1 : ℕ) : ℤ) + 1) - (u : K) ^ (-(((k + 1 : ℕ) : ℤ) + 1))) *
                ((u : K) ^ (d - ((k + 1 : ℕ) : ℤ)) - (u : K) ^ (-(d - ((k + 1 : ℕ) : ℤ))))) := by
              ring
        _ = _ := by rw [hc]; ring
    rw [hlhs, hrhs]
    have hmul_u : ∀ x : ℤ, (u : K) * (u : K) ^ x = (u : K) ^ (1 + x) := fun x ↦ by
      rw [zpow_add₀ hu0, zpow_one]
    have hmul_uinv : ∀ x : ℤ, (u : K)⁻¹ * (u : K) ^ x = (u : K) ^ (-1 + x) := fun x ↦ by
      rw [zpow_add₀ hu0, zpow_neg_one]
    simp only [sub_mul, mul_sub, hmul, hmul_u, hmul_uinv]
    have e1 : (k : ℤ) + 1 + (d - (k : ℤ)) =
        ((k + 1 : ℕ) : ℤ) + 1 + (d - ((k + 1 : ℕ) : ℤ)) := by push_cast; omega
    have e2 : -((k : ℤ) + 1) + -(d - (k : ℤ)) =
        -(((k + 1 : ℕ) : ℤ) + 1) + -(d - ((k + 1 : ℕ) : ℤ)) := by push_cast; omega
    have e3 : (k : ℤ) + 1 + -(d - (k : ℤ)) = -1 + -(d - 2 * ((k + 1 : ℕ) : ℤ)) := by
      push_cast; omega
    have e4 : -((k : ℤ) + 1) + (d - (k : ℤ)) = 1 + (d - 2 * ((k + 1 : ℕ) : ℤ)) := by
      push_cast; omega
    have e5 : 1 + -(d - 2 * ((k + 1 : ℕ) : ℤ)) =
        ((k + 1 : ℕ) : ℤ) + 1 + -(d - ((k + 1 : ℕ) : ℤ)) := by push_cast; omega
    have e6 : -1 + (d - 2 * ((k + 1 : ℕ) : ℤ)) =
        -(((k + 1 : ℕ) : ℤ) + 1) + (d - ((k + 1 : ℕ) : ℤ)) := by push_cast; omega
    rw [e1, e2, e3, e4, e5, e6]
    ring

/-- Weight shift of `(genF u i)^k * idemp u ν`: either lies at `ν - k • α_i` or vanishes. -/
theorem genF_pow_mul_idemp {R : Type u} [CommRing R] {u : Rˣ} {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) (ν : S) :
    ∀ k : ℕ, genF (R := R) u i ^ k * idemp u ν =
      if h : ν.val - (k : ℤ) • simpleRoot i ∈ S then
        idemp u ⟨ν.val - (k : ℤ) • simpleRoot i, h⟩ * genF u i ^ k
      else 0
  | 0 => by simp [ν.property]
  | k + 1 => by
    rw [pow_succ', mul_assoc, genF_pow_mul_idemp i ν k]
    by_cases hk : ν.val - (k : ℤ) • simpleRoot i ∈ S
    · simp only [hk, ↓reduceDIte, ← mul_assoc, f_mul_idemp]
      have hsub : ν.val - (k : ℤ) • simpleRoot i - simpleRoot i =
          ν.val - ((k + 1 : ℕ) : ℤ) • simpleRoot i := by
        push_cast; rw [add_smul, one_smul, sub_sub]
      by_cases hk1 : ν.val - ((k + 1 : ℕ) : ℤ) • simpleRoot i ∈ S
      · have hk1' : ν.val - (k : ℤ) • simpleRoot i - simpleRoot i ∈ S := hsub.symm ▸ hk1
        simp only [hk1, hk1', ↓reduceDIte]
        have hsub' : (⟨ν.val - (k : ℤ) • simpleRoot i - simpleRoot i, hk1'⟩ : S) =
            ⟨ν.val - ((k + 1 : ℕ) : ℤ) • simpleRoot i, hk1⟩ := Subtype.ext hsub
        rw [hsub', mul_assoc, ← pow_succ']
      · have hk1' : ν.val - (k : ℤ) • simpleRoot i - simpleRoot i ∉ S := fun h ↦ hk1 (hsub ▸ h)
        simp only [hk1, hk1', ↓reduceDIte, zero_mul]
    · simp only [hk, ↓reduceDIte, mul_zero]
      by_cases hk1 : ν.val - ((k + 1 : ℕ) : ℤ) • simpleRoot i ∈ S
      · simp only [hk1, ↓reduceDIte]
        rw [← mul_assoc, idemp_mul_f]
        have hadd : ν.val - ((k + 1 : ℕ) : ℤ) • simpleRoot i + simpleRoot i =
            ν.val - (k : ℤ) • simpleRoot i := by
          push_cast; rw [add_smul, one_smul]; abel
        have hnot : ν.val - ((k + 1 : ℕ) : ℤ) • simpleRoot i + simpleRoot i ∉ S := fun h ↦
          hk (hadd ▸ h)
        simp only [hnot, ↓reduceDIte, zero_mul]
      · simp only [hk1, ↓reduceDIte]

/-- Action of `genE u i` on `(genF u i)^(k+1) • v` when `genE u i • v = 0` and
`idemp u ν • v = v`. -/
theorem genE_smul_genF_pow_of_hw {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} {S : Finset (GlWeight m)} {M : Type*} [AddCommGroup M] [Module K M]
    [Module (DotAlgRing K u S) M] [IsScalarTower K (DotAlgRing K u S) M]
    (i : Fin (m - 1)) (ν : S) {v : M} (hv_wt : idemp u ν • v = v)
    (hv_E : (genE u i : DotAlgRing K u S) • v = 0) :
    ∀ k : ℕ, (genE u i : DotAlgRing K u S) • ((genF u i : DotAlgRing K u S) ^ (k + 1) • v) =
      (ringQInt u ((k : ℤ) + 1) * ringQInt u (weightPairing ν.val i - (k : ℤ))) •
        ((genF u i : DotAlgRing K u S) ^ k • v) := by
  have hsum_rec : ∀ k : ℕ,
      (genE u i : DotAlgRing K u S) • ((genF u i : DotAlgRing K u S) ^ (k + 1) • v) =
        (∑ j ∈ Finset.range (k + 1), ringQInt u (weightPairing ν.val i - 2 * (j : ℤ))) •
          ((genF u i : DotAlgRing K u S) ^ k • v) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, pow_one, pow_zero, one_smul, Finset.range_one, Finset.sum_singleton,
        Nat.cast_zero, mul_zero, sub_zero]
      have hcomm : (genE u i * genF u i : DotAlgRing K u S) =
          genF u i * genE u i + ∑ η : S, ringQInt u (weightPairing η.val i) • idemp u η :=
        eq_add_of_sub_eq' (ef_comm_same i)
      rw [← mul_smul, hcomm, add_smul, mul_smul, hv_E, smul_zero, zero_add, Finset.sum_smul]
      rw [Finset.sum_eq_single ν]
      · rw [smul_assoc, hv_wt]
      · intro η _ hη
        rw [smul_assoc, ← hv_wt, ← mul_smul, idemp_mul, ite_eq_right hη, zero_smul, smul_zero]
      · intro h; exact absurd (Finset.mem_univ ν) h
    | succ k ih =>
      rw [pow_succ', mul_smul, ← mul_smul (genE u i)]
      have hcomm : (genE u i * genF u i : DotAlgRing K u S) =
          genF u i * genE u i + ∑ η : S, ringQInt u (weightPairing η.val i) • idemp u η :=
        eq_add_of_sub_eq' (ef_comm_same i)
      rw [hcomm, add_smul, mul_smul, ih, smul_comm, ← mul_smul, ← pow_succ']
      have hmid : (∑ η : S, ringQInt u (weightPairing η.val i) • idemp u η) •
          ((genF u i : DotAlgRing K u S) ^ (k + 1) • v) =
          ringQInt u (weightPairing ν.val i - 2 * ((k + 1 : ℕ) : ℤ)) •
            ((genF u i : DotAlgRing K u S) ^ (k + 1) • v) := by
        rw [← hv_wt, ← mul_smul (genF u i ^ (k + 1)), genF_pow_mul_idemp]
        by_cases hk : ν.val - ((k + 1 : ℕ) : ℤ) • simpleRoot i ∈ S
        · simp only [hk, ↓reduceDIte]
          let η₀ : S := ⟨ν.val - ((k + 1 : ℕ) : ℤ) • simpleRoot i, hk⟩
          rw [Finset.sum_smul, Finset.sum_eq_single η₀]
          · rw [smul_assoc, ← mul_smul, ← mul_assoc, idemp_mul]
            simp only [η₀, ↓reduceIte]
            congr 2
            have hp : weightPairing η₀.val i = weightPairing ν.val i - 2 * ((k + 1 : ℕ) : ℤ) := by
              simp only [η₀, weightPairing, Pi.sub_apply, Pi.smul_apply, simpleRoot, smul_eq_mul]
              have hne : i.val + 1 ≠ i.val := by omega
              simp only [hne, ↓reduceIte]; ring
            rw [hp]
          · intro η _ hη
            rw [smul_assoc, ← mul_smul, ← mul_assoc, idemp_mul, ite_eq_right hη, zero_mul,
              zero_smul, smul_zero]
          · intro h; exact absurd (Finset.mem_univ η₀) h
        · simp only [hk, ↓reduceDIte, zero_smul, smul_zero]
      rw [hmid, ← add_smul, ← Finset.sum_range_succ]
  intro k
  rw [hsum_rec k, sum_ringQInt_sl2 hq]

/-- In any finite-dimensional `DotAlgRing K u S`-module (with `u` transcendental), every active
weight `μ : S` maximizing `weightHeight` is dominant. -/
theorem isDominant_of_max_weightHeight {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} {S : Finset (GlWeight m)}
    {M : Type*} [AddCommGroup M] [Module K M] [Module (DotAlgRing K u S) M]
    [IsScalarTower K (DotAlgRing K u S) M]
    {μ : S} {v : M} (hv_ne : v ≠ 0) (hv_wt : idemp u μ • v = v)
    (hv_E : ∀ i : Fin (m - 1), (genE u i : DotAlgRing K u S) • v = 0) :
    IsDominant μ.val := by
  classical
  intro i
  have hex : ∃ k : ℕ, (genF u i : DotAlgRing K u S) ^ k • v = 0 := by
    let bound : ℕ := (S.sup fun η ↦ (weightHeight μ.val - weightHeight η).toNat) + 1
    refine ⟨bound, ?_⟩
    rw [← hv_wt, ← mul_smul, genF_pow_mul_idemp]
    have hnot : μ.val - (bound : ℤ) • simpleRoot i ∉ S := by
      intro hm
      have hle : (weightHeight μ.val - weightHeight (μ.val - (bound : ℤ) • simpleRoot i)).toNat ≤
          S.sup fun η ↦ (weightHeight μ.val - weightHeight η).toNat :=
        Finset.le_sup (f := fun η ↦ (weightHeight μ.val - weightHeight η).toNat) hm
      have hwh : weightHeight (μ.val - (bound : ℤ) • simpleRoot i) =
          weightHeight μ.val - bound := by
        have hsm : ∀ (n : ℕ), weightHeight (μ.val - (n : ℤ) • simpleRoot i) =
            weightHeight μ.val - n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            have h1 : μ.val - ((n + 1 : ℕ) : ℤ) • simpleRoot i + simpleRoot i =
                μ.val - (n : ℤ) • simpleRoot i := by
              push_cast; rw [add_smul, one_smul]; abel
            have h2 := congrArg weightHeight h1
            rw [weightHeight_add, weightHeight_simpleRoot, ih] at h2
            omega
        exact hsm bound
      omega
    simp only [hnot, ↓reduceDIte, zero_smul]
  let k0 := Nat.find hex
  have hk0_zero : (genF u i : DotAlgRing K u S) ^ k0 • v = 0 := Nat.find_spec hex
  have hk0_pos : 0 < k0 := by
    by_contra h0
    have heq : k0 = 0 := by omega
    rw [heq, pow_zero, one_smul] at hk0_zero
    exact hv_ne hk0_zero
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk0_pos)
  have hvk_ne : (genF u i : DotAlgRing K u S) ^ k • v ≠ 0 :=
    Nat.find_min hex (by omega)
  have hE0 :
      (genE u i : DotAlgRing K u S) • ((genF u i : DotAlgRing K u S) ^ (k + 1) • v) = 0 := by
    rw [← Nat.succ_eq_add_one, ← hk, hk0_zero, smul_zero]
  rw [genE_smul_genF_pow_of_hw (sub_inv_ne_zero_of_transcendental hq) i μ hv_wt (hv_E i)] at hE0
  have hcoeff : ringQInt u ((k : ℤ) + 1) * ringQInt u (weightPairing μ.val i - (k : ℤ)) = 0 :=
    (smul_eq_zero.mp hE0).resolve_right hvk_ne
  have hne1 : ringQInt u ((k : ℤ) + 1) ≠ 0 :=
    ringQInt_ne_zero_of_transcendental hq (by omega)
  have hzero2 : ringQInt u (weightPairing μ.val i - (k : ℤ)) = 0 :=
    (mul_eq_zero.mp hcoeff).resolve_left hne1
  have hdiff : weightPairing μ.val i - (k : ℤ) = 0 := by
    by_contra hne
    exact ringQInt_ne_zero_of_transcendental hq hne hzero2
  simp only [weightPairing] at hdiff
  omega

/-- Weight shift of `(genE u i)^k * idemp u ν`: either lies at `ν + k • α_i` or vanishes. -/
theorem genE_pow_mul_idemp {R : Type u} [CommRing R] {u : Rˣ} {m : ℕ} {S : Finset (GlWeight m)}
    (i : Fin (m - 1)) (ν : S) :
    ∀ k : ℕ, genE (R := R) u i ^ k * idemp u ν =
      if h : ν.val + (k : ℤ) • simpleRoot i ∈ S then
        idemp u ⟨ν.val + (k : ℤ) • simpleRoot i, h⟩ * genE u i ^ k
      else 0
  | 0 => by simp [ν.property]
  | k + 1 => by
    rw [pow_succ', mul_assoc, genE_pow_mul_idemp i ν k]
    by_cases hk : ν.val + (k : ℤ) • simpleRoot i ∈ S
    · simp only [hk, ↓reduceDIte, ← mul_assoc, e_mul_idemp]
      have hadd : ν.val + (k : ℤ) • simpleRoot i + simpleRoot i =
          ν.val + ((k + 1 : ℕ) : ℤ) • simpleRoot i := by
        push_cast; rw [add_smul, one_smul, add_assoc]
      by_cases hk1 : ν.val + ((k + 1 : ℕ) : ℤ) • simpleRoot i ∈ S
      · have hk1' : ν.val + (k : ℤ) • simpleRoot i + simpleRoot i ∈ S := hadd.symm ▸ hk1
        simp only [hk1, hk1', ↓reduceDIte]
        have hsub' : (⟨ν.val + (k : ℤ) • simpleRoot i + simpleRoot i, hk1'⟩ : S) =
            ⟨ν.val + ((k + 1 : ℕ) : ℤ) • simpleRoot i, hk1⟩ := Subtype.ext hadd
        rw [hsub', mul_assoc, ← pow_succ']
      · have hk1' : ν.val + (k : ℤ) • simpleRoot i + simpleRoot i ∉ S := fun h ↦ hk1 (hadd ▸ h)
        simp only [hk1, hk1', ↓reduceDIte, zero_mul]
    · simp only [hk, ↓reduceDIte, mul_zero]
      by_cases hk1 : ν.val + ((k + 1 : ℕ) : ℤ) • simpleRoot i ∈ S
      · simp only [hk1, ↓reduceDIte]
        rw [← mul_assoc, idemp_mul_e]
        have hsub' : ν.val + ((k + 1 : ℕ) : ℤ) • simpleRoot i - simpleRoot i =
            ν.val + (k : ℤ) • simpleRoot i := by
          push_cast; rw [add_smul, one_smul]; abel
        have hnot : ν.val + ((k + 1 : ℕ) : ℤ) • simpleRoot i - simpleRoot i ∉ S := fun h ↦
          hk (hsub' ▸ h)
        simp only [hnot, ↓reduceDIte, zero_mul]
      · simp only [hk1, ↓reduceDIte]

/-- Dual $\mathfrak{sl}_2$ action: `genF u i` on `(genE u i)^(k+1) • z` when `genF u i • z = 0`
and `idemp u ξ • z = z`. -/
theorem genF_smul_genE_pow_of_lw {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} {S : Finset (GlWeight m)} {M : Type*} [AddCommGroup M] [Module K M]
    [Module (DotAlgRing K u S) M] [IsScalarTower K (DotAlgRing K u S) M]
    (i : Fin (m - 1)) (ξ : S) {z : M} (hz_wt : idemp u ξ • z = z)
    (hz_F : (genF u i : DotAlgRing K u S) • z = 0) :
    ∀ k : ℕ, (genF u i : DotAlgRing K u S) • ((genE u i : DotAlgRing K u S) ^ (k + 1) • z) =
      (ringQInt u ((k : ℤ) + 1) * ringQInt u (-weightPairing ξ.val i - (k : ℤ))) •
        ((genE u i : DotAlgRing K u S) ^ k • z) := by
  have hneg_qInt : ∀ a : ℤ, -ringQInt u a = ringQInt u (-a) := fun a ↦ by
    rw [ringQInt_eq_inv_mul_zpow_sub hq, ringQInt_eq_inv_mul_zpow_sub hq, neg_neg, ← mul_neg,
      neg_sub]
  have hsum_rec : ∀ k : ℕ,
      (genF u i : DotAlgRing K u S) • ((genE u i : DotAlgRing K u S) ^ (k + 1) • z) =
        (∑ j ∈ Finset.range (k + 1), ringQInt u (-weightPairing ξ.val i - 2 * (j : ℤ))) •
          ((genE u i : DotAlgRing K u S) ^ k • z) := by
    intro k
    induction k with
    | zero =>
      simp only [zero_add, pow_one, pow_zero, one_smul, Finset.range_one, Finset.sum_singleton,
        Nat.cast_zero, mul_zero, sub_zero]
      have hcomm : (genF u i * genE u i : DotAlgRing K u S) =
          genE u i * genF u i - ∑ η : S, ringQInt u (weightPairing η.val i) • idemp u η := by
        have h := ef_comm_same (R := K) (u := u) (S := S) i
        calc (genF u i * genE u i : DotAlgRing K u S)
            = genE u i * genF u i - (genE u i * genF u i - genF u i * genE u i) := by abel
          _ = genE u i * genF u i - ∑ η : S, ringQInt u (weightPairing η.val i) • idemp u η := by
              rw [h]
      rw [← mul_smul, hcomm, sub_smul, mul_smul, hz_F, smul_zero, zero_sub, Finset.sum_smul]
      rw [Finset.sum_eq_single ξ]
      · rw [smul_assoc, hz_wt, ← neg_smul, hneg_qInt]
      · intro η _ hη
        rw [smul_assoc, ← hz_wt, ← mul_smul, idemp_mul, ite_eq_right hη, zero_smul, smul_zero]
      · intro h; exact absurd (Finset.mem_univ ξ) h
    | succ k ih =>
      rw [pow_succ', mul_smul, ← mul_smul (genF u i)]
      have hcomm : (genF u i * genE u i : DotAlgRing K u S) =
          genE u i * genF u i - ∑ η : S, ringQInt u (weightPairing η.val i) • idemp u η := by
        have h := ef_comm_same (R := K) (u := u) (S := S) i
        calc (genF u i * genE u i : DotAlgRing K u S)
            = genE u i * genF u i - (genE u i * genF u i - genF u i * genE u i) := by abel
          _ = genE u i * genF u i - ∑ η : S, ringQInt u (weightPairing η.val i) • idemp u η := by
              rw [h]
      rw [hcomm, sub_smul, mul_smul, ih, smul_comm, ← mul_smul, ← pow_succ']
      have hmid : -((∑ η : S, ringQInt u (weightPairing η.val i) • idemp u η) •
          ((genE u i : DotAlgRing K u S) ^ (k + 1) • z)) =
          ringQInt u (-weightPairing ξ.val i - 2 * ((k + 1 : ℕ) : ℤ)) •
            ((genE u i : DotAlgRing K u S) ^ (k + 1) • z) := by
        rw [← hz_wt, ← mul_smul (genE u i ^ (k + 1)), genE_pow_mul_idemp]
        by_cases hk : ξ.val + ((k + 1 : ℕ) : ℤ) • simpleRoot i ∈ S
        · simp only [hk, ↓reduceDIte]
          let η₀ : S := ⟨ξ.val + ((k + 1 : ℕ) : ℤ) • simpleRoot i, hk⟩
          rw [Finset.sum_smul, Finset.sum_eq_single η₀]
          · rw [smul_assoc, ← mul_smul, ← mul_assoc, idemp_mul]
            simp only [η₀, ↓reduceIte, ← neg_smul, hneg_qInt]
            congr 2
            have hp : -weightPairing η₀.val i = -weightPairing ξ.val i - 2 * ((k + 1 : ℕ) : ℤ) := by
              simp only [η₀, weightPairing, Pi.add_apply, Pi.smul_apply, simpleRoot, smul_eq_mul]
              have hne : i.val + 1 ≠ i.val := by omega
              simp only [hne, ↓reduceIte]; ring
            rw [hp]
          · intro η _ hη
            rw [smul_assoc, ← mul_smul, ← mul_assoc, idemp_mul, ite_eq_right hη, zero_mul,
              zero_smul, smul_zero]
          · intro h; exact absurd (Finset.mem_univ η₀) h
        · simp only [hk, ↓reduceDIte, zero_smul, smul_zero, neg_zero]
      rw [sub_eq_add_neg, hmid, ← add_smul, ← Finset.sum_range_succ]
  intro k
  rw [hsum_rec k, sum_ringQInt_sl2 hq]

/-- Adjacent-swap closure of active weights in any `DotAlgRing K u S`-module:
if `ν : S` is active and `ν_i < ν_{i+1}`, then `ν ∘ swap i (i+1)` lies in `S` and is active. -/
theorem active_weight_swap_of_lt {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} {S : Finset (GlWeight m)}
    {M : Type*} [AddCommGroup M] [Module K M] [Module (DotAlgRing K u S) M]
    [IsScalarTower K (DotAlgRing K u S) M]
    {ν : S} {v : M} (hv_ne : v ≠ 0) (hv_wt : idemp u ν • v = v)
    (i : Fin (m - 1)) (hlt : ν.val ⟨i.val, by omega⟩ < ν.val ⟨i.val + 1, by omega⟩) :
    ∃ (hmem : ν.val ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin m) ⟨i.val + 1, by omega⟩ ∈ S) (w : M),
      w ≠ 0 ∧
        idemp u ⟨ν.val ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin m) ⟨i.val + 1, by omega⟩, hmem⟩ •
          w = w := by
  classical
  have hsub := sub_inv_ne_zero_of_transcendental hq
  have hexF : ∃ q : ℕ, (genF u i : DotAlgRing K u S) ^ q • v = 0 := by
    let bound : ℕ := (S.sup fun η ↦ (weightHeight ν.val - weightHeight η).toNat) + 1
    refine ⟨bound, ?_⟩
    rw [← hv_wt, ← mul_smul, genF_pow_mul_idemp]
    have hnot : ν.val - (bound : ℤ) • simpleRoot i ∉ S := by
      intro hm
      have hle : (weightHeight ν.val - weightHeight (ν.val - (bound : ℤ) • simpleRoot i)).toNat ≤
          S.sup fun η ↦ (weightHeight ν.val - weightHeight η).toNat :=
        Finset.le_sup (f := fun η ↦ (weightHeight ν.val - weightHeight η).toNat) hm
      have hwh : weightHeight (ν.val - (bound : ℤ) • simpleRoot i) =
          weightHeight ν.val - bound := by
        have hsm : ∀ n : ℕ, weightHeight (ν.val - (n : ℤ) • simpleRoot i) =
            weightHeight ν.val - n := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            have h1 : ν.val - ((n + 1 : ℕ) : ℤ) • simpleRoot i + simpleRoot i =
                ν.val - (n : ℤ) • simpleRoot i := by push_cast; rw [add_smul, one_smul]; abel
            have h2 := congrArg weightHeight h1
            rw [weightHeight_add, weightHeight_simpleRoot, ih] at h2; omega
        exact hsm bound
      omega
    simp only [hnot, ↓reduceDIte, zero_smul]
  let q0 := Nat.find hexF
  have hq0_zero : (genF u i : DotAlgRing K u S) ^ q0 • v = 0 := Nat.find_spec hexF
  have hq0_pos : 0 < q0 := by
    by_contra h0; have heq : q0 = 0 := by omega
    rw [heq, pow_zero, one_smul] at hq0_zero; exact hv_ne hq0_zero
  obtain ⟨q, hq_succ⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq0_pos)
  set z : M := (genF u i : DotAlgRing K u S) ^ q • v
  have hz_ne : z ≠ 0 := Nat.find_min hexF (by omega)
  have hz_F : (genF u i : DotAlgRing K u S) • z = 0 := by
    dsimp only [z]; rw [← mul_smul, ← pow_succ', ← Nat.succ_eq_add_one, ← hq_succ]; exact hq0_zero
  have hξ_mem : ν.val - (q : ℤ) • simpleRoot i ∈ S := by
    by_contra hm; apply hz_ne; dsimp only [z]
    rw [← hv_wt, ← mul_smul, genF_pow_mul_idemp]; simp only [hm, ↓reduceDIte, zero_smul]
  let ξ : S := ⟨ν.val - (q : ℤ) • simpleRoot i, hξ_mem⟩
  have hz_wt : idemp u ξ • z = z := by
    dsimp only [z]; rw [← hv_wt, ← mul_smul (genF u i ^ q), genF_pow_mul_idemp]
    simp only [hξ_mem, ↓reduceDIte, ← mul_smul, ← mul_assoc, idemp_mul, ξ, ↓reduceIte]
  let δ : ℕ := (ν.val ⟨i.val + 1, by omega⟩ - ν.val ⟨i.val, by omega⟩).toNat
  have hδ : (δ : ℤ) = ν.val ⟨i.val + 1, by omega⟩ - ν.val ⟨i.val, by omega⟩ :=
    Int.toNat_of_nonneg (by omega)
  have hneg_wp : -weightPairing ξ.val i = (δ : ℤ) + 2 * (q : ℤ) := by
    simp only [ξ, weightPairing, Pi.sub_apply, Pi.smul_apply, simpleRoot, smul_eq_mul]
    have hne : i.val + 1 ≠ i.val := by omega
    simp only [hne, ↓reduceIte]; omega
  have hE_ne : ∀ k : ℕ, (k : ℤ) ≤ -weightPairing ξ.val i →
      (genE u i : DotAlgRing K u S) ^ k • z ≠ 0 := by
    intro k hk
    induction k with
    | zero => simpa using hz_ne
    | succ k ih =>
      intro h0
      have hF0 :
          (genF u i : DotAlgRing K u S) • ((genE u i : DotAlgRing K u S) ^ (k + 1) • z) = 0 := by
        rw [h0, smul_zero]
      rw [genF_smul_genE_pow_of_lw hsub i ξ hz_wt hz_F] at hF0
      have hne_c : ringQInt u ((k : ℤ) + 1) * ringQInt u (-weightPairing ξ.val i - (k : ℤ)) ≠ 0 :=
        mul_ne_zero (ringQInt_ne_zero_of_transcendental hq (by omega))
          (ringQInt_ne_zero_of_transcendental hq (by omega))
      exact ih (by omega) ((smul_eq_zero.mp hF0).resolve_left hne_c)
  have hwt_eq : ξ.val + ((q + δ : ℕ) : ℤ) • simpleRoot i =
      ν.val ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin m) ⟨i.val + 1, by omega⟩ := by
    funext j
    simp only [ξ, Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, simpleRoot,
      smul_eq_mul, Equiv.swap_apply_def]
    by_cases h1 : j = ⟨i.val, by omega⟩
    · subst h1
      simp only [↓reduceIte]; push_cast; omega
    · by_cases h2 : j = ⟨i.val + 1, by omega⟩
      · subst h2
        have hne : i.val + 1 ≠ i.val := by omega
        simp only [h1, ↓reduceIte, hne]; push_cast; omega
      · have h1' : j.val ≠ i.val := fun h ↦ h1 (Fin.ext h)
        have h2' : j.val ≠ i.val + 1 := fun h ↦ h2 (Fin.ext h)
        simp [h1, h2, h1', h2']
  have hw_ne : (genE u i : DotAlgRing K u S) ^ (q + δ) • z ≠ 0 :=
    hE_ne (q + δ) (by rw [hneg_wp]; push_cast; omega)
  have hmem : ν.val ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin m) ⟨i.val + 1, by omega⟩ ∈ S := by
    rw [← hwt_eq]
    by_contra hm
    apply hw_ne
    rw [← hz_wt, ← mul_smul, genE_pow_mul_idemp]
    simp only [hm, ↓reduceDIte, zero_smul]
  refine ⟨hmem, (genE u i : DotAlgRing K u S) ^ (q + δ) • z, hw_ne, ?_⟩
  rw [← hz_wt, ← mul_smul (genE u i ^ (q + δ)), genE_pow_mul_idemp]
  have hmem' : ξ.val + ((q + δ : ℕ) : ℤ) • simpleRoot i ∈ S := hwt_eq.symm ▸ hmem
  simp only [hmem', ↓reduceDIte, ← mul_smul, ← mul_assoc, idemp_mul]
  have hsub' : (⟨ν.val ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin m) ⟨i.val + 1, by omega⟩, hmem⟩ : S) =
      ⟨ξ.val + ((q + δ : ℕ) : ℤ) • simpleRoot i, hmem'⟩ := Subtype.ext hwt_eq.symm
  simp [hsub']

/-- By bubble-sorting via `active_weight_swap_of_lt`, every active weight `ν : S` of a
`DotAlgRing K u S`-module has a dominant permutation `ν ∘ σ ∈ S` that is also active. -/
theorem exists_active_dominant_perm {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} {S : Finset (GlWeight m)}
    {M : Type*} [AddCommGroup M] [Module K M] [Module (DotAlgRing K u S) M]
    [IsScalarTower K (DotAlgRing K u S) M]
    (ν : S) (v : M) (hv_ne : v ≠ 0) (hv_wt : idemp u ν • v = v) :
    ∃ (σ : Equiv.Perm (Fin m)) (hmem : ν.val ∘ σ ∈ S) (w : M),
      IsDominant (ν.val ∘ σ) ∧ w ≠ 0 ∧ idemp u ⟨ν.val ∘ σ, hmem⟩ • w = w := by
  classical
  let invCount : GlWeight m → ℕ := fun η ↦
    (Finset.univ.filter fun p : Fin m × Fin m ↦ p.fst < p.snd ∧ η p.fst < η p.snd).card
  have hrec : ∀ (n : ℕ) (η : S) (x : M), invCount η.val = n → x ≠ 0 → idemp u η • x = x →
      ∃ (σ : Equiv.Perm (Fin m)) (hmem : η.val ∘ σ ∈ S) (w : M),
        IsDominant (η.val ∘ σ) ∧ w ≠ 0 ∧ idemp u ⟨η.val ∘ σ, hmem⟩ • w = w := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro η x hcnt hx_ne hx_wt
      by_cases hdom : IsDominant η.val
      · exact ⟨1, η.property, x, hdom, hx_ne, hx_wt⟩
      · simp only [IsDominant, not_forall, not_le] at hdom
        rcases hdom with ⟨i, hi⟩
        obtain ⟨hmem', w', hw'_ne, hw'_wt⟩ := active_weight_swap_of_lt hq hx_ne hx_wt i hi
        let τ : Equiv.Perm (Fin m) := Equiv.swap ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩
        have hlt : invCount (η.val ∘ τ) < invCount η.val := by
          let invSet : GlWeight m → Finset (Fin m × Fin m) := fun f ↦
            Finset.univ.filter fun p : Fin m × Fin m ↦ p.fst < p.snd ∧ f p.fst < f p.snd
          let i0 : Fin m := ⟨i.val, by omega⟩
          let i1 : Fin m := ⟨i.val + 1, by omega⟩
          have hi01 : i0 < i1 := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
          have hinj : Function.Injective (fun p : Fin m × Fin m ↦ (τ p.fst, τ p.snd)) :=
            fun p q h ↦ Prod.ext (τ.injective (congrArg Prod.fst h))
              (τ.injective (congrArg Prod.snd h))
          have himg : (invSet (η.val ∘ τ)).image (fun p ↦ (τ p.fst, τ p.snd)) ⊂ invSet η.val := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro q hq'
              rcases Finset.mem_image.mp hq' with ⟨⟨a, b⟩, hab, rfl⟩
              rcases (Finset.mem_filter.mp hab).right with ⟨hab_lt, hval_lt⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hval_lt⟩
              have hne_pair : ¬ (a = i0 ∧ b = i1) := by
                rintro ⟨rfl, rfl⟩
                simp only [Function.comp_apply, τ, i0, i1, Equiv.swap_apply_left,
                  Equiv.swap_apply_right] at hval_lt
                omega
              have hab_val : a.val < b.val := hab_lt
              have hτ0 : τ i0 = i1 := Equiv.swap_apply_left _ _
              have hτ1 : τ i1 = i0 := Equiv.swap_apply_right _ _
              have hτ_other : ∀ x : Fin m, x ≠ i0 → x ≠ i1 → τ x = x := fun x h0 h1 ↦
                Equiv.swap_apply_of_ne_of_ne h0 h1
              by_cases ha0 : a = i0
              · subst ha0
                by_cases hb0 : b = i0
                · subst hb0; exact (lt_irrefl _ hab_lt).elim
                · by_cases hb1 : b = i1
                  · subst hb1; exact (hne_pair ⟨rfl, rfl⟩).elim
                  · rw [hτ0, hτ_other b hb0 hb1]
                    have : b.val ≠ i1.val := fun h ↦ hb1 (Fin.ext h)
                    exact Fin.mk_lt_mk.mpr (by dsimp only [i0, i1] at *; omega)
              · by_cases ha1 : a = i1
                · subst ha1
                  by_cases hb0 : b = i0
                  · subst hb0; dsimp only [i0, i1] at hab_val; omega
                  · by_cases hb1 : b = i1
                    · subst hb1; exact (lt_irrefl _ hab_lt).elim
                    · rw [hτ1, hτ_other b hb0 hb1]
                      exact lt_trans hi01 hab_lt
                · by_cases hb0 : b = i0
                  · subst hb0
                    rw [hτ_other a ha0 ha1, hτ0]
                    exact lt_trans hab_lt hi01
                  · by_cases hb1 : b = i1
                    · subst hb1
                      rw [hτ_other a ha0 ha1, hτ1]
                      have : a.val ≠ i0.val := fun h ↦ ha0 (Fin.ext h)
                      exact Fin.mk_lt_mk.mpr (by dsimp only [i0, i1] at *; omega)
                    · rw [hτ_other a ha0 ha1, hτ_other b hb0 hb1]
                      exact hab_lt
            · intro heq
              have hmem_pair : (i0, i1) ∈ invSet η.val :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi01, hi⟩
              rw [← heq] at hmem_pair
              rcases Finset.mem_image.mp hmem_pair with ⟨⟨a, b⟩, hab, heq'⟩
              have hinv : ∀ x, τ (τ x) = x := fun x ↦ by
                simp only [τ, Equiv.swap_apply_def]; split_ifs <;> simp_all
              have ha : a = i1 := by
                have h1 : τ a = i0 := congrArg Prod.fst heq'
                have h2 := hinv a
                rw [h1, show τ i0 = i1 from Equiv.swap_apply_left _ _] at h2
                exact h2.symm
              have hb : b = i0 := by
                have h1 : τ b = i1 := congrArg Prod.snd heq'
                have h2 := hinv b
                rw [h1, show τ i1 = i0 from Equiv.swap_apply_right _ _] at h2
                exact h2.symm
              have hab_lt : a < b := (Finset.mem_filter.mp hab).right.left
              rw [ha, hb] at hab_lt
              exact lt_asymm hi01 hab_lt
          calc invCount (η.val ∘ τ)
              = ((invSet (η.val ∘ τ)).image (fun p ↦ (τ p.fst, τ p.snd))).card :=
                (Finset.card_image_of_injective _ hinj).symm
            _ < (invSet η.val).card := Finset.card_lt_card himg
        obtain ⟨σ', hmem'', w'', hdom'', hw''_ne, hw''_wt⟩ :=
          ih (invCount (η.val ∘ τ)) (hcnt ▸ hlt) ⟨η.val ∘ τ, hmem'⟩ w' rfl hw'_ne hw'_wt
        exact ⟨σ'.trans τ, hmem'', w'', hdom'', hw''_ne, hw''_wt⟩
  exact hrec (invCount ν.val) ν v rfl hv_ne hv_wt

/-- In a simple `DotAlgRing K u S`-module `M` (with `u` transcendental), if `μ : S` is a
maximal-height active weight, then every active weight `ν : S` lies in `dominatedFinset μ.1`. -/
theorem active_weight_mem_dominatedFinset {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) {m : ℕ} {S : Finset (GlWeight m)}
    {M : Type*} [AddCommGroup M] [Module K M] [Module (DotAlgRing K u S) M]
    [IsScalarTower K (DotAlgRing K u S) M] [IsSimpleModule (DotAlgRing K u S) M]
    {μ : S} {v : M} (hv_ne : v ≠ 0) (hv_wt : idemp u μ • v = v)
    (hv_E : ∀ i : Fin (m - 1), (genE u i : DotAlgRing K u S) • v = 0)
    {ν : S} {w : M} (hw_ne : w ≠ 0) (hw_wt : idemp u ν • w = w) :
    ν.val ∈ dominatedFinset μ.val := by
  classical
  have hle_of_active : ∀ (η : S) (x : M), x ≠ 0 → idemp u η • x = x → DominanceLe η.val μ.val := by
    intro η x hx_ne hx_wt
    let f : DotAlgRing K u S →ₗ[DotAlgRing K u S] M :=
      LinearMap.toSpanSingleton (DotAlgRing K u S) M v
    have hsurj : Function.Surjective f := by
      have hne : LinearMap.range f ≠ ⊥ := by
        intro hbot
        have hv0 : v ∈ LinearMap.range f := ⟨1, by simp [f]⟩
        rw [hbot] at hv0; exact hv_ne hv0
      have htop : LinearMap.range f = ⊤ :=
        (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f)).resolve_left hne
      intro y
      have : y ∈ LinearMap.range f := by rw [htop]; trivial
      exact this
    obtain ⟨a, rfl⟩ := hsurj x
    have hmem_span : a ∈ Submodule.span K
        {b : DotAlgRing K u S | ∃ (l₁ l₂ : List (Fin (m - 1))) (ξ : S),
          b = wordF u l₁ * wordE u l₂ * idemp u ξ} := by
      rw [span_wordF_wordE_idemp_eq_top]; trivial
    have hex_term : ∃ (l₁ l₂ : List (Fin (m - 1))) (ξ : S),
        (idemp u η * (wordF u l₁ * wordE u l₂ * idemp u ξ)) • v ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : Submodule.span K
          {b : DotAlgRing K u S | ∃ (l₁ l₂ : List (Fin (m - 1))) (ξ : S),
            b = wordF u l₁ * wordE u l₂ * idemp u ξ} ≤
          LinearMap.ker
            (((LinearMap.toSpanSingleton (DotAlgRing K u S) M v).restrictScalars K).comp
              (LinearMap.mulLeft K (idemp u η))) := by
        rw [Submodule.span_le]
        rintro _ ⟨l₁, l₂, ξ, rfl⟩
        exact hall l₁ l₂ ξ
      have ha0 : (idemp u η * a) • v = 0 := hsub hmem_span
      rw [mul_smul] at ha0
      exact hx_ne (hx_wt.symm.trans ha0)
    rcases hex_term with ⟨l₁, l₂, ξ, hterm⟩
    have hξ : ξ = μ := by
      by_contra hne
      apply hterm
      rw [← hv_wt, ← mul_smul, mul_assoc, mul_assoc, mul_assoc, idemp_mul, ite_eq_right hne,
        mul_zero, mul_zero, mul_zero, zero_smul]
    subst ξ
    have hl2 : l₂ = [] := by
      cases l₂ with
      | nil => rfl
      | cons i t =>
        exfalso; apply hterm
        have hE_nil : ∀ (l : List (Fin (m - 1))), l ≠ [] →
            (wordE (R := K) u l : DotAlgRing K u S) • v = 0 := by
          intro l
          induction l with
          | nil => intro h; exact absurd rfl h
          | cons j tl ih =>
            intro _
            rw [wordE_cons, mul_smul]
            cases tl with
            | nil => rw [wordE_nil, one_smul, hv_E j]
            | cons j' tl' => rw [ih (List.cons_ne_nil _ _), smul_zero]
        rw [mul_smul, mul_smul, mul_smul, hv_wt, hE_nil (i :: t) (List.cons_ne_nil _ _),
          smul_zero, smul_zero]
    subst hl2
    rw [wordE_nil, mul_one] at hterm
    have hshift : ∀ (l : List (Fin (m - 1))) (η' ζ : S),
        (idemp (R := K) u η' * wordF u l * idemp u ζ) ≠ 0 →
        ζ.val = η'.val + (l.map fun i ↦ simpleRoot i).sum := by
      intro l
      induction l with
      | nil =>
        intro η' ζ hne
        rw [wordF_nil, mul_one, idemp_mul] at hne
        by_cases h : η' = ζ
        · subst h; simp
        · simp [h] at hne
      | cons i tl ih =>
        intro η' ζ hne
        rw [wordF_cons, ← mul_assoc, idemp_mul_f] at hne
        by_cases hmem : η'.val + simpleRoot i ∈ S
        · simp only [hmem, ↓reduceDIte] at hne
          rw [mul_assoc, mul_assoc] at hne
          have hne' :
              idemp (R := K) u ⟨η'.val + simpleRoot i, hmem⟩ * wordF u tl * idemp u ζ ≠ 0 := by
            intro h0; apply hne
            have h1 : (genF (R := K) u i * (idemp u ⟨η'.val + simpleRoot i, hmem⟩ *
                (wordF u tl * idemp u ζ))) = 0 := by
              rw [← mul_assoc (idemp u _), h0, mul_zero]
            exact h1
          have hrec := ih ⟨η'.val + simpleRoot i, hmem⟩ ζ hne'
          rw [List.map_cons, List.sum_cons, hrec]
          exact add_assoc _ _ _
        · simp [hmem] at hne
    have hnonzero : (idemp (R := K) u η * wordF u l₁ * idemp u μ) ≠ 0 := by
      intro h0; apply hterm
      rw [← mul_assoc, h0, zero_smul]
    have hsum_eq := hshift l₁ η μ hnonzero
    refine ⟨fun i ↦ l₁.count i, ?_⟩
    rw [hsum_eq]
    congr 1
    clear hnonzero hsum_eq hshift hterm
    induction l₁ with
    | nil => simp
    | cons j tl ih =>
      rw [List.map_cons, List.sum_cons, ih]
      have hcnt : ∀ i : Fin (m - 1),
          ((List.count i (j :: tl) : ℕ) : ℤ) • simpleRoot i =
            (if i = j then simpleRoot j else 0) + ((List.count i tl : ℕ) : ℤ) • simpleRoot i := by
        intro i
        rw [List.count_cons]
        by_cases hij : i = j
        · subst hij; simp [add_smul, add_comm]
        · have hne : (j == i) = false := beq_eq_false_iff_ne.mpr (Ne.symm hij)
          simp [hij, hne]
      simp_rw [hcnt, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro h; exact absurd (Finset.mem_univ j) h
  obtain ⟨σ, hmemσ, wσ, hdomσ, hwσ_ne, hwσ_wt⟩ := exists_active_dominant_perm hq ν w hw_ne hw_wt
  rw [mem_dominatedFinset]
  exact ⟨σ, hdomσ, hle_of_active ⟨ν.val ∘ σ, hmemσ⟩ wσ hwσ_ne hwσ_wt⟩

end Sl2Strings

/-! ### 2. Subset Restriction and Weight-Shift Functoriality of `DotAlgRing` -/

section Functoriality

open DotAlgRing

/-- Surjective restriction homomorphism `DotAlgRing R u S →ₐ[R] DotAlgRing R u S'` for any
subset `S' ⊆ S`, killing all idempotents `ν ∈ S \ S'`. -/
def DotAlgRing.restrictFinset {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    {S' S : Finset (GlWeight m)} (hSub : S' ⊆ S) :
    DotAlgRing R u S →ₐ[R] DotAlgRing R u S' :=
  let Φ : FreeAlgebra R (DotAlgGen m S) →ₐ[R] DotAlgRing R u S' :=
    FreeAlgebra.lift R fun g ↦ match g with
      | .idemp ν => if h : ν.val ∈ S' then idemp u ⟨ν.val, h⟩ else 0
      | .genE i => genE u i
      | .genF i => genF u i
  RingQuot.liftAlgHom R ⟨Φ, by
    intro a b hr
    cases hr with
    | idemp_mul ν ν' =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      by_cases h1 : ν.val ∈ S' <;> by_cases h2 : ν'.val ∈ S'
      · simp only [h1, h2, ↓reduceDIte, idemp_mul]
        by_cases h3 : ν = ν'
        · subst h3; simp [h1]
        · have hne : (⟨ν.val, h1⟩ : S') ≠ ⟨ν'.val, h2⟩ := fun h ↦
            h3 (Subtype.ext (congrArg (fun x : S' ↦ x.val) h))
          simp [h3, hne]
      · simp only [h1, h2, ↓reduceDIte, mul_zero]
        by_cases h3 : ν = ν'
        · subst h3; exact absurd h1 h2
        · simp [h3]
      · simp only [h1, h2, ↓reduceDIte, zero_mul]
        by_cases h3 : ν = ν'
        · subst h3; exact absurd h2 h1
        · simp [h3]
      · simp only [h1, h2, ↓reduceDIte, mul_zero]
        by_cases h3 : ν = ν'
        · subst h3; simp [h1]
        · simp [h3]
    | sum_idemp =>
      simp only [map_sum, map_one, Φ, FreeAlgebra.lift_ι_apply]
      have hbij : (∑ ν : S, if h : ν.val ∈ S' then idemp (R := R) u ⟨ν.val, h⟩ else 0) =
          ∑ ν : S', idemp (R := R) u ν := by
        symm
        refine Finset.sum_bij_ne_zero (fun ν _ _ ↦ ⟨ν.val, hSub ν.property⟩)
          (fun _ _ _ ↦ Finset.mem_univ _)
          (fun ν₁ _ _ ν₂ _ _ h ↦ Subtype.ext (congrArg (fun x : S ↦ x.val) h))
          (fun η _ hne ↦ by
            have hmem : η.val ∈ S' := by by_contra hm; exact hne (by simp [hm])
            refine ⟨⟨η.val, hmem⟩, Finset.mem_univ _, ?_, Subtype.ext rfl⟩
            intro h0; apply hne; simp [hmem, h0])
          (fun ν _ _ ↦ by simp [ν.property])
      rw [hbij, sum_idemp]
    | e_mul_idemp i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      by_cases h1 : ν.val ∈ S' <;> by_cases h2 : ν.val + simpleRoot i ∈ S
      · by_cases h3 : ν.val + simpleRoot i ∈ S'
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, e_mul_idemp]
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, zero_mul,
            e_mul_idemp]
      · have hnot : ν.val + simpleRoot i ∉ S' := fun h ↦ h2 (hSub h)
        simp only [h1, h2, hnot, ↓reduceDIte, map_zero, e_mul_idemp]
      · by_cases h3 : ν.val + simpleRoot i ∈ S'
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, mul_zero]
          rw [idemp_mul_e]
          have hsub' : ν.val + simpleRoot i - simpleRoot i = ν.val := add_sub_cancel_right _ _
          have hnot : ν.val + simpleRoot i - simpleRoot i ∉ S' := fun h ↦ h1 (by rwa [hsub'] at h)
          simp only [hnot, ↓reduceDIte]
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, mul_zero,
            zero_mul]
      · simp [h1, h2]
    | idemp_mul_e i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      by_cases h1 : ν.val ∈ S' <;> by_cases h2 : ν.val - simpleRoot i ∈ S
      · by_cases h3 : ν.val - simpleRoot i ∈ S'
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, idemp_mul_e]
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, mul_zero,
            idemp_mul_e]
      · have hnot : ν.val - simpleRoot i ∉ S' := fun h ↦ h2 (hSub h)
        simp only [h1, h2, hnot, ↓reduceDIte, map_zero, idemp_mul_e]
      · by_cases h3 : ν.val - simpleRoot i ∈ S'
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, zero_mul]
          rw [e_mul_idemp]
          have hadd : ν.val - simpleRoot i + simpleRoot i = ν.val := sub_add_cancel _ _
          have hnot : ν.val - simpleRoot i + simpleRoot i ∉ S' := fun h ↦ h1 (by rwa [hadd] at h)
          simp only [hnot, ↓reduceDIte]
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, mul_zero,
            zero_mul]
      · simp [h1, h2]
    | f_mul_idemp i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      by_cases h1 : ν.val ∈ S' <;> by_cases h2 : ν.val - simpleRoot i ∈ S
      · by_cases h3 : ν.val - simpleRoot i ∈ S'
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, f_mul_idemp]
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, zero_mul,
            f_mul_idemp]
      · have hnot : ν.val - simpleRoot i ∉ S' := fun h ↦ h2 (hSub h)
        simp only [h1, h2, hnot, ↓reduceDIte, map_zero, f_mul_idemp]
      · by_cases h3 : ν.val - simpleRoot i ∈ S'
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, mul_zero]
          rw [idemp_mul_f]
          have hadd : ν.val - simpleRoot i + simpleRoot i = ν.val := sub_add_cancel _ _
          have hnot : ν.val - simpleRoot i + simpleRoot i ∉ S' := fun h ↦ h1 (by rwa [hadd] at h)
          simp only [hnot, ↓reduceDIte]
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, mul_zero,
            zero_mul]
      · simp [h1, h2]
    | idemp_mul_f i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      by_cases h1 : ν.val ∈ S' <;> by_cases h2 : ν.val + simpleRoot i ∈ S
      · by_cases h3 : ν.val + simpleRoot i ∈ S'
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, idemp_mul_f]
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, mul_zero,
            idemp_mul_f]
      · have hnot : ν.val + simpleRoot i ∉ S' := fun h ↦ h2 (hSub h)
        simp only [h1, h2, hnot, ↓reduceDIte, map_zero, idemp_mul_f]
      · by_cases h3 : ν.val + simpleRoot i ∈ S'
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, zero_mul]
          rw [f_mul_idemp]
          have hsub' : ν.val + simpleRoot i - simpleRoot i = ν.val := add_sub_cancel_right _ _
          have hnot : ν.val + simpleRoot i - simpleRoot i ∉ S' := fun h ↦ h1 (by rwa [hsub'] at h)
          simp only [hnot, ↓reduceDIte]
        · simp only [h1, h2, h3, ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply, mul_zero,
            zero_mul]
      · simp [h1, h2]
    | ef_comm_same i =>
      simp only [map_sub, map_mul, map_sum, map_smul, Φ, FreeAlgebra.lift_ι_apply]
      rw [ef_comm_same]
      refine Finset.sum_bij_ne_zero (fun ν _ _ ↦ ⟨ν.val, hSub ν.property⟩)
        (fun _ _ _ ↦ Finset.mem_univ _)
        (fun ν₁ _ _ ν₂ _ _ h ↦ Subtype.ext (congrArg (fun x : S ↦ x.val) h))
        (fun η _ hne ↦ by
          have hmem : η.val ∈ S' := by by_contra hm; exact hne (by simp [hm])
          refine ⟨⟨η.val, hmem⟩, Finset.mem_univ _, ?_, Subtype.ext rfl⟩
          intro h0; apply hne; simp [hmem, h0])
        (fun ν _ _ ↦ by simp [ν.property])
    | ef_comm_ne hij => simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]; exact ef_comm_ne hij
    | serre_e hadj =>
      simp only [map_add, map_mul, map_smul, Φ, FreeAlgebra.lift_ι_apply]; exact serre_e hadj
    | serre_f hadj =>
      simp only [map_add, map_mul, map_smul, Φ, FreeAlgebra.lift_ι_apply]; exact serre_f hadj
    | ee_comm hfar => simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]; exact ee_comm hfar
    | ff_comm hfar => simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]; exact ff_comm hfar⟩

@[simp] theorem DotAlgRing.restrictFinset_idemp {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    {S' S : Finset (GlWeight m)} (hSub : S' ⊆ S) (ν : S) :
    DotAlgRing.restrictFinset (R := R) u hSub (idemp u ν) =
      if h : ν.val ∈ S' then idemp u ⟨ν.val, h⟩ else 0 := by
  simp [DotAlgRing.restrictFinset, idemp]

@[simp] theorem DotAlgRing.restrictFinset_genE {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    {S' S : Finset (GlWeight m)} (hSub : S' ⊆ S) (i : Fin (m - 1)) :
    DotAlgRing.restrictFinset (R := R) u hSub (genE u i) = genE u i := by
  simp [DotAlgRing.restrictFinset, genE]

@[simp] theorem DotAlgRing.restrictFinset_genF {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    {S' S : Finset (GlWeight m)} (hSub : S' ⊆ S) (i : Fin (m - 1)) :
    DotAlgRing.restrictFinset (R := R) u hSub (genF u i) = genF u i := by
  simp [DotAlgRing.restrictFinset, genF]

theorem DotAlgRing.restrictFinset_surjective {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    {S' S : Finset (GlWeight m)} (hSub : S' ⊆ S) :
    Function.Surjective (DotAlgRing.restrictFinset (R := R) u hSub) := by
  intro y
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective R (DotAlgRel (R := R) u S') y
  induction z using FreeAlgebra.induction with
  | grade0 c =>
    exact ⟨algebraMap R _ c, by rw [AlgHom.commutes, AlgHom.commutes]⟩
  | grade1 g =>
    cases g with
    | idemp ν =>
      exact ⟨idemp u ⟨ν.val, hSub ν.property⟩, by
        rw [DotAlgRing.restrictFinset_idemp]; simp [ν.property, idemp]⟩
    | genE i => exact ⟨genE u i, by rw [DotAlgRing.restrictFinset_genE]; rfl⟩
    | genF i => exact ⟨genF u i, by rw [DotAlgRing.restrictFinset_genF]; rfl⟩
  | add x₁ x₂ h₁ h₂ =>
    rcases h₁ with ⟨a₁, ha₁⟩; rcases h₂ with ⟨a₂, ha₂⟩
    exact ⟨a₁ + a₂, by rw [map_add, map_add, ha₁, ha₂]⟩
  | mul x₁ x₂ h₁ h₂ =>
    rcases h₁ with ⟨a₁, ha₁⟩; rcases h₂ with ⟨a₂, ha₂⟩
    exact ⟨a₁ * a₂, by rw [map_mul, map_mul, ha₁, ha₂]⟩

/-- Constant coordinate shift `shiftWeight c ν j = ν j + c` on `GlWeight m`. -/
def shiftWeight {m : ℕ} (c : ℤ) (ν : GlWeight m) : GlWeight m := fun j ↦ ν j + c

@[simp] theorem shiftWeight_apply {m : ℕ} (c : ℤ) (ν : GlWeight m) (j : Fin m) :
    shiftWeight c ν j = ν j + c := by rfl

theorem shiftWeight_injective {m : ℕ} (c : ℤ) : Function.Injective (shiftWeight (m := m) c) := by
  intro a b h; funext j; have := congrFun h j; simp only [shiftWeight] at this; omega

theorem shiftWeight_add_simpleRoot {m : ℕ} (c : ℤ) (ν : GlWeight m) (i : Fin (m - 1)) :
    shiftWeight c (ν + simpleRoot i) = shiftWeight c ν + simpleRoot i := by
  funext j; simp only [shiftWeight, Pi.add_apply]; omega

theorem shiftWeight_sub_simpleRoot {m : ℕ} (c : ℤ) (ν : GlWeight m) (i : Fin (m - 1)) :
    shiftWeight c (ν - simpleRoot i) = shiftWeight c ν - simpleRoot i := by
  funext j; simp only [shiftWeight, Pi.sub_apply]; omega

theorem weightPairing_shiftWeight {m : ℕ} (c : ℤ) (ν : GlWeight m) (i : Fin (m - 1)) :
    weightPairing (shiftWeight c ν) i = weightPairing ν i := by
  simp only [weightPairing, shiftWeight]; omega

theorem isDominant_shiftWeight {m : ℕ} (c : ℤ) (ν : GlWeight m) :
    IsDominant (shiftWeight c ν) ↔ IsDominant ν := by
  simp only [IsDominant, shiftWeight]; constructor <;> intro h i <;> have := h i <;> omega

theorem dominates_shiftWeight {m : ℕ} (c : ℤ) (lam ν : GlWeight m) :
    Dominates (shiftWeight c lam) (shiftWeight c ν) ↔ Dominates lam ν := by
  constructor
  · rintro ⟨σ, hdom, ⟨k, hk⟩⟩
    refine ⟨σ, fun i ↦ ?_, ⟨k, ?_⟩⟩
    · have h := hdom i; simp only [Function.comp_apply, shiftWeight] at h ⊢; omega
    · funext j; have h := congrFun hk j
      simp only [shiftWeight, Pi.add_apply, Function.comp_apply] at h ⊢; omega
  · rintro ⟨σ, hdom, ⟨k, hk⟩⟩
    refine ⟨σ, fun i ↦ ?_, ⟨k, ?_⟩⟩
    · have h := hdom i; simp only [Function.comp_apply, shiftWeight] at h ⊢; omega
    · funext j; have h := congrFun hk j
      simp only [shiftWeight, Pi.add_apply, Function.comp_apply] at h ⊢; omega

theorem dominatedFinset_shiftWeight {m : ℕ} (c : ℤ) (lam : GlWeight m) :
    dominatedFinset (shiftWeight c lam) = (dominatedFinset lam).image (shiftWeight c) := by
  ext η
  simp only [mem_dominatedFinset, Finset.mem_image]
  constructor
  · intro h
    refine ⟨shiftWeight (-c) η, ?_, by funext j; simp [shiftWeight]⟩
    have heq : shiftWeight c (shiftWeight (-c) η) = η := by funext j; simp [shiftWeight]
    exact (dominates_shiftWeight c lam (shiftWeight (-c) η)).mp (heq.symm ▸ h)
  · rintro ⟨ν, hν, rfl⟩
    exact (dominates_shiftWeight c lam ν).mpr hν

/-- Algebra homomorphism shifting all weights in `S` by a constant `c : ℤ`. -/
def DotAlgRing.shiftHom {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) (c : ℤ) :
    DotAlgRing R u S →ₐ[R] DotAlgRing R u (S.image (shiftWeight c)) :=
  let S' := S.image (shiftWeight c)
  let emb : S → S' := fun ν ↦ ⟨shiftWeight c ν.val, Finset.mem_image_of_mem _ ν.property⟩
  let Φ : FreeAlgebra R (DotAlgGen m S) →ₐ[R] DotAlgRing R u S' :=
    FreeAlgebra.lift R fun g ↦ match g with
      | .idemp ν => idemp u (emb ν)
      | .genE i => genE u i
      | .genF i => genF u i
  RingQuot.liftAlgHom R ⟨Φ, by
    intro a b hr
    cases hr with
    | idemp_mul ν ν' =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply, idemp_mul]
      have heq : emb ν = emb ν' ↔ ν = ν' := by
        simp only [emb, Subtype.ext_iff, (shiftWeight_injective c).eq_iff]
      rw [ite_congr (propext heq) (fun _ ↦ rfl) (fun _ ↦ rfl)]
      split_ifs <;> simp [FreeAlgebra.lift_ι_apply]
    | sum_idemp =>
      simp only [map_sum, map_one, Φ, FreeAlgebra.lift_ι_apply]
      have hbij : (∑ ν : S, idemp (R := R) u (emb ν)) = ∑ η : S', idemp (R := R) u η := by
        refine Finset.sum_bij (fun ν _ ↦ emb ν) (fun _ _ ↦ Finset.mem_univ _)
          (fun ν₁ _ ν₂ _ h ↦ Subtype.ext (shiftWeight_injective c (congrArg Subtype.val h)))
          (fun η _ ↦ by
            rcases Finset.mem_image.mp η.property with ⟨ν, hν, hEq⟩
            exact ⟨⟨ν, hν⟩, Finset.mem_univ _, Subtype.ext hEq⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, sum_idemp]
    | e_mul_idemp i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply, e_mul_idemp, emb]
      have hiff : ν.val + simpleRoot i ∈ S ↔ shiftWeight c ν.val + simpleRoot i ∈ S' := by
        rw [← shiftWeight_add_simpleRoot]
        exact ⟨Finset.mem_image_of_mem _, fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨η, hη, heq⟩
          exact (shiftWeight_injective c heq) ▸ hη⟩
      by_cases hm : ν.val + simpleRoot i ∈ S
      · have hm' : shiftWeight c ν.val + simpleRoot i ∈ S' := hiff.mp hm
        simp only [hm, hm', ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply]
        congr 2; exact Subtype.ext (shiftWeight_add_simpleRoot c ν.val i).symm
      · have hm' : shiftWeight c ν.val + simpleRoot i ∉ S' := fun h ↦ hm (hiff.mpr h)
        simp only [hm, hm', ↓reduceDIte, map_zero]
    | idemp_mul_e i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply, idemp_mul_e, emb]
      have hiff : ν.val - simpleRoot i ∈ S ↔ shiftWeight c ν.val - simpleRoot i ∈ S' := by
        rw [← shiftWeight_sub_simpleRoot]
        exact ⟨Finset.mem_image_of_mem _, fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨η, hη, heq⟩
          exact (shiftWeight_injective c heq) ▸ hη⟩
      by_cases hm : ν.val - simpleRoot i ∈ S
      · have hm' : shiftWeight c ν.val - simpleRoot i ∈ S' := hiff.mp hm
        simp only [hm, hm', ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply]
        congr 2; exact Subtype.ext (shiftWeight_sub_simpleRoot c ν.val i).symm
      · have hm' : shiftWeight c ν.val - simpleRoot i ∉ S' := fun h ↦ hm (hiff.mpr h)
        simp only [hm, hm', ↓reduceDIte, map_zero]
    | f_mul_idemp i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply, f_mul_idemp, emb]
      have hiff : ν.val - simpleRoot i ∈ S ↔ shiftWeight c ν.val - simpleRoot i ∈ S' := by
        rw [← shiftWeight_sub_simpleRoot]
        exact ⟨Finset.mem_image_of_mem _, fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨η, hη, heq⟩
          exact (shiftWeight_injective c heq) ▸ hη⟩
      by_cases hm : ν.val - simpleRoot i ∈ S
      · have hm' : shiftWeight c ν.val - simpleRoot i ∈ S' := hiff.mp hm
        simp only [hm, hm', ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply]
        congr 2; exact Subtype.ext (shiftWeight_sub_simpleRoot c ν.val i).symm
      · have hm' : shiftWeight c ν.val - simpleRoot i ∉ S' := fun h ↦ hm (hiff.mpr h)
        simp only [hm, hm', ↓reduceDIte, map_zero]
    | idemp_mul_f i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply, idemp_mul_f, emb]
      have hiff : ν.val + simpleRoot i ∈ S ↔ shiftWeight c ν.val + simpleRoot i ∈ S' := by
        rw [← shiftWeight_add_simpleRoot]
        exact ⟨Finset.mem_image_of_mem _, fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨η, hη, heq⟩
          exact (shiftWeight_injective c heq) ▸ hη⟩
      by_cases hm : ν.val + simpleRoot i ∈ S
      · have hm' : shiftWeight c ν.val + simpleRoot i ∈ S' := hiff.mp hm
        simp only [hm, hm', ↓reduceDIte, map_mul, FreeAlgebra.lift_ι_apply]
        congr 2; exact Subtype.ext (shiftWeight_add_simpleRoot c ν.val i).symm
      · have hm' : shiftWeight c ν.val + simpleRoot i ∉ S' := fun h ↦ hm (hiff.mpr h)
        simp only [hm, hm', ↓reduceDIte, map_zero]
    | ef_comm_same i =>
      simp only [map_sub, map_mul, map_sum, map_smul, Φ, FreeAlgebra.lift_ι_apply, ef_comm_same]
      symm
      refine Finset.sum_bij (fun ν _ ↦ emb ν) (fun _ _ ↦ Finset.mem_univ _)
        (fun ν₁ _ ν₂ _ h ↦ Subtype.ext (shiftWeight_injective c (congrArg Subtype.val h)))
        (fun η _ ↦ by
          rcases Finset.mem_image.mp η.property with ⟨ν, hν, hEq⟩
          exact ⟨⟨ν, hν⟩, Finset.mem_univ _, Subtype.ext hEq⟩)
        (fun ν _ ↦ by simp only [emb, weightPairing_shiftWeight])
    | ef_comm_ne hij => simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]; exact ef_comm_ne hij
    | serre_e hadj =>
      simp only [map_add, map_mul, map_smul, Φ, FreeAlgebra.lift_ι_apply]; exact serre_e hadj
    | serre_f hadj =>
      simp only [map_add, map_mul, map_smul, Φ, FreeAlgebra.lift_ι_apply]; exact serre_f hadj
    | ee_comm hfar => simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]; exact ee_comm hfar
    | ff_comm hfar => simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]; exact ff_comm hfar⟩

@[simp] theorem DotAlgRing.shiftHom_idemp {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) (c : ℤ) (ν : S) :
    DotAlgRing.shiftHom (R := R) u S c (idemp u ν) =
      idemp u ⟨shiftWeight c ν.val, Finset.mem_image_of_mem _ ν.property⟩ := by
  simp [DotAlgRing.shiftHom, idemp]

@[simp] theorem DotAlgRing.shiftHom_genE {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) (c : ℤ) (i : Fin (m - 1)) :
    DotAlgRing.shiftHom (R := R) u S c (genE u i) = genE u i := by
  simp [DotAlgRing.shiftHom, genE]

@[simp] theorem DotAlgRing.shiftHom_genF {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) (c : ℤ) (i : Fin (m - 1)) :
    DotAlgRing.shiftHom (R := R) u S c (genF u i) = genF u i := by
  simp [DotAlgRing.shiftHom, genF]

/-- Transport of `DotAlgRing` along an equality of weight finsets. -/
def DotAlgRing.equivOfEq {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    {S₁ S₂ : Finset (GlWeight m)} (h : S₁ = S₂) :
    DotAlgRing R u S₁ ≃ₐ[R] DotAlgRing R u S₂ := by
  subst h; exact AlgEquiv.refl

@[simp] theorem DotAlgRing.equivOfEq_idemp {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    {S₁ S₂ : Finset (GlWeight m)} (h : S₁ = S₂) (ν : S₁) :
    DotAlgRing.equivOfEq (R := R) u h (idemp u ν) = idemp u ⟨ν.val, h ▸ ν.property⟩ := by
  subst h; rfl

@[simp] theorem DotAlgRing.equivOfEq_genE {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    {S₁ S₂ : Finset (GlWeight m)} (h : S₁ = S₂) (i : Fin (m - 1)) :
    DotAlgRing.equivOfEq (R := R) u h (genE u i) = genE u i := by
  subst h; rfl

@[simp] theorem DotAlgRing.equivOfEq_genF {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    {S₁ S₂ : Finset (GlWeight m)} (h : S₁ = S₂) (i : Fin (m - 1)) :
    DotAlgRing.equivOfEq (R := R) u h (genF u i) = genF u i := by
  subst h; rfl

/-- Weight-shift $R$-algebra isomorphism
`DotAlgRing R u S ≃ₐ[R] DotAlgRing R u (S.image (shiftWeight c))`. -/
def DotAlgRing.shiftEquiv {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) (c : ℤ) :
    DotAlgRing R u S ≃ₐ[R] DotAlgRing R u (S.image (shiftWeight c)) := by
  have hinv_set : (S.image (shiftWeight c)).image (shiftWeight (-c)) = S := by
    ext ν; simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨η, hη, rfl⟩, rfl⟩
      have heq : shiftWeight (-c) (shiftWeight c η) = η := by funext j; simp [shiftWeight]
      rwa [heq]
    · intro hν
      exact ⟨shiftWeight c ν, ⟨ν, hν, rfl⟩, by funext j; simp [shiftWeight]⟩
  let fwd := DotAlgRing.shiftHom (R := R) u S c
  let bwd : DotAlgRing R u (S.image (shiftWeight c)) →ₐ[R] DotAlgRing R u S :=
    (DotAlgRing.equivOfEq (R := R) u hinv_set).toAlgHom.comp
      (DotAlgRing.shiftHom (R := R) u (S.image (shiftWeight c)) (-c))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext; funext g
    cases g with
    | idemp η =>
      rcases Finset.mem_image.mp η.property with ⟨ν, hν, hEq⟩
      have hη : η = ⟨shiftWeight c ν, Finset.mem_image_of_mem _ hν⟩ := Subtype.ext hEq.symm
      subst hη
      -- Unfold AlgHom.comp/id and fold RingQuot.mkAlgHom (FreeAlgebra.ι _) to idemp
      change fwd (bwd (idemp u _)) = idemp u _
      have hb :
          bwd (idemp u ⟨shiftWeight c ν, Finset.mem_image_of_mem _ hν⟩) = idemp u ⟨ν, hν⟩ := by
        dsimp only [bwd]
        rw [AlgHom.comp_apply, DotAlgRing.shiftHom_idemp, AlgEquiv.coe_toAlgHom,
          DotAlgRing.equivOfEq_idemp]
        congr 1; exact Subtype.ext (by funext j; simp [shiftWeight])
      rw [hb, DotAlgRing.shiftHom_idemp]
    | genE i =>
      -- Unfold AlgHom.comp/id and fold RingQuot.mkAlgHom (FreeAlgebra.ι _) to genE
      change fwd (bwd (genE u i)) = genE u i
      have hb : bwd (genE u i) = genE u i := by
        dsimp only [bwd]
        rw [AlgHom.comp_apply, DotAlgRing.shiftHom_genE, AlgEquiv.coe_toAlgHom,
          DotAlgRing.equivOfEq_genE]
      rw [hb, DotAlgRing.shiftHom_genE]
    | genF i =>
      -- Unfold AlgHom.comp/id and fold RingQuot.mkAlgHom (FreeAlgebra.ι _) to genF
      change fwd (bwd (genF u i)) = genF u i
      have hb : bwd (genF u i) = genF u i := by
        dsimp only [bwd]
        rw [AlgHom.comp_apply, DotAlgRing.shiftHom_genF, AlgEquiv.coe_toAlgHom,
          DotAlgRing.equivOfEq_genF]
      rw [hb, DotAlgRing.shiftHom_genF]
  · apply RingQuot.ringQuot_ext'
    apply FreeAlgebra.hom_ext; funext g
    cases g with
    | idemp ν =>
      -- Unfold AlgHom.comp/id and fold RingQuot.mkAlgHom (FreeAlgebra.ι _) to idemp
      change bwd (fwd (idemp u ν)) = idemp u ν
      rw [DotAlgRing.shiftHom_idemp]
      dsimp only [bwd]
      rw [AlgHom.comp_apply, DotAlgRing.shiftHom_idemp, AlgEquiv.coe_toAlgHom,
        DotAlgRing.equivOfEq_idemp]
      congr 1; exact Subtype.ext (by funext j; simp [shiftWeight])
    | genE i =>
      -- Unfold AlgHom.comp/id and fold RingQuot.mkAlgHom (FreeAlgebra.ι _) to genE
      change bwd (fwd (genE u i)) = genE u i
      rw [DotAlgRing.shiftHom_genE]
      dsimp only [bwd]
      rw [AlgHom.comp_apply, DotAlgRing.shiftHom_genE, AlgEquiv.coe_toAlgHom,
        DotAlgRing.equivOfEq_genE]
    | genF i =>
      -- Unfold AlgHom.comp/id and fold RingQuot.mkAlgHom (FreeAlgebra.ι _) to genF
      change bwd (fwd (genF u i)) = genF u i
      rw [DotAlgRing.shiftHom_genF]
      dsimp only [bwd]
      rw [AlgHom.comp_apply, DotAlgRing.shiftHom_genF, AlgEquiv.coe_toAlgHom,
        DotAlgRing.equivOfEq_genF]

@[simp] theorem DotAlgRing.shiftEquiv_idemp {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) (c : ℤ) (ν : S) :
    DotAlgRing.shiftEquiv (R := R) u S c (idemp u ν) =
      idemp u ⟨shiftWeight c ν.val, Finset.mem_image_of_mem _ ν.property⟩ :=
  DotAlgRing.shiftHom_idemp u S c ν

@[simp] theorem DotAlgRing.shiftEquiv_genE {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) (c : ℤ) (i : Fin (m - 1)) :
    DotAlgRing.shiftEquiv (R := R) u S c (genE u i) = genE u i :=
  DotAlgRing.shiftHom_genE u S c i

@[simp] theorem DotAlgRing.shiftEquiv_genF {R : Type u} [CommRing R] (u : Rˣ) {m : ℕ}
    (S : Finset (GlWeight m)) (c : ℤ) (i : Fin (m - 1)) :
    DotAlgRing.shiftEquiv (R := R) u S c (genF u i) = genF u i :=
  DotAlgRing.shiftHom_genF u S c i

end Functoriality

end Papers.arxiv_1210_6437

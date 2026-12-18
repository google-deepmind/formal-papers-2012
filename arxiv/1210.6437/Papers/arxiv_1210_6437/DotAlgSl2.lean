/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.DotAlgFunctoriality
public import Mathlib.RingTheory.SimpleModule.Basic

import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# $\mathfrak{sl}_2$-Strings in Modules over `DotAlgRing`

Elementary quantum $\mathfrak{sl}_2$-string theory for modules over the finite-weight idempotented
algebra `DotAlgRing K u S`, for a generic parameter `u : Kˣ`. A vector `v` has weight `ν` when
$\mathbf{1}_\nu v = v$.

* `isDominant_of_max_weightHeight`: the weight of a nonzero vector killed by all $E_i$ is dominant.
* `active_weight_mem_dominatedFinset`: in a simple module with a highest weight vector of weight
  $\mu$, every weight $\nu$ of the module satisfies `Dominates μ ν`.

The proofs use the string identity
$E_i F_i^{k+1} v = [k+1]_u [\langle \nu, \alpha_i^\vee \rangle - k]_u F_i^k v$ for a weight-$\nu$
vector `v` killed by $E_i$, and its mirror image.
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti

namespace Papers.arxiv_1210_6437

universe u

/-! ### Quantum integers -/

section QuantumInteger

variable {K : Type u} [Field K]

/-- For a generic parameter `u : Kˣ`, `ringQInt u a ≠ 0` whenever `a ≠ 0`. -/
private theorem ringQInt_ne_zero {u : Kˣ} (hq : IsGenericQuantumParameter (u : K)) {a : ℤ}
    (ha : a ≠ 0) : ringQInt u a ≠ 0 := by
  rw [ringQInt_eq_quantumInteger u hq.sub_inv_ne_zero]
  exact quantumInteger_ne_zero hq ha

/-- $[-a]_u = -[a]_u$. -/
private theorem ringQInt_neg {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (a : ℤ) :
    ringQInt u (-a) = -ringQInt u a := by
  rw [ringQInt_eq_quantumInteger u hq, ringQInt_eq_quantumInteger u hq, quantumInteger_neg]

/-- Quantum $\mathfrak{sl}_2$ summation identity:
$\sum_{j=0}^{k} [d - 2j]_u = [k+1]_u [d - k]_u$. -/
private theorem sum_ringQInt_sl2 {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (d : ℤ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), ringQInt u (d - 2 * (j : ℤ)) =
      ringQInt u ((k : ℤ) + 1) * ringQInt u (d - (k : ℤ)) := by
  simp only [ringQInt_eq_quantumInteger u hq]
  induction k with
  | zero => simp [quantumInteger_one hq]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h := quantumInteger_mul_add_sub (u : K) ((k : ℤ) + 1 + 1) ((k : ℤ) + 1)
      (d - 2 * ((k + 1 : ℕ) : ℤ))
    have e1 : (k : ℤ) + 1 + (d - 2 * ((k + 1 : ℕ) : ℤ)) = d - ((k + 1 : ℕ) : ℤ) := by
      push_cast; ring
    have e2 : (k : ℤ) + 1 + 1 + (d - 2 * ((k + 1 : ℕ) : ℤ)) = d - (k : ℤ) := by push_cast; ring
    have e3 : (k : ℤ) + 1 + 1 = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [e1, e2, show (k : ℤ) + 1 + 1 - ((k : ℤ) + 1) = 1 by ring, quantumInteger_one hq, e3] at h
    linear_combination -h

end QuantumInteger

/-! ### Weight vectors and $\mathfrak{sl}_2$-strings -/

section Sl2Strings

open DotAlgRing

variable {K : Type u} [Field K] {u : Kˣ} {m : ℕ} {S : Finset (GlWeight m)}

private theorem weightPairing_sub_smul_simpleRoot (ν : GlWeight m) (i : Fin (m - 1)) (k : ℤ) :
    weightPairing (ν - k • simpleRoot i) i = weightPairing ν i - 2 * k := by
  simp only [weightPairing, Pi.sub_apply, Pi.smul_apply, simpleRoot, smul_eq_mul]
  have hne : i.val + 1 ≠ i.val := by omega
  simp only [hne, ↓reduceIte]; ring

private theorem weightPairing_add_smul_simpleRoot (ν : GlWeight m) (i : Fin (m - 1)) (k : ℤ) :
    weightPairing (ν + k • simpleRoot i) i = weightPairing ν i + 2 * k := by
  rw [← sub_neg_eq_add, ← neg_smul, weightPairing_sub_smul_simpleRoot]; ring

/-- $F_i^k \mathbf{1}_\nu = \mathbf{1}_{\nu - k \alpha_i} F_i^k$. -/
private theorem genF_pow_mul_weightIdemp (i : Fin (m - 1)) (ν : GlWeight m) (k : ℕ) :
    genF (R := K) (S := S) u i ^ k * weightIdemp u ν =
      weightIdemp u (ν - (k : ℤ) • simpleRoot i) * genF u i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ν - (k : ℤ) • simpleRoot i - simpleRoot i = ν - ((k + 1 : ℕ) : ℤ) • simpleRoot i := by
      push_cast; rw [add_smul, one_smul, sub_sub]
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, genF_mul_weightIdemp, mul_assoc, e]

/-- $E_i^k \mathbf{1}_\nu = \mathbf{1}_{\nu + k \alpha_i} E_i^k$. -/
private theorem genE_pow_mul_weightIdemp (i : Fin (m - 1)) (ν : GlWeight m) (k : ℕ) :
    genE (R := K) (S := S) u i ^ k * weightIdemp u ν =
      weightIdemp u (ν + (k : ℤ) • simpleRoot i) * genE u i ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : ν + (k : ℤ) • simpleRoot i + simpleRoot i = ν + ((k + 1 : ℕ) : ℤ) • simpleRoot i := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [pow_succ', mul_assoc, ih, ← mul_assoc, genE_mul_weightIdemp, mul_assoc, e]

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (DotAlgRing K u S) M]
  [IsScalarTower K (DotAlgRing K u S) M]

omit [Module K M] [IsScalarTower K (DotAlgRing K u S) M] in
/-- If `v` has weight $\nu$ then $F_i^k v$ has weight $\nu - k \alpha_i$. -/
private theorem weightIdemp_smul_genF_pow_smul {ν : GlWeight m} {v : M}
    (hv : (weightIdemp u ν : DotAlgRing K u S) • v = v) (i : Fin (m - 1)) (k : ℕ) :
    (weightIdemp u (ν - (k : ℤ) • simpleRoot i) : DotAlgRing K u S) •
      ((genF u i : DotAlgRing K u S) ^ k • v) = (genF u i : DotAlgRing K u S) ^ k • v := by
  rw [← mul_smul, ← genF_pow_mul_weightIdemp, mul_smul, hv]

omit [Module K M] [IsScalarTower K (DotAlgRing K u S) M] in
/-- If `v` has weight $\nu$ then $E_i^k v$ has weight $\nu + k \alpha_i$. -/
private theorem weightIdemp_smul_genE_pow_smul {ν : GlWeight m} {v : M}
    (hv : (weightIdemp u ν : DotAlgRing K u S) • v = v) (i : Fin (m - 1)) (k : ℕ) :
    (weightIdemp u (ν + (k : ℤ) • simpleRoot i) : DotAlgRing K u S) •
      ((genE u i : DotAlgRing K u S) ^ k • v) = (genE u i : DotAlgRing K u S) ^ k • v := by
  rw [← mul_smul, ← genE_pow_mul_weightIdemp, mul_smul, hv]

omit [Module K M] [IsScalarTower K (DotAlgRing K u S) M] in
/-- A vector of weight $\nu$ is killed by $\mathbf{1}_\eta$ for $\eta \ne \nu$. -/
private theorem weightIdemp_smul_eq_zero_of_ne {ν η : GlWeight m} {v : M}
    (hv : (weightIdemp u ν : DotAlgRing K u S) • v = v) (h : η ≠ ν) :
    (weightIdemp u η : DotAlgRing K u S) • v = 0 := by
  rw [← hv, ← mul_smul, weightIdemp_mul_weightIdemp]
  simp [h]

/-- On a vector of weight $\nu$, the commutator $E_i F_i - F_i E_i$ acts as
$[\langle \nu, \alpha_i^\vee \rangle]_u$. -/
private theorem genE_mul_genF_sub_smul {ν : GlWeight m} {v : M}
    (hv : (weightIdemp u ν : DotAlgRing K u S) • v = v) (i : Fin (m - 1)) :
    (genE u i * genF u i - genF u i * genE u i : DotAlgRing K u S) • v =
      ringQInt u (weightPairing ν i) • v := by
  by_cases hν : ν ∈ S
  · rw [genE_mul_genF_sub, Finset.sum_smul, Finset.sum_eq_single_of_mem ν hν fun η _ hη ↦ by
      rw [smul_assoc, weightIdemp_smul_eq_zero_of_ne hv hη, smul_zero], smul_assoc, hv]
  · have hv0 : v = 0 := by rw [← hv, weightIdemp_of_notMem hν, zero_smul]
    rw [hv0, smul_zero, smul_zero]

/-- The $\mathfrak{sl}_2$-string identity
$E_i F_i^{k+1} v = [k+1]_u [\langle \nu, \alpha_i^\vee \rangle - k]_u F_i^k v$ for a vector `v` of
weight $\nu$ with $E_i v = 0$. -/
private theorem genE_smul_genF_pow_succ_smul (hq : (u : K) - (u : K)⁻¹ ≠ 0) (i : Fin (m - 1))
    {ν : GlWeight m} {v : M} (hv : (weightIdemp u ν : DotAlgRing K u S) • v = v)
    (hE : (genE u i : DotAlgRing K u S) • v = 0) (k : ℕ) :
    (genE u i : DotAlgRing K u S) • ((genF u i : DotAlgRing K u S) ^ (k + 1) • v) =
      (ringQInt u ((k : ℤ) + 1) * ringQInt u (weightPairing ν i - (k : ℤ))) •
        ((genF u i : DotAlgRing K u S) ^ k • v) := by
  rw [← sum_ringQInt_sl2 hq]
  induction k with
  | zero =>
    have h := genE_mul_genF_sub_smul hv i
    rw [sub_smul, mul_smul, mul_smul, hE, smul_zero, sub_zero] at h
    simpa using h
  | succ k ih =>
    have h := genE_mul_genF_sub_smul (weightIdemp_smul_genF_pow_smul hv i (k + 1)) i
    rw [sub_smul, mul_smul, mul_smul, ih, sub_eq_iff_eq_add,
      weightPairing_sub_smul_simpleRoot] at h
    rw [pow_succ', mul_smul, h, smul_comm (genF u i : DotAlgRing K u S) (Finset.sum _ _),
      ← mul_smul, ← pow_succ', ← add_smul, Finset.sum_range_succ _ (k + 1), add_comm]

/-- The mirror $\mathfrak{sl}_2$-string identity
$F_i E_i^{k+1} z = [k+1]_u [-\langle \xi, \alpha_i^\vee \rangle - k]_u E_i^k z$ for a vector `z` of
weight $\xi$ with $F_i z = 0$. -/
private theorem genF_smul_genE_pow_succ_smul (hq : (u : K) - (u : K)⁻¹ ≠ 0) (i : Fin (m - 1))
    {ξ : GlWeight m} {z : M} (hz : (weightIdemp u ξ : DotAlgRing K u S) • z = z)
    (hF : (genF u i : DotAlgRing K u S) • z = 0) (k : ℕ) :
    (genF u i : DotAlgRing K u S) • ((genE u i : DotAlgRing K u S) ^ (k + 1) • z) =
      (ringQInt u ((k : ℤ) + 1) * ringQInt u (-weightPairing ξ i - (k : ℤ))) •
        ((genE u i : DotAlgRing K u S) ^ k • z) := by
  rw [← sum_ringQInt_sl2 hq]
  induction k with
  | zero =>
    have h := genE_mul_genF_sub_smul hz i
    rw [sub_smul, mul_smul, mul_smul, hF, smul_zero, zero_sub, neg_eq_iff_eq_neg, ← neg_smul,
      ← ringQInt_neg hq] at h
    simpa using h
  | succ k ih =>
    have h := genE_mul_genF_sub_smul (weightIdemp_smul_genE_pow_smul hz i (k + 1)) i
    rw [sub_smul, mul_smul, mul_smul, ih, sub_eq_iff_eq_add, ← sub_eq_iff_eq_add',
      weightPairing_add_smul_simpleRoot] at h
    rw [pow_succ', mul_smul, ← h, smul_comm (genE u i : DotAlgRing K u S) (Finset.sum _ _),
      ← mul_smul, ← pow_succ', ← sub_smul, Finset.sum_range_succ _ (k + 1), sub_eq_add_neg,
      ← ringQInt_neg hq]
    congr 3
    push_cast; ring

omit [Module K M] [IsScalarTower K (DotAlgRing K u S) M] in
/-- Some power of $F_i$ kills any weight vector, because `S` is finite. -/
private theorem exists_genF_pow_smul_eq_zero (i : Fin (m - 1)) {ν : GlWeight m} {v : M}
    (hv : (weightIdemp u ν : DotAlgRing K u S) • v = v) :
    ∃ k : ℕ, (genF u i : DotAlgRing K u S) ^ k • v = 0 := by
  have hinj : Function.Injective fun k : ℕ ↦ ν - (k : ℤ) • simpleRoot i := fun a b h ↦ by
    have h' := congrFun h ⟨i.val, by omega⟩
    simp only [Pi.sub_apply, Pi.smul_apply, simpleRoot, ↓reduceIte, smul_eq_mul, mul_one] at h'
    omega
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (S.preimage _ hinj.injOn)
  refine ⟨k, ?_⟩
  rw [← weightIdemp_smul_genF_pow_smul hv i k,
    weightIdemp_of_notMem (by simpa using hk), zero_smul]

omit [Module K M] [IsScalarTower K (DotAlgRing K u S) M] in
/-- The bottom of the $F_i$-string through a nonzero weight vector. -/
private theorem exists_genF_pow_smul_ne_zero (i : Fin (m - 1)) {ν : GlWeight m} {v : M}
    (hv_ne : v ≠ 0) (hv : (weightIdemp u ν : DotAlgRing K u S) • v = v) :
    ∃ k : ℕ, (genF u i : DotAlgRing K u S) ^ k • v ≠ 0 ∧
      (genF u i : DotAlgRing K u S) ^ (k + 1) • v = 0 := by
  classical
  have hex := exists_genF_pow_smul_eq_zero i hv
  have hpos : Nat.find hex ≠ 0 := fun h0 ↦ hv_ne (by simpa [h0] using Nat.find_spec hex)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  exact ⟨k, Nat.find_min hex (by omega), by
    rw [← Nat.succ_eq_add_one, ← hk]; exact Nat.find_spec hex⟩

/-- In any `DotAlgRing K u S`-module, for generic `u`, the weight of a nonzero vector killed by
every $E_i$ is dominant. -/
theorem isDominant_of_max_weightHeight (hq : IsGenericQuantumParameter (u : K))
    {μ : S} {v : M} (hv_ne : v ≠ 0) (hv_wt : idemp u μ • v = v)
    (hv_E : ∀ i : Fin (m - 1), (genE u i : DotAlgRing K u S) • v = 0) :
    IsDominant μ.val := by
  intro i
  rw [← weightIdemp_coe] at hv_wt
  obtain ⟨k, hk_ne, hk_zero⟩ := exists_genF_pow_smul_ne_zero i hv_ne hv_wt
  have h := genE_smul_genF_pow_succ_smul hq.sub_inv_ne_zero i hv_wt (hv_E i) k
  rw [hk_zero, smul_zero] at h
  have hcoeff := (smul_eq_zero.mp h.symm).resolve_right hk_ne
  have hdiff : weightPairing μ.val i - (k : ℤ) = 0 := by
    by_contra hne
    exact mul_ne_zero (ringQInt_ne_zero hq (by omega)) (ringQInt_ne_zero hq hne) hcoeff
  simp only [weightPairing] at hdiff
  omega

/-- Precomposing a weight with the adjacent transposition $(i\ i{+}1)$ adds
$(\nu_{i+1} - \nu_i) \alpha_i$. -/
private theorem comp_swap_eq_add_smul_simpleRoot (ν : GlWeight m) (i : Fin (m - 1)) :
    ν ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin m) ⟨i.val + 1, by omega⟩ =
      ν + (ν ⟨i.val + 1, by omega⟩ - ν ⟨i.val, by omega⟩) • simpleRoot i := by
  funext j
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, simpleRoot, smul_eq_mul,
    Equiv.swap_apply_def]
  by_cases h1 : j = ⟨i.val, by omega⟩
  · subst h1
    simp only [↓reduceIte]; omega
  · by_cases h2 : j = ⟨i.val + 1, by omega⟩
    · subst h2
      have hne : i.val + 1 ≠ i.val := by omega
      simp only [h1, ↓reduceIte, hne]; omega
    · have h1' : j.val ≠ i.val := fun h ↦ h1 (Fin.ext h)
      have h2' : j.val ≠ i.val + 1 := fun h ↦ h2 (Fin.ext h)
      simp [h1, h2, h1', h2']

/-- Swapping two adjacent entries that are in increasing order raises the height. -/
private theorem weightHeight_lt_weightHeight_comp_swap (ν : GlWeight m) (i : Fin (m - 1))
    (hlt : ν ⟨i.val, by omega⟩ < ν ⟨i.val + 1, by omega⟩) :
    weightHeight ν <
      weightHeight (ν ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin m) ⟨i.val + 1, by omega⟩) := by
  have h := map_zsmul (AddMonoidHom.mk' weightHeight (weightHeight_add (m := m)))
    (ν ⟨i.val + 1, by omega⟩ - ν ⟨i.val, by omega⟩) (simpleRoot i)
  simp only [AddMonoidHom.mk'_apply, weightHeight_simpleRoot, smul_eq_mul, mul_one] at h
  rw [comp_swap_eq_add_smul_simpleRoot, weightHeight_add, h]
  omega

/-- Weights of a module are closed under adjacent transpositions: if a nonzero vector has weight
$\nu$ with $\nu_i < \nu_{i+1}$, then some nonzero vector has weight $\nu \circ (i\ i{+}1)$, namely
$E_i^{k + \delta} F_i^k v$ where $F_i^k v$ is the bottom of the $F_i$-string through `v` and
$\delta = \nu_{i+1} - \nu_i$. -/
private theorem exists_weightIdemp_smul_swap (hq : IsGenericQuantumParameter (u : K))
    {ν : GlWeight m} {v : M} (hv_ne : v ≠ 0)
    (hv_wt : (weightIdemp u ν : DotAlgRing K u S) • v = v)
    (i : Fin (m - 1)) (hlt : ν ⟨i.val, by omega⟩ < ν ⟨i.val + 1, by omega⟩) :
    ∃ w : M, w ≠ 0 ∧
      (weightIdemp u (ν ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin m) ⟨i.val + 1, by omega⟩) :
        DotAlgRing K u S) • w = w := by
  obtain ⟨k, hk_ne, hk_zero⟩ := exists_genF_pow_smul_ne_zero i hv_ne hv_wt
  have hz_wt := weightIdemp_smul_genF_pow_smul hv_wt i k
  have hz_F : (genF u i : DotAlgRing K u S) • ((genF u i : DotAlgRing K u S) ^ k • v) = 0 := by
    rw [← mul_smul, ← pow_succ']; exact hk_zero
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, (δ : ℤ) = ν ⟨i.val + 1, by omega⟩ - ν ⟨i.val, by omega⟩ :=
    ⟨(ν ⟨i.val + 1, by omega⟩ - ν ⟨i.val, by omega⟩).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hwp : -weightPairing (ν - (k : ℤ) • simpleRoot i) i = (δ : ℤ) + 2 * (k : ℤ) := by
    rw [weightPairing_sub_smul_simpleRoot]; simp only [weightPairing]; omega
  have hE_ne : ∀ j : ℕ, (j : ℤ) ≤ (δ : ℤ) + 2 * (k : ℤ) →
      (genE u i : DotAlgRing K u S) ^ j • ((genF u i : DotAlgRing K u S) ^ k • v) ≠ 0 := by
    intro j hj
    induction j with
    | zero => simpa using hk_ne
    | succ j ih =>
      intro h0
      have h := genF_smul_genE_pow_succ_smul hq.sub_inv_ne_zero i hz_wt hz_F j
      rw [h0, smul_zero, hwp] at h
      exact ih (by omega) ((smul_eq_zero.mp h.symm).resolve_left
        (mul_ne_zero (ringQInt_ne_zero hq (by omega)) (ringQInt_ne_zero hq (by omega))))
  refine ⟨_, hE_ne (k + δ) (by push_cast; omega), ?_⟩
  have hwt := weightIdemp_smul_genE_pow_smul hz_wt i (k + δ)
  rwa [Nat.cast_add, add_smul, ← add_assoc, sub_add_cancel, hδ,
    ← comp_swap_eq_add_smul_simpleRoot] at hwt

/-- Every weight of a module has a dominant rearrangement that is again a weight: among the
rearrangements that are weights, one of maximal height is dominant, since otherwise
`exists_weightIdemp_smul_swap` produces a higher one. -/
private theorem exists_weightIdemp_smul_dominant_perm (hq : IsGenericQuantumParameter (u : K))
    {ν : GlWeight m} {v : M} (hv_ne : v ≠ 0)
    (hv_wt : (weightIdemp u ν : DotAlgRing K u S) • v = v) :
    ∃ (σ : Equiv.Perm (Fin m)) (w : M),
      IsDominant (ν ∘ σ) ∧ w ≠ 0 ∧ (weightIdemp u (ν ∘ σ) : DotAlgRing K u S) • w = w := by
  classical
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun σ : Equiv.Perm (Fin m) ↦
      ∃ w : M, w ≠ 0 ∧ (weightIdemp u (ν ∘ σ) : DotAlgRing K u S) • w = w)
    (fun σ ↦ weightHeight (ν ∘ σ))
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv_ne, hv_wt⟩⟩
  obtain ⟨w, hw_ne, hw_wt⟩ := (Finset.mem_filter.mp hσ).right
  refine ⟨σ, w, fun i ↦ ?_, hw_ne, hw_wt⟩
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨w', hw'_ne, hw'_wt⟩ := exists_weightIdemp_smul_swap hq hw_ne hw_wt i hlt
  have hcomp : ν ∘ ⇑(σ * Equiv.swap (⟨i.val, by omega⟩ : Fin m) ⟨i.val + 1, by omega⟩) =
      (ν ∘ σ) ∘ Equiv.swap (⟨i.val, by omega⟩ : Fin m) ⟨i.val + 1, by omega⟩ := by
    rw [Equiv.Perm.coe_mul, Function.comp_assoc]
  have hle : weightHeight (ν ∘ ⇑(σ * Equiv.swap (⟨i.val, by omega⟩ : Fin m) ⟨i.val + 1, by omega⟩))
      ≤ weightHeight (ν ∘ σ) :=
    hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w', hw'_ne, by rwa [hcomp]⟩)
  rw [hcomp] at hle
  exact (weightHeight_lt_weightHeight_comp_swap (ν ∘ σ) i hlt).not_ge hle

/-! ### Weights of a simple highest weight module -/

omit [Module K M] [IsScalarTower K (DotAlgRing K u S) M] in
/-- A nonempty word in the $E_i$ kills a vector killed by every $E_i$. -/
private theorem wordE_smul_eq_zero {v : M}
    (hv_E : ∀ i : Fin (m - 1), (genE u i : DotAlgRing K u S) • v = 0)
    {l : List (Fin (m - 1))} (hl : l ≠ []) : (wordE u l : DotAlgRing K u S) • v = 0 := by
  induction l with
  | nil => exact absurd rfl hl
  | cons j t ih =>
    rw [wordE_cons, mul_smul]
    cases t with
    | nil => rw [wordE_nil, one_smul, hv_E j]
    | cons j' t' => rw [ih (List.cons_ne_nil _ _), smul_zero]

/-- The sum of the simple roots of a word, collected by letter. -/
private theorem sum_map_simpleRoot (l : List (Fin (m - 1))) :
    (l.map simpleRoot).sum = ∑ i : Fin (m - 1), ((l.count i : ℕ) : ℤ) • simpleRoot i := by
  rw [Finset.sum_list_map_count]
  simp only [natCast_zsmul]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
    rw [List.count_eq_zero_of_not_mem (by simpa using hi), zero_smul]

/-- In the module generated by a highest weight vector `v` of weight $\mu$, a weight $\eta$ that
is not below $\mu$ in the dominance order does not occur: by triangular straightening every vector
is a combination of $F_{w} v$, of weight $\mu$ minus the simple roots of the word `w`. -/
private theorem weightIdemp_smul_smul_eq_zero {μ η : GlWeight m} {v : M}
    (hv_wt : (weightIdemp u μ : DotAlgRing K u S) • v = v)
    (hv_E : ∀ i : Fin (m - 1), (genE u i : DotAlgRing K u S) • v = 0)
    (hη : ¬ DominanceLe η μ) (a : DotAlgRing K u S) :
    (weightIdemp u η : DotAlgRing K u S) • a • v = 0 := by
  have ha : a ∈ Submodule.span K {b : DotAlgRing K u S |
      ∃ (wf we : List (Fin (m - 1))) (ξ : S), b = wordF u wf * wordE u we * idemp u ξ} := by
    rw [span_wordF_wordE_idemp_eq_top]; trivial
  induction ha using Submodule.span_induction with
  | zero => rw [zero_smul, smul_zero]
  | add b c _ _ hb hc => rw [add_smul, smul_add, hb, hc, add_zero]
  | smul c b _ hb => rw [smul_assoc, smul_comm, hb, smul_zero]
  | mem b hb =>
    obtain ⟨wf, we, ξ, rfl⟩ := hb
    rw [mul_smul, mul_smul, ← weightIdemp_coe]
    by_cases hξ : ξ.val = μ
    · rw [hξ, hv_wt]
      by_cases hwe : we = []
      · have hne : η + (wf.map simpleRoot).sum ≠ μ := fun h ↦
          hη ⟨fun i ↦ wf.count i, by rw [← sum_map_simpleRoot, h]⟩
        have hF := wordF_mul_weightIdemp (R := K) (S := S) (u := u) wf
          (η + (wf.map simpleRoot).sum)
        rw [add_sub_cancel_right] at hF
        rw [hwe, wordE_nil, one_smul, ← mul_smul, ← hF, mul_smul,
          weightIdemp_smul_eq_zero_of_ne hv_wt hne, smul_zero]
      · rw [wordE_smul_eq_zero hv_E hwe, smul_zero, smul_zero]
    · rw [weightIdemp_smul_eq_zero_of_ne hv_wt hξ, smul_zero, smul_zero, smul_zero]

/-- In a simple `DotAlgRing K u S`-module, for generic `u`, every weight $\nu$ is dominated by
the weight $\mu$ of a highest weight vector: $\nu \in$ `dominatedFinset μ`. -/
theorem active_weight_mem_dominatedFinset (hq : IsGenericQuantumParameter (u : K))
    [IsSimpleModule (DotAlgRing K u S) M]
    {μ : S} {v : M} (hv_ne : v ≠ 0) (hv_wt : idemp u μ • v = v)
    (hv_E : ∀ i : Fin (m - 1), (genE u i : DotAlgRing K u S) • v = 0)
    {ν : S} {w : M} (hw_ne : w ≠ 0) (hw_wt : idemp u ν • w = w) :
    ν.val ∈ dominatedFinset μ.val := by
  rw [← weightIdemp_coe] at hv_wt hw_wt
  obtain ⟨σ, x, hdom, hx_ne, hx_wt⟩ := exists_weightIdemp_smul_dominant_perm hq hw_ne hw_wt
  obtain ⟨a, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective (DotAlgRing K u S) hv_ne x
  refine (mem_dominatedFinset _).mpr ⟨σ, hdom, ?_⟩
  by_contra hη
  rw [LinearMap.toSpanSingleton_apply] at hx_ne hx_wt
  exact hx_ne (hx_wt.symm.trans (weightIdemp_smul_smul_eq_zero hv_wt hv_E hη a))

end Sl2Strings

end Papers.arxiv_1210_6437

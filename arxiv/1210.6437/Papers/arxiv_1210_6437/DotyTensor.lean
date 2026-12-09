/-
Copyright (c) 2026 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_1210_6437.ClassicalDotAlg
public import PaperLib.Algebra.QuantumGroup.UqGl.LeviSubalgebra
public import PaperLib.RepresentationTheory.HeckeAlgebra.GenericSemisimplicity

import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Tensor-Space Realization and Squeeze 1 for `DotAlgRing`

Builds the tensor-space realization and first dimension squeeze for Doty's theorem (Lemma 4.4 of
Cautis–Kamnitzer–Morrison, `arXiv:1210.6437v4`):

1. `uqGlToDotAlgRing`: algebra homomorphism `UqGl K u m →ₐ[K] DotAlgRing K u S` (swapping `e`/`f`
   to match `QuantumGroup.UqGl`'s positive-root convention).
2. `dotAlgTensorRep`: representation `DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] End_K(V^{⊗r})`
   factoring `QuantumGroup.UqGl.stdRepTensor` and commuting with `jimbo (Fin m) u`.
3. **Squeeze 1** (`dotAlgTensorRepToCentEquiv`, `finrank_dotAlgRing_nonnegSumFinset`): over any
   characteristic-zero field `K` with `u : Kˣ` transcendental over `ℚ`,
   `DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K] centralizer K (range (jimbo (Fin m) u))`.
-/

public noncomputable section

open scoped BigOperators
open Finset TauCeti QuantumGroup.UqGl HeckeAlgebra

namespace Papers.arxiv_1210_6437

universe u

section TensorRealization

open DotAlgRing

/-- Helper: `ringQInt u a` expressed via `(u - u⁻¹)⁻¹ * (u^a - u^(-a))`. -/
theorem ringQInt_eq_inv_mul_zpow_sub {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) (a : ℤ) :
    ringQInt u a = ((u : K) - (u : K)⁻¹)⁻¹ * (((u ^ a : Kˣ) : K) - ((u ^ (-a) : Kˣ) : K)) := by
  rw [ringQInt_eq_quantumInteger u hq a, TauCeti.quantumInteger_def, div_eq_inv_mul]
  simp only [Units.val_zpow_eq_zpow_val]

/-- The algebra homomorphism `UqGl K (u : K) m →ₐ[K] DotAlgRing K u S` sending
`d j ↦ ∑ ν, u^(ν j) • 1_ν`, `dInv j ↦ ∑ ν, u^(-ν j) • 1_ν`, `e i ↦ genF u i`, `f i ↦ genE u i`. -/
def uqGlToDotAlgRing {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} (S : Finset (GlWeight m)) :
    QuantumGroup.UqGl K (u : K) m →ₐ[K] DotAlgRing K u S :=
  let D : Fin m → DotAlgRing K u S := fun j ↦ ∑ ν : S, ((u ^ (ν.1 j) : Kˣ) : K) • idemp u ν
  let DI : Fin m → DotAlgRing K u S := fun j ↦ ∑ ν : S, ((u ^ (-ν.1 j) : Kˣ) : K) • idemp u ν
  have hmul : ∀ (c₁ c₂ : S → K),
      (∑ ν : S, c₁ ν • idemp (R := K) u ν) * (∑ ν : S, c₂ ν • idemp u ν) =
        ∑ ν : S, (c₁ ν * c₂ ν) • idemp u ν := fun c₁ c₂ ↦ by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single ν]
    · rw [smul_mul_assoc, mul_smul_comm, idemp_mul]; simp [smul_smul]
    · intro η _ hη; rw [smul_mul_assoc, mul_smul_comm, idemp_mul]; simp [Ne.symm hη]
    · intro h; exact absurd (Finset.mem_univ ν) h
  have hd1 : ∀ j : Fin m, D j * DI j = 1 := fun j ↦ by
    dsimp only [D, DI]; rw [hmul]
    have h1 : ∀ ν : S, (((u ^ (ν.1 j) : Kˣ) : K) * ((u ^ (-ν.1 j) : Kˣ) : K)) = 1 := fun ν ↦ by
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    simp_rw [h1, one_smul]; exact sum_idemp
  have hd2 : ∀ j : Fin m, DI j * D j = 1 := fun j ↦ by
    dsimp only [D, DI]; rw [hmul]
    have h1 : ∀ ν : S, (((u ^ (-ν.1 j) : Kˣ) : K) * ((u ^ (ν.1 j) : Kˣ) : K)) = 1 := fun ν ↦ by
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
    simp_rw [h1, one_smul]; exact sum_idemp
  have hdComm : ∀ j j' : Fin m, D j * D j' = D j' * D j := fun j j' ↦ by
    dsimp only [D]; rw [hmul, hmul]
    refine Finset.sum_congr rfl fun ν _ ↦ by rw [mul_comm]
  have hde : ∀ (j : Fin m) (i : Fin (m - 1)),
      D j * genF u i = cartanScale (u : K) j i • (genF u i * D j) := fun j i ↦ by
    dsimp only [D]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    have h1 : (∑ ν : S, ((u ^ (ν.1 j) : Kˣ) : K) • idemp u ν * genF u i) =
        ∑ ν : S, if h : ν.1 + simpleRoot i ∈ S then
          ((u ^ (ν.1 j) : Kˣ) : K) • (genF u i * idemp u ⟨ν.1 + simpleRoot i, h⟩)
        else 0 := by
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [smul_mul_assoc, idemp_mul_f]; split_ifs <;> simp
    have h2 :
        (∑ ν : S, cartanScale (u : K) j i • (genF u i * ((u ^ (ν.1 j) : Kˣ) : K) • idemp u ν)) =
        ∑ ν : S, if h : ν.1 - simpleRoot i ∈ S then
          (cartanScale (u : K) j i * ((u ^ (ν.1 j) : Kˣ) : K)) • (genF u i * idemp u ν)
        else 0 := by
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [mul_smul_comm, smul_smul]
      by_cases h : ν.1 - simpleRoot i ∈ S
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        have hz : genF (R := K) u i * idemp u ν = 0 := by
          rw [f_mul_idemp]; simp [h]
        rw [hz, smul_zero]
    rw [h1, h2]
    refine Finset.sum_bij_ne_zero (fun ν _ hne ↦
      ⟨ν.1 + simpleRoot i, by by_contra hm; exact hne (by simp [hm])⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun ν₁ _ _ ν₂ _ _ heq ↦ Subtype.ext (by
        have h' : ν₁.1 + simpleRoot i = ν₂.1 + simpleRoot i := congrArg Subtype.val heq
        exact add_right_cancel h'))
      (fun η _ hne ↦ by
        have hmem : η.1 - simpleRoot i ∈ S := by by_contra hm; exact hne (by simp [hm])
        refine ⟨⟨η.1 - simpleRoot i, hmem⟩, Finset.mem_univ _, ?_, ?_⟩
        · intro h0; apply hne
          have hadd : η.1 - simpleRoot i + simpleRoot i = η.1 := sub_add_cancel _ _
          have hmem' : η.1 - simpleRoot i + simpleRoot i ∈ S := by rw [hadd]; exact η.2
          simp only [hmem', ↓reduceDIte] at h0
          have hsub : (⟨η.1 - simpleRoot i + simpleRoot i, hmem'⟩ : S) = η := Subtype.ext hadd
          rw [hsub] at h0
          have hmul0 := congrArg (fun x ↦ ((u ^ (-(η.1 - simpleRoot i) j) : Kˣ) : K) • x) h0
          rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
            one_smul, smul_zero] at hmul0
          simp [hmem, hmul0]
        · exact Subtype.ext (sub_add_cancel _ _))
      (fun ν _ hne ↦ by
        have hmem : ν.1 + simpleRoot i ∈ S := by by_contra hm; exact hne (by simp [hm])
        have hsub : ν.1 + simpleRoot i - simpleRoot i = ν.1 := add_sub_cancel_right _ _
        have hmem' : ν.1 + simpleRoot i - simpleRoot i ∈ S := by rw [hsub]; exact ν.2
        simp only [hmem, hmem', ↓reduceDIte]
        congr 1
        rw [cartanScale_def]
        have hval : (ν.1 + simpleRoot i) j =
            ν.1 j + if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0 := rfl
        rw [hval]
        by_cases hj1 : j.1 = i.1 + 1
        · have hne' : i.1 + 1 ≠ i.1 := by omega
          simp only [hj1, hne', ↓reduceIte]
          rw [zpow_add, Units.val_mul, zpow_neg_one, Units.val_inv_eq_inv_val]
          field_simp [u.ne_zero]
        · by_cases hj0 : j.1 = i.1
          · have hne' : i.1 ≠ i.1 + 1 := by omega
            simp only [hj0, hne', ↓reduceIte]
            rw [zpow_add, Units.val_mul, zpow_one]
            field_simp [u.ne_zero]
          · simp [hj1, hj0])
  have hdf : ∀ (j : Fin m) (i : Fin (m - 1)),
      D j * genE u i = cartanScaleInv (u : K) j i • (genE u i * D j) := fun j i ↦ by
    dsimp only [D]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    have h1 : (∑ ν : S, ((u ^ (ν.1 j) : Kˣ) : K) • idemp u ν * genE u i) =
        ∑ ν : S, if h : ν.1 - simpleRoot i ∈ S then
          ((u ^ (ν.1 j) : Kˣ) : K) • (genE u i * idemp u ⟨ν.1 - simpleRoot i, h⟩)
        else 0 := by
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [smul_mul_assoc, idemp_mul_e]; split_ifs <;> simp
    have h2 : (∑ ν : S, cartanScaleInv (u : K) j i •
          (genE u i * ((u ^ (ν.1 j) : Kˣ) : K) • idemp u ν)) =
        ∑ ν : S, if h : ν.1 + simpleRoot i ∈ S then
          (cartanScaleInv (u : K) j i * ((u ^ (ν.1 j) : Kˣ) : K)) • (genE u i * idemp u ν)
        else 0 := by
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [mul_smul_comm, smul_smul]
      by_cases h : ν.1 + simpleRoot i ∈ S
      · simp only [h, ↓reduceDIte]
      · simp only [h, ↓reduceDIte]
        have hz : genE (R := K) u i * idemp u ν = 0 := by
          rw [e_mul_idemp]; simp [h]
        rw [hz, smul_zero]
    rw [h1, h2]
    refine Finset.sum_bij_ne_zero (fun ν _ hne ↦
      ⟨ν.1 - simpleRoot i, by by_contra hm; exact hne (by simp [hm])⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun ν₁ _ _ ν₂ _ _ heq ↦ Subtype.ext (by
        have h' : ν₁.1 - simpleRoot i = ν₂.1 - simpleRoot i := congrArg Subtype.val heq
        exact sub_left_inj.mp h'))
      (fun η _ hne ↦ by
        have hmem : η.1 + simpleRoot i ∈ S := by by_contra hm; exact hne (by simp [hm])
        refine ⟨⟨η.1 + simpleRoot i, hmem⟩, Finset.mem_univ _, ?_, ?_⟩
        · intro h0; apply hne
          have hsub : η.1 + simpleRoot i - simpleRoot i = η.1 := add_sub_cancel_right _ _
          have hmem' : η.1 + simpleRoot i - simpleRoot i ∈ S := by rw [hsub]; exact η.2
          simp only [hmem', ↓reduceDIte] at h0
          have hsub' : (⟨η.1 + simpleRoot i - simpleRoot i, hmem'⟩ : S) = η := Subtype.ext hsub
          rw [hsub'] at h0
          have hmul0 := congrArg (fun x ↦ ((u ^ (-(η.1 + simpleRoot i) j) : Kˣ) : K) • x) h0
          rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
            one_smul, smul_zero] at hmul0
          simp [hmem, hmul0]
        · exact Subtype.ext (add_sub_cancel_right _ _))
      (fun ν _ hne ↦ by
        have hmem : ν.1 - simpleRoot i ∈ S := by by_contra hm; exact hne (by simp [hm])
        have hadd : ν.1 - simpleRoot i + simpleRoot i = ν.1 := sub_add_cancel _ _
        have hmem' : ν.1 - simpleRoot i + simpleRoot i ∈ S := by rw [hadd]; exact ν.2
        simp only [hmem, hmem', ↓reduceDIte]
        congr 1
        rw [cartanScaleInv_def]
        have hval : (ν.1 - simpleRoot i) j =
            ν.1 j - if j.1 = i.1 then 1 else if j.1 = i.1 + 1 then -1 else 0 := rfl
        rw [hval]
        by_cases hj1 : j.1 = i.1 + 1
        · have hne' : i.1 + 1 ≠ i.1 := by omega
          simp only [hj1, hne', ↓reduceIte, sub_neg_eq_add]
          rw [zpow_add, Units.val_mul, zpow_one]
          field_simp [u.ne_zero]
        · by_cases hj0 : j.1 = i.1
          · have hne' : i.1 ≠ i.1 + 1 := by omega
            simp only [hj0, hne', ↓reduceIte]
            rw [sub_eq_add_neg, zpow_add, Units.val_mul, zpow_neg_one, Units.val_inv_eq_inv_val]
            field_simp [u.ne_zero]
          · simp [hj1, hj0])
  have hefSame : ∀ i : Fin (m - 1),
      genF u i * genE u i - genE u i * genF u i =
        ((u : K) - (u : K)⁻¹)⁻¹ •
          (D ⟨i.1 + 1, by omega⟩ * DI ⟨i.1, by omega⟩ -
            D ⟨i.1, by omega⟩ * DI ⟨i.1 + 1, by omega⟩) := fun i ↦ by
    have hcomm := ef_comm_same (R := K) (u := u) (S := S) i
    calc genF u i * genE u i - genE u i * genF u i
        = -(genE u i * genF u i - genF u i * genE u i) := by abel
      _ = -(∑ ν : S, ringQInt u (weightPairing ν.1 i) • idemp u ν) := by rw [hcomm]
      _ = ∑ ν : S, (-ringQInt u (weightPairing ν.1 i)) • idemp u ν := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun ν _ ↦ (neg_smul _ _).symm
      _ = ((u : K) - (u : K)⁻¹)⁻¹ •
          (D ⟨i.1 + 1, by omega⟩ * DI ⟨i.1, by omega⟩ -
            D ⟨i.1, by omega⟩ * DI ⟨i.1 + 1, by omega⟩) := by
          dsimp only [D, DI]
          rw [hmul, hmul, ← Finset.sum_sub_distrib _ _, Finset.smul_sum]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [← sub_smul, smul_smul, ringQInt_eq_inv_mul_zpow_sub hq]
          congr 1
          simp only [weightPairing, Units.val_zpow_eq_zpow_val, neg_sub]
          rw [← zpow_add₀ u.ne_zero, ← zpow_add₀ u.ne_zero]
          have he1 : ν.1 ⟨i.1 + 1, by omega⟩ + -ν.1 ⟨i.1, by omega⟩ =
              ν.1 ⟨i.1 + 1, by omega⟩ - ν.1 ⟨i.1, by omega⟩ := by omega
          have he2 : ν.1 ⟨i.1, by omega⟩ + -ν.1 ⟨i.1 + 1, by omega⟩ =
              ν.1 ⟨i.1, by omega⟩ - ν.1 ⟨i.1 + 1, by omega⟩ := by omega
          rw [he1, he2]; ring
  QuantumGroup.UqGl.lift (q := (u : K)) D DI (genF u) (genE u)
    hd1 hd2 hdComm hde hdf hefSame
    (fun _ _ hij ↦ (ef_comm_ne hij.symm).symm)
    (fun _ _ h ↦ ff_comm (by omega))
    (fun _ _ h ↦ ee_comm (by omega))
    (fun i j h ↦ by
      have hs := serre_f (R := K) (u := u) (S := S) h
      rw [Units.val_inv_eq_inv_val] at hs
      rw [← mul_assoc (genF u j)]
      calc genF u i * genF u i * genF u j -
              ((u : K) + (u : K)⁻¹) • (genF u i * genF u j * genF u i) +
            genF u j * genF u i * genF u i
          = (genF u i * genF u i * genF u j + genF u j * genF u i * genF u i) -
            ((u : K) + (u : K)⁻¹) • (genF u i * genF u j * genF u i) := by abel
        _ = 0 := sub_eq_zero.mpr hs)
    (fun i j h ↦ by
      have hs := serre_e (R := K) (u := u) (S := S) h
      rw [Units.val_inv_eq_inv_val] at hs
      rw [← mul_assoc (genE u j)]
      calc genE u i * genE u i * genE u j -
              ((u : K) + (u : K)⁻¹) • (genE u i * genE u j * genE u i) +
            genE u j * genE u i * genE u i
          = (genE u i * genE u i * genE u j + genE u j * genE u i * genE u i) -
            ((u : K) + (u : K)⁻¹) • (genE u i * genE u j * genE u i) := by abel
        _ = 0 := sub_eq_zero.mpr hs)

@[simp] theorem uqGlToDotAlgRing_e {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} (S : Finset (GlWeight m)) (i : Fin (m - 1)) :
    uqGlToDotAlgRing hq S (e (u : K) i) = genF u i := lift_e i

@[simp] theorem uqGlToDotAlgRing_f {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    {m : ℕ} (S : Finset (GlWeight m)) (i : Fin (m - 1)) :
    uqGlToDotAlgRing hq S (f (u : K) i) = genE u i := lift_f i

/-- The $\mathfrak{gl}_m$-weight of a word `w : Fin r → Fin m`, counting occurrences of each
letter. -/
def wordGlWeight {m r : ℕ} (w : Fin r → Fin m) : GlWeight m :=
  fun j ↦ ((Finset.univ.filter fun s : Fin r ↦ w s = j).card : ℤ)

theorem wordGlWeight_mem_nonnegSumFinset {m r : ℕ} (w : Fin r → Fin m) :
    wordGlWeight w ∈ nonnegSumFinset m r := by
  rw [mem_nonnegSumFinset]
  refine ⟨fun j ↦ Int.natCast_nonneg _, ?_⟩
  simp only [weightSum, wordGlWeight]
  rw [← Nat.cast_sum]
  congr 1
  rw [← Finset.card_biUnion (fun a _ b _ h ↦ Finset.disjoint_filter.mpr
    fun s _ h1 h2 ↦ h (h1.symm.trans h2))]
  have huniv : (Finset.univ.biUnion fun j : Fin m ↦ Finset.univ.filter fun s : Fin r ↦ w s = j) =
      Finset.univ := by ext s; simp
  rw [huniv, Finset.card_fin]

theorem wordGlWeight_update {m r : ℕ} (w : Fin r → Fin m) (s : Fin r) (src dst : Fin m)
    (hs : w s = src) (hne : src ≠ dst) :
    wordGlWeight (Function.update w s dst) =
      fun j ↦ wordGlWeight w j + (if j = dst then 1 else if j = src then -1 else 0) := by
  funext j
  simp only [wordGlWeight]
  by_cases hjd : j = dst
  · subst hjd
    have hns : j ≠ src := hne.symm
    simp only [↓reduceIte]
    have hfilt : (Finset.univ.filter fun t : Fin r ↦ Function.update w s j t = j) =
        insert s (Finset.univ.filter fun t : Fin r ↦ w t = j) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hts : t = s
      · subst hts; simp [hs, hns.symm]
      · simp [hts]
    have hnot : s ∉ Finset.univ.filter (fun t : Fin r ↦ w t = j) := by
      simp [hs, hns.symm]
    rw [hfilt, Finset.card_insert_of_notMem hnot, Nat.cast_add, Nat.cast_one]
  · by_cases hjs : j = src
    · subst hjs
      simp only [hjd, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun t : Fin r ↦ Function.update w s dst t = j) =
          (Finset.univ.filter fun t : Fin r ↦ w t = j).erase s := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hts : t = s
        · subst hts; simp [Ne.symm hjd]
        · simp [hts]
      have hmem : s ∈ Finset.univ.filter (fun t : Fin r ↦ w t = j) := by simp [hs]
      rw [hfilt, Finset.card_erase_of_mem hmem]
      have hpos : 1 ≤ (Finset.univ.filter fun t : Fin r ↦ w t = j).card :=
        Finset.card_pos.mpr ⟨s, hmem⟩
      omega
    · simp only [hjd, hjs, ↓reduceIte, add_zero]
      congr 2; ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hts : t = s
      · subst hts; simp [hs, Ne.symm hjd, Ne.symm hjs]
      · simp [Function.update_of_ne hts]

theorem wordGlWeight_comp_swap {m r : ℕ} (w : Fin r → Fin m) (j k : Fin r) :
    wordGlWeight (w ∘ Equiv.swap j k) = wordGlWeight w := by
  funext a
  simp only [wordGlWeight]
  congr 1
  refine Finset.card_bij (fun s _ ↦ Equiv.swap j k s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hs ⊢
    exact hs
  · intro s₁ _ s₂ _ h; exact (Equiv.swap j k).injective h
  · intro s hs
    refine ⟨Equiv.swap j k s, ?_, by simp [Equiv.swap_apply_def]; split_ifs <;> simp_all⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hs ⊢
    have hinv : Equiv.swap j k (Equiv.swap j k s) = s := by
      simp only [Equiv.swap_apply_def]; split_ifs <;> simp_all
    rwa [hinv]

/-- Weight-space projector onto words of weight `ν` in `((Fin r → Fin m) →₀ K)`. -/
def weightProj {K : Type u} [Field K] {m r : ℕ} (ν : GlWeight m) :
    Module.End K ((Fin r → Fin m) →₀ K) :=
  Finsupp.lsum K fun w ↦ LinearMap.toSpanSingleton K _ <|
    if wordGlWeight w = ν then Finsupp.single w 1 else 0

@[simp] theorem weightProj_single_coeff {K : Type u} [Field K] {m r : ℕ} (ν : GlWeight m)
    (w : Fin r → Fin m) (c : K) :
    weightProj (K := K) ν (Finsupp.single w c) =
      if wordGlWeight w = ν then Finsupp.single w c else 0 := by
  simp only [weightProj, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  split_ifs <;> simp

theorem weightProj_single {K : Type u} [Field K] {m r : ℕ} (ν : GlWeight m)
    (w : Fin r → Fin m) :
    weightProj (K := K) ν (Finsupp.single w 1) =
      if wordGlWeight w = ν then Finsupp.single w 1 else 0 :=
  weightProj_single_coeff ν w 1

/-- The tensor-space representation `DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] End_K(V^{⊗r})`. -/
def dotAlgTensorRep {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0) (m r : ℕ) :
    DotAlgRing K u (nonnegSumFinset m r) →ₐ[K] Module.End K ((Fin r → Fin m) →₀ K) :=
  let S := nonnegSumFinset m r
  let P : S → Module.End K ((Fin r → Fin m) →₀ K) := fun ν ↦ weightProj ν.1
  let Eop : Fin (m - 1) → Module.End K ((Fin r → Fin m) →₀ K) :=
    fun i ↦ stdRepTensor K hq m r (f (u : K) i)
  let Fop : Fin (m - 1) → Module.End K ((Fin r → Fin m) →₀ K) :=
    fun i ↦ stdRepTensor K hq m r (e (u : K) i)
  let Φ : FreeAlgebra K (DotAlgGen m S) →ₐ[K] Module.End K ((Fin r → Fin m) →₀ K) :=
    FreeAlgebra.lift K fun g ↦ match g with
      | .idemp ν => P ν
      | .genE i => Eop i
      | .genF i => Fop i
  have hsumP : (∑ η : S, weightProj (K := K) (r := r) η.1) = 1 := by
    apply Finsupp.lhom_ext'; intro u'; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply,
      weightProj_single, one_apply_eq_self]
    rw [Finset.sum_eq_single ⟨wordGlWeight u', wordGlWeight_mem_nonnegSumFinset u'⟩]
    · simp
    · intro η _ hη; simp [show wordGlWeight u' ≠ η.1 from fun h ↦ hη (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hwt_f : ∀ (i : Fin (m - 1)) (w : Fin r → Fin m) (η : GlWeight m),
      weightProj (K := K) η (Eop i (Finsupp.single w 1)) =
        if wordGlWeight w + simpleRoot i = η then Eop i (Finsupp.single w 1) else 0 := by
    intro i w η
    dsimp only [Eop]
    rw [stdRepTensor_f_single, map_sum]
    have hterm : ∀ s : Fin r,
        weightProj (K := K) η (if w s = ⟨i.1 + 1, by omega⟩ then
          (∏ t : Fin r, if s < t then
            (if (w t : ℕ) = (i : ℕ) + 1 then (u : K)⁻¹
             else if (w t : ℕ) = (i : ℕ) then (u : K) else 1)
           else 1) • Finsupp.single (Function.update w s ⟨i.1, by omega⟩) 1 else 0) =
        if wordGlWeight w + simpleRoot i = η then
          (if w s = ⟨i.1 + 1, by omega⟩ then
            (∏ t : Fin r, if s < t then
              (if (w t : ℕ) = (i : ℕ) + 1 then (u : K)⁻¹
               else if (w t : ℕ) = (i : ℕ) then (u : K) else 1)
             else 1) • Finsupp.single (Function.update w s ⟨i.1, by omega⟩) 1 else 0)
        else 0 := fun s ↦ by
      by_cases hs : w s = ⟨i.1 + 1, by omega⟩
      · simp only [hs, ↓reduceIte, map_smul, weightProj_single]
        have hupd : wordGlWeight (Function.update w s ⟨i.1, by omega⟩) =
            wordGlWeight w + simpleRoot i := by
          rw [wordGlWeight_update w s ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩ hs
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          funext j
          simp only [Pi.add_apply, simpleRoot, Fin.ext_iff]
        rw [hupd]
        split_ifs <;> simp
      · simp [hs]
    simp_rw [hterm]
    split_ifs <;> simp
  have hwt_e : ∀ (i : Fin (m - 1)) (w : Fin r → Fin m) (η : GlWeight m),
      weightProj (K := K) η (Fop i (Finsupp.single w 1)) =
        if wordGlWeight w - simpleRoot i = η then Fop i (Finsupp.single w 1) else 0 := by
    intro i w η
    dsimp only [Fop]
    rw [stdRepTensor_e_single, map_sum]
    have hterm : ∀ s : Fin r,
        weightProj (K := K) η (if w s = ⟨i.1, by omega⟩ then
          (∏ t : Fin r, if t < s then
            (if (w t : ℕ) = (i : ℕ) + 1 then (u : K)
             else if (w t : ℕ) = (i : ℕ) then (u : K)⁻¹ else 1)
           else 1) • Finsupp.single (Function.update w s ⟨i.1 + 1, by omega⟩) 1 else 0) =
        if wordGlWeight w - simpleRoot i = η then
          (if w s = ⟨i.1, by omega⟩ then
            (∏ t : Fin r, if t < s then
              (if (w t : ℕ) = (i : ℕ) + 1 then (u : K)
               else if (w t : ℕ) = (i : ℕ) then (u : K)⁻¹ else 1)
             else 1) • Finsupp.single (Function.update w s ⟨i.1 + 1, by omega⟩) 1 else 0)
        else 0 := fun s ↦ by
      by_cases hs : w s = ⟨i.1, by omega⟩
      · simp only [hs, ↓reduceIte, map_smul, weightProj_single]
        have hupd : wordGlWeight (Function.update w s ⟨i.1 + 1, by omega⟩) =
            wordGlWeight w - simpleRoot i := by
          rw [wordGlWeight_update w s ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ hs
            (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          funext j
          simp only [Pi.sub_apply, simpleRoot, Fin.ext_iff]
          by_cases h1 : j.1 = i.1 + 1
          · simp [h1]
          · by_cases h2 : j.1 = i.1
            · simp [h2, sub_eq_add_neg]
            · simp [h1, h2]
        rw [hupd]
        split_ifs <;> simp
      · simp [hs]
    simp_rw [hterm]
    split_ifs <;> simp
  RingQuot.liftAlgHom K ⟨Φ, by
    intro a b hr
    cases hr with
    | idemp_mul ν ν' =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply, P]
      apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, weightProj_single]
      by_cases h1 : wordGlWeight w = ν'.1 <;> by_cases h2 : ν = ν'
      · subst h2; simp [h1]
      · have hne : wordGlWeight w ≠ ν.1 := fun h ↦ h2 (Subtype.ext (h.symm.trans h1))
        simp [h1, h2, Ne.symm h2]
      · subst h2; simp [h1]
      · simp [h1, h2]
    | sum_idemp =>
      simp only [map_sum, map_one, Φ, FreeAlgebra.lift_ι_apply, P]
      exact hsumP
    | e_mul_idemp i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, P,
        weightProj_single]
      by_cases hm : ν.1 + simpleRoot i ∈ nonnegSumFinset m r <;> by_cases h1 : wordGlWeight w = ν.1
      · simp only [hm, h1, ↓reduceDIte, ↓reduceIte, map_mul, FreeAlgebra.lift_ι_apply,
          mul_apply_eq_comp, hwt_f]
      · have hne : wordGlWeight w + simpleRoot i ≠ ν.1 + simpleRoot i := fun h ↦
          h1 (add_right_cancel h)
        simp only [hm, h1, ↓reduceDIte, ↓reduceIte, map_mul, FreeAlgebra.lift_ι_apply,
          mul_apply_eq_comp, hwt_f, map_zero, hne]
      · simp only [hm, h1, ↓reduceDIte, ↓reduceIte, map_zero, LinearMap.zero_apply]
        have hsum := congrArg (fun f : Module.End K ((Fin r → Fin m) →₀ K) ↦
            f (Eop i (Finsupp.single w 1))) hsumP
        rw [LinearMap.sum_apply, one_apply_eq_self] at hsum
        rw [← hsum]
        refine Finset.sum_eq_zero fun η _ ↦ ?_
        rw [hwt_f, h1]
        have hne : ν.1 + simpleRoot i ≠ η.1 := fun h ↦ hm (h ▸ η.2)
        simp [hne]
      · simp [hm, h1]
    | idemp_mul_e i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, P, hwt_f]
      by_cases hm : ν.1 - simpleRoot i ∈ nonnegSumFinset m r <;>
        by_cases h1 : wordGlWeight w + simpleRoot i = ν.1
      · have heq : wordGlWeight w = ν.1 - simpleRoot i := eq_sub_of_add_eq h1
        simp only [hm, ↓reduceDIte, ↓reduceIte, map_mul, FreeAlgebra.lift_ι_apply,
          mul_apply_eq_comp, weightProj_single, heq, sub_add_cancel]
      · have hne : wordGlWeight w ≠ ν.1 - simpleRoot i := fun h ↦ h1 (by rw [h, sub_add_cancel])
        simp only [hm, h1, ↓reduceDIte, ↓reduceIte, map_mul, FreeAlgebra.lift_ι_apply,
          mul_apply_eq_comp, weightProj_single, hne, map_zero]
      · exfalso; apply hm
        have heq : ν.1 - simpleRoot i = wordGlWeight w := (eq_sub_of_add_eq h1).symm
        rw [heq]; exact wordGlWeight_mem_nonnegSumFinset w
      · simp [hm, h1]
    | f_mul_idemp i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, P,
        weightProj_single]
      by_cases hm : ν.1 - simpleRoot i ∈ nonnegSumFinset m r <;> by_cases h1 : wordGlWeight w = ν.1
      · simp only [hm, h1, ↓reduceDIte, ↓reduceIte, map_mul, FreeAlgebra.lift_ι_apply,
          mul_apply_eq_comp, hwt_e]
      · have hne : wordGlWeight w - simpleRoot i ≠ ν.1 - simpleRoot i := fun h ↦
          h1 (sub_left_inj.mp h)
        simp only [hm, h1, ↓reduceDIte, ↓reduceIte, map_mul, FreeAlgebra.lift_ι_apply,
          mul_apply_eq_comp, hwt_e, map_zero, hne]
      · simp only [hm, h1, ↓reduceDIte, ↓reduceIte, map_zero, LinearMap.zero_apply]
        have hsum := congrArg (fun f : Module.End K ((Fin r → Fin m) →₀ K) ↦
            f (Fop i (Finsupp.single w 1))) hsumP
        rw [LinearMap.sum_apply, one_apply_eq_self] at hsum
        rw [← hsum]
        refine Finset.sum_eq_zero fun η _ ↦ ?_
        rw [hwt_e, h1]
        have hne : ν.1 - simpleRoot i ≠ η.1 := fun h ↦ hm (h ▸ η.2)
        simp [hne]
      · simp [hm, h1]
    | idemp_mul_f i ν =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply]
      apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp, P, hwt_e]
      by_cases hm : ν.1 + simpleRoot i ∈ nonnegSumFinset m r <;>
        by_cases h1 : wordGlWeight w - simpleRoot i = ν.1
      · have heq : wordGlWeight w = ν.1 + simpleRoot i := eq_add_of_sub_eq h1
        simp only [hm, ↓reduceDIte, ↓reduceIte, map_mul, FreeAlgebra.lift_ι_apply,
          mul_apply_eq_comp, weightProj_single, heq, add_sub_cancel_right]
      · have hne : wordGlWeight w ≠ ν.1 + simpleRoot i := fun h ↦
          h1 (by rw [h, add_sub_cancel_right])
        simp only [hm, h1, ↓reduceDIte, ↓reduceIte, map_mul, FreeAlgebra.lift_ι_apply,
          mul_apply_eq_comp, weightProj_single, hne, map_zero]
      · exfalso; apply hm
        have heq : ν.1 + simpleRoot i = wordGlWeight w := (eq_add_of_sub_eq h1).symm
        rw [heq]; exact wordGlWeight_mem_nonnegSumFinset w
      · simp [hm, h1]
    | ef_comm_same i =>
      simp only [map_sub, map_mul, map_sum, map_smul, Φ, FreeAlgebra.lift_ι_apply, Eop, Fop, P]
      rw [← map_mul, ← map_mul, ← map_sub]
      have hcomm : f (u : K) i * e (u : K) i - e (u : K) i * f (u : K) i =
          ((u : K) - (u : K)⁻¹)⁻¹ • (kInv (u : K) i - k (u : K) i) := by
        calc f (u : K) i * e (u : K) i - e (u : K) i * f (u : K) i
            = -(e (u : K) i * f (u : K) i - f (u : K) i * e (u : K) i) := by abel
          _ = -(((u : K) - (u : K)⁻¹)⁻¹ • (k (u : K) i - kInv (u : K) i)) := by
              rw [e_mul_f_sub_f_mul_e]
          _ = ((u : K) - (u : K)⁻¹)⁻¹ • (kInv (u : K) i - k (u : K) i) := by
              rw [← smul_neg, neg_sub]
      rw [hcomm, map_smul, map_sub]
      apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.smul_apply,
        LinearMap.sub_apply, LinearMap.sum_apply, weightProj_single]
      rw [Finset.sum_eq_single ⟨wordGlWeight w, wordGlWeight_mem_nonnegSumFinset w⟩]
      · simp only [↓reduceIte, stdRepTensor_k_single, stdRepTensor_kInv_single, ← sub_smul,
          smul_smul]
        congr 1
        rw [ringQInt_eq_inv_mul_zpow_sub hq]
        congr 1
        have hprod_d : ∀ j : Fin m,
            (∏ s : Fin r, if w s = j then (u : K) else 1) =
              ((u ^ (wordGlWeight w j) : Kˣ) : K) := fun j ↦ by
          rw [← Finset.prod_filter, Finset.prod_const]
          simp [wordGlWeight]
        have hprod_dInv : ∀ j : Fin m,
            (∏ s : Fin r, if w s = j then (u : K)⁻¹ else 1) =
              ((u ^ (-wordGlWeight w j) : Kˣ) : K) := fun j ↦ by
          rw [← Finset.prod_filter, Finset.prod_const]
          simp [wordGlWeight]
        have hk_eq : (∏ s : Fin r, if (w s : ℕ) = i.1 + 1 then (u : K)
            else if (w s : ℕ) = i.1 then (u : K)⁻¹ else 1) =
            ((u ^ (-(weightPairing (wordGlWeight w) i)) : Kˣ) : K) := by
          have hsplit : ∀ s : Fin r,
              (if (w s : ℕ) = i.1 + 1 then (u : K)
               else if (w s : ℕ) = i.1 then (u : K)⁻¹ else 1) =
              (if w s = ⟨i.1 + 1, by omega⟩ then (u : K) else 1) *
                (if w s = ⟨i.1, by omega⟩ then (u : K)⁻¹ else 1) := fun s ↦ by
            by_cases h1 : (w s : ℕ) = i.1 + 1
            · have h2 : (w s : ℕ) ≠ i.1 := by omega
              have h1' : w s = ⟨i.1 + 1, by omega⟩ := Fin.ext h1
              simp [h1']
            · by_cases h2 : (w s : ℕ) = i.1
              · have h2' : w s = ⟨i.1, by omega⟩ := Fin.ext h2
                simp [h2']
              · have h1' : w s ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
                have h2' : w s ≠ ⟨i.1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
                simp [h1, h2, h1', h2']
          simp_rw [hsplit, Finset.prod_mul_distrib, hprod_d, hprod_dInv, ← Units.val_mul,
            ← zpow_add]
          congr 2; simp only [weightPairing]; omega
        have hkInv_eq : (∏ s : Fin r, if (w s : ℕ) = i.1 + 1 then (u : K)⁻¹
            else if (w s : ℕ) = i.1 then (u : K) else 1) =
            ((u ^ (weightPairing (wordGlWeight w) i) : Kˣ) : K) := by
          have hsplit : ∀ s : Fin r,
              (if (w s : ℕ) = i.1 + 1 then (u : K)⁻¹
               else if (w s : ℕ) = i.1 then (u : K) else 1) =
              (if w s = ⟨i.1 + 1, by omega⟩ then (u : K)⁻¹ else 1) *
                (if w s = ⟨i.1, by omega⟩ then (u : K) else 1) := fun s ↦ by
            by_cases h1 : (w s : ℕ) = i.1 + 1
            · have h2 : (w s : ℕ) ≠ i.1 := by omega
              have h1' : w s = ⟨i.1 + 1, by omega⟩ := Fin.ext h1
              simp [h1']
            · by_cases h2 : (w s : ℕ) = i.1
              · have h2' : w s = ⟨i.1, by omega⟩ := Fin.ext h2
                simp [h2']
              · have h1' : w s ≠ ⟨i.1 + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
                have h2' : w s ≠ ⟨i.1, by omega⟩ := fun h ↦ h2 (congrArg Fin.val h)
                simp [h1, h2, h1', h2']
          simp_rw [hsplit, Finset.prod_mul_distrib, hprod_d, hprod_dInv, ← Units.val_mul,
            ← zpow_add]
          congr 2; simp only [weightPairing]; omega
        rw [hk_eq, hkInv_eq]
      · intro η _ hη
        have hne : wordGlWeight w ≠ η.1 := fun h ↦ hη (Subtype.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    | ef_comm_ne hij =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply, Eop, Fop]
      rw [← map_mul, ← map_mul, e_mul_f_of_ne hij.symm]
    | serre_e hadj =>
      simp only [map_add, map_mul, map_smul, Φ, FreeAlgebra.lift_ι_apply, Eop]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul, ← map_mul, ← map_smul]
      congr 1
      have hs := f_serre (q := (u : K)) hadj
      simp only [← mul_assoc] at hs ⊢
      rw [Units.val_inv_eq_inv_val]
      exact sub_eq_zero.mp (by rw [← hs]; abel)
    | serre_f hadj =>
      simp only [map_add, map_mul, map_smul, Φ, FreeAlgebra.lift_ι_apply, Fop]
      rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_mul, ← map_mul, ← map_smul]
      congr 1
      have hs := e_serre (q := (u : K)) hadj
      simp only [← mul_assoc] at hs ⊢
      rw [Units.val_inv_eq_inv_val]
      exact sub_eq_zero.mp (by rw [← hs]; abel)
    | ee_comm hfar =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply, Eop]
      rw [← map_mul, ← map_mul, commute_f (by omega)]
    | ff_comm hfar =>
      simp only [map_mul, Φ, FreeAlgebra.lift_ι_apply, Fop]
      rw [← map_mul, ← map_mul, commute_e (by omega)]⟩

@[simp] theorem dotAlgTensorRep_idemp {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (m r : ℕ) (ν : nonnegSumFinset m r) :
    dotAlgTensorRep hq m r (idemp u ν) = weightProj ν.1 := by
  simp [dotAlgTensorRep, idemp]

@[simp] theorem dotAlgTensorRep_genE {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (m r : ℕ) (i : Fin (m - 1)) :
    dotAlgTensorRep hq m r (genE u i) = stdRepTensor K hq m r (f (u : K) i) := by
  simp [dotAlgTensorRep, genE]

@[simp] theorem dotAlgTensorRep_genF {K : Type u} [Field K] {u : Kˣ} (hq : (u : K) - (u : K)⁻¹ ≠ 0)
    (m r : ℕ) (i : Fin (m - 1)) :
    dotAlgTensorRep hq m r (genF u i) = stdRepTensor K hq m r (e (u : K) i) := by
  simp [dotAlgTensorRep, genF]

/-- `stdRepTensor` factors through `DotAlgRing K u (nonnegSumFinset m r)`. -/
theorem dotAlgTensorRep_comp_uqGlToDotAlgRing {K : Type u} [Field K] {u : Kˣ}
    (hq : (u : K) - (u : K)⁻¹ ≠ 0) (m r : ℕ) :
    (dotAlgTensorRep hq m r).comp (uqGlToDotAlgRing hq (nonnegSumFinset m r)) =
      stdRepTensor K hq m r := by
  apply QuantumGroup.UqGl.hom_ext
  · intro j
    simp only [AlgHom.comp_apply, uqGlToDotAlgRing, lift_d, map_sum, map_smul,
      dotAlgTensorRep_idemp]
    apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, weightProj_single, stdRepTensor_d_single]
    rw [Finset.sum_eq_single ⟨wordGlWeight w, wordGlWeight_mem_nonnegSumFinset w⟩]
    · simp only [↓reduceIte]
      congr 1
      rw [← Finset.prod_filter, Finset.prod_const]
      simp [wordGlWeight]
    · intro ν _ hν
      simp [show wordGlWeight w ≠ ν.1 from fun h ↦ hν (Subtype.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro i; simp
  · intro i; simp

/-- Every element in the image of `dotAlgTensorRep` commutes with the Jimbo Hecke action. -/
theorem dotAlgTensorRep_mem_centralizer {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) (a : DotAlgRing K u (nonnegSumFinset m r)) :
    dotAlgTensorRep (sub_inv_ne_zero_of_transcendental hq) m r a ∈
      Subalgebra.centralizer K
        (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r))) := by
  have hsub := sub_inv_ne_zero_of_transcendental hq
  have hcent := centralizer_jimbo_eq_range_stdRepTensor hq m r
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective K (DotAlgRel (R := K) u (nonnegSumFinset m r)) a
  induction y using FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact Subalgebra.algebraMap_mem _ c
  | grade1 g =>
    cases g with
    | idemp ν =>
      change dotAlgTensorRep hsub m r (idemp u ν) ∈ _
      rw [dotAlgTensorRep_idemp, Subalgebra.mem_centralizer_iff]
      rintro _ ⟨h, rfl⟩
      obtain ⟨z, rfl⟩ := TauCeti.TypeAHeckeAlgebra.mkAlgHom_surjective (R := K) (q := u) (n := r) h
      have hcomm : Commute (weightProj (K := K) (r := r) ν.1)
          (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u
            (TauCeti.TypeAHeckeAlgebra.mkAlgHom K u r z)) := by
        induction z using FreeAlgebra.induction with
        | grade0 c =>
          rw [AlgHom.commutes, AlgHom.commutes]; exact (Algebra.commutes c _).symm
        | grade1 i =>
          rw [TauCeti.TypeAHeckeAlgebra.mkAlgHom_ι, TauCeti.TypeAHeckeAlgebra.jimbo_T]
          rw [Commute, SemiconjBy]
          apply Finsupp.lhom_ext'; intro w; apply LinearMap.ext_ring
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, mul_apply_eq_comp,
            weightProj_single, TauCeti.KnotTheory.jimboGenerator_single_one]
          by_cases h1 : w (TauCeti.BraidGroup.strand i) = w (TauCeti.BraidGroup.strandSucc i)
          · by_cases hwt : wordGlWeight w = ν.1 <;>
              simp [h1, hwt, weightProj_single_coeff]
          · by_cases h2 : w (TauCeti.BraidGroup.strand i) < w (TauCeti.BraidGroup.strandSucc i)
            · by_cases hwt : wordGlWeight w = ν.1 <;>
                simp [h1, h2, hwt, weightProj_single_coeff, wordGlWeight_comp_swap]
            · by_cases hwt : wordGlWeight w = ν.1 <;>
                simp [h1, h2, hwt, map_add, map_sub, weightProj_single_coeff,
                  wordGlWeight_comp_swap]
        | add x y hx hy => rw [map_add, map_add]; exact hx.add_right hy
        | mul x y hx hy => rw [map_mul, map_mul]; exact hx.mul_right hy
      exact hcomm.eq.symm
    | genE i =>
      change dotAlgTensorRep hsub m r (genE u i) ∈ _
      rw [dotAlgTensorRep_genE, hcent]
      exact ⟨f (u : K) i, rfl⟩
    | genF i =>
      change dotAlgTensorRep hsub m r (genF u i) ∈ _
      rw [dotAlgTensorRep_genF, hcent]
      exact ⟨e (u : K) i, rfl⟩
  | add x y hx hy => rw [map_add, map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx hy => rw [map_mul, map_mul]; exact Subalgebra.mul_mem _ hx hy

/-- Corestriction of `dotAlgTensorRep` to the centralizer of the Jimbo Hecke action. -/
def dotAlgTensorRepToCent {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    DotAlgRing K u (nonnegSumFinset m r) →ₐ[K]
      Subalgebra.centralizer K (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r))) :=
  (dotAlgTensorRep (sub_inv_ne_zero_of_transcendental hq) m r).codRestrict _
    (dotAlgTensorRep_mem_centralizer hq m r)

theorem dotAlgTensorRepToCent_surjective {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    Function.Surjective (dotAlgTensorRepToCent hq m r) := by
  intro ⟨T, hT⟩
  rw [centralizer_jimbo_eq_range_stdRepTensor hq m r] at hT
  rcases hT with ⟨x, rfl⟩
  refine ⟨uqGlToDotAlgRing (sub_inv_ne_zero_of_transcendental hq) (nonnegSumFinset m r) x, ?_⟩
  apply Subtype.ext
  exact congrArg (fun φ : QuantumGroup.UqGl K (u : K) m →ₐ[K] _ ↦ φ x)
    (dotAlgTensorRep_comp_uqGlToDotAlgRing (sub_inv_ne_zero_of_transcendental hq) m r)

/-- **Squeeze 1**: over any characteristic-zero field `K` with `u : Kˣ` transcendental over `ℚ`,
`dotAlgTensorRepToCent hq m r` is a $K$-algebra isomorphism
`DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K] centralizer K (range (jimbo (Fin m) u))`. -/
def dotAlgTensorRepToCentEquiv {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    DotAlgRing K u (nonnegSumFinset m r) ≃ₐ[K]
      Subalgebra.centralizer K
        (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r))) := by
  have _ : FiniteDimensional K (DotAlgRing K u (nonnegSumFinset m r)) :=
    moduleFinite K u (nonnegSumFinset m r)
  have hsurj := dotAlgTensorRepToCent_surjective hq m r
  have hle1 : Module.finrank K
      (Subalgebra.centralizer K (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r)))) ≤
      Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) :=
    LinearMap.finrank_le_finrank_of_surjective
      (f := (dotAlgTensorRepToCent hq m r).toLinearMap) hsurj
  have hle2 : Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) ≤
      Module.finrank ℂ (DotAlgRing ℂ (1 : ℂˣ) (nonnegSumFinset m r)) :=
    finrank_dotAlgRing_le_classical hq (nonnegSumFinset m r)
  have hdom_eq : domNonnegSumFinset m r = (nonnegSumFinset m r).filter IsDominant := by
    ext ν; simp [mem_domNonnegSumFinset, mem_nonnegSumFinset]; tauto
  have hle3 : Module.finrank ℂ (DotAlgRing ℂ (1 : ℂˣ) (nonnegSumFinset m r)) ≤
      ∑ μ ∈ domNonnegSumFinset m r,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 := by
    rw [hdom_eq]
    exact finrank_dotAlgRing_complex_le (fun _ hν ↦ (mem_nonnegSumFinset.mp hν).2)
  have hle4 : ∑ μ ∈ domNonnegSumFinset m r,
      (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 ≤
      Module.finrank ℂ
        (Subalgebra.centralizer ℂ
          (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) (1 : ℂˣ) (n := r)))) :=
    sum_sq_finrank_glIrreducible_le_centralizer_jimbo m r
  have heq5 : Module.finrank ℂ
      (Subalgebra.centralizer ℂ
        (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) (1 : ℂˣ) (n := r)))) =
      Module.finrank K
        (Subalgebra.centralizer K
          (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r)))) := by
    rw [finrank_centralizer_jimbo ℂ (1 : ℂˣ) m r, finrank_centralizer_jimbo K u m r]
  have hfin_eq : Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) =
      Module.finrank K
        (Subalgebra.centralizer K
          (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r)))) :=
    le_antisymm (hle2.trans (hle3.trans (hle4.trans (le_of_eq heq5)))) hle1
  have hinj : Function.Injective (dotAlgTensorRepToCent hq m r) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (dotAlgTensorRepToCent hq m r).toLinearMap) hfin_eq).mpr hsurj
  exact AlgEquiv.ofBijective (dotAlgTensorRepToCent hq m r) ⟨hinj, hsurj⟩

/-- Exact dimension formula for `DotAlgRing K u (nonnegSumFinset m r)`. -/
theorem finrank_dotAlgRing_nonnegSumFinset {K : Type u} [Field K] [CharZero K] {u : Kˣ}
    (hq : Transcendental ℚ (u : K)) (m r : ℕ) :
    Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) =
      ∑ μ ∈ domNonnegSumFinset m r,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 := by
  have hdom_eq : domNonnegSumFinset m r = (nonnegSumFinset m r).filter IsDominant := by
    ext ν; simp [mem_domNonnegSumFinset, mem_nonnegSumFinset]; tauto
  have hle1 : Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) ≤
      ∑ μ ∈ domNonnegSumFinset m r,
        (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 := by
    rw [hdom_eq]
    exact (finrank_dotAlgRing_le_classical hq _).trans
      (finrank_dotAlgRing_complex_le (fun _ hν ↦ (mem_nonnegSumFinset.mp hν).2))
  have hle2 : ∑ μ ∈ domNonnegSumFinset m r,
      (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2 ≤
      Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) := by
    calc ∑ μ ∈ domNonnegSumFinset m r,
            (Module.finrank ℂ (TauCeti.glIrreducible m (fun j : Fin m ↦ (μ j : ℂ)))) ^ 2
        ≤ Module.finrank ℂ (Subalgebra.centralizer ℂ
            (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) (1 : ℂˣ) (n := r)))) :=
          sum_sq_finrank_glIrreducible_le_centralizer_jimbo m r
      _ = Module.finrank K (Subalgebra.centralizer K
            (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin m) u (n := r)))) := by
          rw [finrank_centralizer_jimbo ℂ (1 : ℂˣ) m r, finrank_centralizer_jimbo K u m r]
      _ = Module.finrank K (DotAlgRing K u (nonnegSumFinset m r)) :=
          (dotAlgTensorRepToCentEquiv hq m r).toLinearEquiv.finrank_eq.symm
  exact le_antisymm hle1 hle2

end TensorRealization

end Papers.arxiv_1210_6437
